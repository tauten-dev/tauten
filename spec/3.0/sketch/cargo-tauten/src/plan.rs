//! The jobs of a tier, from what is owed and the policy, before any engine starts.
use crate::claims::Claim;
use crate::key::{Config, Input, Seed, Unit};
use crate::policy::{Engine, Policy, Tier};
use sketch_facts::{UnitFacts, hash_of};
use tauten::design::verdict::{Coverage, Grant, Hash256, Header, Issuer, Job, Minimum, Plan, Planned, Purpose};

/// How a key and a seed are made, and whether the tier reads a cache.
#[derive(Clone, Copy)]
pub struct Made { pub key: fn(&Input) -> Hash256, pub seed: Seed, pub cache: bool }

/// The plan, and beside each job the input that its key stands for. A claim that needs no evidence at the tier has no
/// job. `Judge.plan`, `Judge.Tiers.planAt`.
pub fn plan(facts: &UnitFacts, policy: &Policy, claims: &[Claim], header: Header, tier: Tier, rules: Made) -> (Plan, Vec<Input>) {
    let (mut jobs, mut inputs) = (vec![], vec![]);
    for claim in claims.iter().filter(|c| matches!(c.minimum(tier), Minimum::Need { .. })) {
        for (adds, engine, fresh) in claim.tasks(tier) {
            // Drawn from the name of the run, so that nobody looks where an earlier run looked.
            let draw = if fresh { u32::from_le_bytes(header.run.bytes()[..4].try_into().expect("four of sixteen")) | 1 } else { 0 };
            let roots = claim.roots.clone();
            // The limit is of the tier that adds the task, so that a job of one tier is a job of every later one.
            let config = Config { samples: policy.samples, seed: (rules.seed)(facts, &claim.id.kind, &[], &roots, draw), seconds: policy.seconds[&adds] };
            let input = Input {
                kind: claim.id.kind.clone(),
                args: vec![],
                gives: claim.gives.clone(),
                table: facts.cone(roots.iter().map(|(_, n)| n.as_str())),
                roots,
                env: facts.build.env.clone(),
                unit: Unit::of(&facts.build),
                toolchain: facts.build.toolchain.clone(),
                engine: (engine, policy.engines[engine.name()].clone()),
                tool: policy.tauten.clone(),
                config,
                draw,
                artifact: None,
                runs: vec![],
            };
            let cover = match (engine, &claim.kind) {
                (Engine::Sampler, crate::policy::Kind::Case(one)) => one.clone(),
                (Engine::Sampler, _) => Coverage::Sampled { n: policy.samples, generator: claim.generator, seed: input.config.seed },
                _ => Coverage::All,
            };
            jobs.push(Planned {
                job: Job { claim: claim.id.clone(), issuer: Issuer::Engine(hash_of(&input.engine)), draw, configuration: hash_of(&input.config), purpose: if fresh { Purpose::FreshDraw } else { Purpose::Show } },
                key: (rules.key)(&input),
                grant: Grant { cover, base: engine.base(), assumes: engine.assumes() },
            });
            inputs.push(input);
        }
    }
    (Plan { header, cache: rules.cache, jobs }, inputs)
}
