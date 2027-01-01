//! The jobs of a tier, from what is owed and the policy, before any engine starts.
use crate::claims::Claim;
use crate::key::{Config, Input, Seed, Unit};
use crate::policy::{Engine, Policy, Tier, one_draw};
use sketch_facts::{UnitFacts, hash_of};
use tauten::design::verdict::{ClaimId, Coverage, Grant, Hash256, Header, Issuer, Job, Minimum, Plan, Planned, Purpose};

/// How a key and a seed are made, whether the tier reads a cache, and what the purpose of a fresh draw is.
#[derive(Clone, Copy)]
pub struct Made { pub key: fn(&Input) -> Hash256, pub seed: Seed, pub cache: bool, pub fresh: Purpose }

/// The plan, and beside each job the input that its key stands for. A claim that needs no evidence at the tier has no
/// job. `again` is what the ledger asks for, and no result of this run is there. `Judge.plan`, `Judge.Tiers.planAt`.
pub fn plan(facts: &UnitFacts, policy: &Policy, claims: &[Claim], again: &[(ClaimId, Vec<u8>, String)], header: Header, tier: Tier, rules: Made) -> (Plan, Vec<Input>) {
    let (mut jobs, mut inputs) = (vec![], vec![]);
    for claim in claims.iter().filter(|c| matches!(c.minimum(tier), Minimum::Need { .. })) {
        for (adds, engine, fresh) in claim.tasks(tier) {
            // Drawn from the name of the run, so that nobody looks where an earlier run looked.
            let draw = if fresh { u32::from_le_bytes(header.run.bytes()[..4].try_into().expect("four of sixteen")) | 1 } else { 0 };
            // The limit is of the tier that adds the task, so that a job of one tier is a job of every later one.
            let config = Config { samples: policy.samples, seed: (rules.seed)(facts, &claim.id.kind, &[], &claim.roots, draw), seconds: policy.seconds[&adds] };
            let input = input(facts, policy, claim, engine, config, draw, None);
            let cover = match (engine, &claim.kind) {
                (Engine::Sampler, crate::policy::Kind::Case(one)) => one.clone(),
                (Engine::Sampler, _) => Coverage::Sampled { n: policy.samples, generator: claim.generator, seed: input.config.seed },
                _ => Coverage::All,
            };
            jobs.push(Planned {
                job: Job { claim: claim.id.clone(), issuer: Issuer::Engine(hash_of(&input.engine)), draw, configuration: hash_of(&input.config), purpose: if fresh { rules.fresh } else { Purpose::Show } },
                key: (rules.key)(&input),
                grant: Grant { cover, base: engine.base(), assumes: engine.assumes() },
            });
            inputs.push(input);
        }
    }
    for (id, witness, expression) in again {
        let claim = claims.iter().find(|c| c.id == *id).expect("the ledger asks for claims that are there");
        // The server runs tiers c and d. The limit is that of the first, so that it is one job at both.
        let config = Config { samples: 1, seed: 0, seconds: policy.seconds[&Tier::C] };
        let input = input(facts, policy, claim, Engine::Sampler, config, 0, Some(expression.clone()));
        let point = hash_of(witness);
        jobs.push(Planned {
            job: Job { claim: id.clone(), issuer: Issuer::Engine(hash_of(&input.engine)), draw: 0, configuration: hash_of(&input.config), purpose: Purpose::Replay(point) },
            key: (rules.key)(&input),
            grant: Grant { cover: one_draw(point), base: Engine::Sampler.base(), assumes: Engine::Sampler.assumes() },
        });
        inputs.push(input);
    }
    (Plan { header, cache: rules.cache, jobs }, inputs)
}
fn input(facts: &UnitFacts, policy: &Policy, claim: &Claim, engine: Engine, config: Config, draw: u32, only: Option<String>) -> Input {
    Input {
        kind: claim.id.kind.clone(),
        args: vec![],
        gives: claim.gives.clone(),
        table: facts.cone(claim.roots.iter().map(|(_, n)| n.as_str())),
        roots: claim.roots.clone(),
        env: facts.build.env.clone(),
        unit: Unit::of(&facts.build),
        toolchain: facts.build.toolchain.clone(),
        engine: (engine, policy.engines[engine.name()].clone()),
        tool: policy.tauten.clone(),
        config,
        draw,
        only,
        artifact: None,
        runs: vec![],
    }
}
