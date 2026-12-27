"""Regression test for #53/#135. Check job dependencies, not comments/step names."""
import copy
from pathlib import Path
import unittest

import yaml


WORKFLOW = Path(__file__).resolve().parents[1] / '.github/workflows/release.yml'
TAG_ONLY = "github.event_name == 'push' && startsWith(github.ref, 'refs/tags/v')"


class ReleaseWorkflow(unittest.TestCase):
    def setUp(self):
        self.jobs = yaml.safe_load(WORKFLOW.read_text())['jobs']

    def check_graph(self, jobs):
        # These are ordinary successful-needs edges. A job-level status
        # function (even in a longer condition) removes the implicit success()
        # guard. Fail closed on unfamiliar guards; review deliberate changes.
        for name, prerequisites, condition in (
            ('publish', {'gate', 'proofs'}, TAG_ONLY),
            ('binary', {'gate', 'proofs'}, None),
            ('tools-image', {'gate', 'proofs', 'binary'}, TAG_ONLY + " && vars.TAUTEN_PUBLISH_TOOLS == 'true'"),
            ('github-release', {'publish', 'binary'}, TAG_ONLY),
            ('rehearse', {'gate', 'proofs', 'binary'}, "github.event_name == 'workflow_dispatch'"),
        ):
            job = jobs[name]
            self.assertEqual(set(job['needs']), prerequisites, name)
            self.assertEqual(job.get('if'), condition, name)
        for name in ('gate', 'proofs', 'publish', 'binary', 'github-release', 'tools-image'):
            self.assertIs(jobs[name].get('continue-on-error', False), False, name)
        self.assertEqual(jobs['proofs']['uses'], './.github/workflows/proofs.yml')

    def test_checked_in_graph(self):
        self.check_graph(self.jobs)

    def test_ci_rehearsal_waits_only_for_selection(self):
        jobs = yaml.safe_load(WORKFLOW.with_name('ci.yml').read_text())['jobs']
        for name in ('gate', 'select-images'):
            self.assertNotIn('needs', jobs[name])
        self.assertNotIn('if', jobs['gate'])
        selection = jobs['select-images']
        self.assertEqual(selection['outputs']['image'], '${{ steps.changes.outputs.image }}')
        self.assertEqual(selection['steps'][0]['with']['fetch-depth'], 2)  # HEAD^ for PRs
        rehearsal = jobs['rehearse-images']
        self.assertEqual(rehearsal['needs'], 'select-images')
        self.assertEqual(rehearsal['if'], "needs.select-images.outputs.image == 'true'")

    def test_dispatch_qualifies_the_same_images_without_push(self):
        tag = self.jobs['tools-image']
        rehearsal = self.jobs['rehearse']
        self.assertEqual(tag['steps'][:-1], rehearsal['steps'][:-1])
        self.assertIn('scripts/rehearse-images --release', rehearsal['steps'][-2]['run'])
        self.assertNotIn('write', rehearsal.get('permissions', {}).values())
        for step in rehearsal['steps']:
            self.assertNotRegex(step.get('run', ''), r'docker (login|push)')
        push = tag['steps'][-1]['run']
        self.assertIn('docker tag tauten:local "$image"', push)
        self.assertIn('docker tag tauten:local-lite "$image-lite"', push)
        self.assertIn('docker tag tauten:local-lite "ghcr.io/tauten-dev/tools:$version"', push)
        self.assertIn('0.11.*|0.12.*)', push)

    def test_plant_status_override(self):
        for name in ('publish', 'github-release', 'binary', 'tools-image'):
            with self.subTest(name=name):
                changed = copy.deepcopy(self.jobs)
                changed[name]['if'] = 'always()'
                with self.assertRaisesRegex(AssertionError, name):
                    self.check_graph(changed)

    def test_plant_missing_dependency(self):
        for gate in ('proofs', 'gate'):
            with self.subTest(gate=gate):
                changed = copy.deepcopy(self.jobs)
                changed['publish']['needs'].remove(gate)
                with self.assertRaisesRegex(AssertionError, 'publish'):
                    self.check_graph(changed)


if __name__ == '__main__':
    unittest.main()
