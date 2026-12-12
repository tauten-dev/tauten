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
