"""Exercise acceptance and rejection at the actual Lean process boundary."""
import itertools
import json
from pathlib import Path
import unittest

from certify import encode, verify
from planner import plan


def selector():
    return json.loads((Path(__file__).parent/"examples/selector.json").read_text())


def job(**d):
    return encode(d, plan(**d))


class CertificateTests(unittest.TestCase):
    def test_all_boolean_functions(self):
        keys = ("a","b","c")
        jobs = []
        for mask in range(256):
            rows = [dict(zip(keys,bits),t=(mask>>i)&1)
                    for i,bits in enumerate(itertools.product((0,1),repeat=3))]
            jobs.append(job(rows=rows,base=[],costs=dict(a=1,b=2,c=3),target="t"))
        cases = [dict(k=0,t=-3),dict(k=0,t=1),dict(k=1,t=100)]
        for span in (3,4):
            jobs.append(job(rows=cases,base=["k"],costs={},target="t",max_span=span))
        self.assertIn("Verified 258",verify(jobs))

    def test_wrong_endpoint(self):
        j=job(**selector())
        j["policies"][0][1]["branches"][0][1]["branches"][0][1]["interval"]=[1,1]
        with self.assertRaisesRegex(ValueError,"incorrect leaf"):
            verify([j])

    def test_wrong_witness(self):
        d=selector()
        del d["costs"]["mode"]
        j=job(**d)
        j["witness"]=[0,1]
        with self.assertRaisesRegex(ValueError,"invalid impossibility witness"):
            verify([j])

    def test_missing_branch(self):
        j=job(**selector())
        j["policies"][0][1]["branches"].pop()
        with self.assertRaisesRegex(ValueError,"incorrect leaf"):
            verify([j])

    def test_overpriced_but_accurate(self):
        d=dict(rows=[dict(a=0,b=0,t=0),dict(a=1,b=1,t=1)],
               base=[],costs=dict(a=1,b=3),target="t")
        j=job(**d)
        j["policies"][0][1]["field"]=1
        j["budget"]=3
        with self.assertRaisesRegex(ValueError,"cheaper policy"):
            verify([j])

    def test_understated_budget(self):
        j=job(**selector())
        j["budget"]=2
        with self.assertRaisesRegex(ValueError,"excessive cost"):
            verify([j])

    def test_frontier(self):
        from frontier import frontier
        design = dict(rows=[dict(a=a,b=b,t=10*a+b) for a in (0,1) for b in (0,1)],
                      costs=dict(a=2,b=1),base=[],target="t")
        points = frontier(design)
        self.assertEqual([(b,w) for b,w,_,_ in points],[(0,11),(1,10),(2,1),(3,0)])
        jobs = [encode(*pair) for _,_,upper,lower in points for pair in (upper,lower) if pair]
        self.assertIn("Verified 7",verify(jobs))
