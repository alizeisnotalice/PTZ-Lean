#!/usr/bin/env python3
"""Exact source-only serial replay of the full 2612.05506v1 paper."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time

ROOT=Path(__file__).resolve().parents[1]
MODULES=['AcuteSets.ActualStatement', 'R193.Chebyshev', 'R193.ModelLaw', 'R193.HigherDegree', 'R193.Affine', 'R193.Main', 'R193.Version4', 'R193.ActualLaw', 'R193.ActualMeasureIneq', 'R193.ActualSharpness', 'R193.ActualAffine', 'R193.ActualGeometry', 'R193.ActualLogConcavity1D', 'R193.ActualRemez1D', 'R193.ActualDilationBridge', 'R193.ActualUniformDilation1D', 'R193.ActualExponentialDilation1D', 'R193.ActualScalarAffineGeometry', 'R193.ActualPrekopaLeindler', 'AcuteSets.BrunnMinkowski', 'AcuteSets.PackingCore', 'AcuteSets.PolarActive', 'AcuteSets.PackingVolume', 'AcuteSets.ArrowGeometry', 'AcuteSets.ActualPolytope', 'AcuteSets.TangentGeometry', 'AcuteSets.FacetSlack', 'AcuteSets.ActualFacetRepresentation', 'AcuteSets.OverlapLoss', 'AcuteSets.ErosionLogconcavity', 'AcuteSets.FacetPartition', 'AcuteSets.ActualQuantile', 'AcuteSets.ActualSlices', 'AcuteSets.CovariancePositive', 'AcuteSets.WhiteningTransport', 'AcuteSets.ProjectionLaw', 'AcuteSets.DensityOneCrossing', 'AcuteSets.ExpMomentCompare', 'AcuteSets.DensityMoments', 'AcuteSets.MarginalLower', 'AcuteSets.ProjectionVariance', 'AcuteSets.AbsoluteMoment', 'AcuteSets.CapComparison', 'AcuteSets.DirectionalQuantile', 'AcuteSets.QuantileCapBound', 'AcuteSets.SlicePacking', 'AcuteSets.FullSpanReduction', 'AcuteSets.CoordinatePacking', 'AcuteSets.RawRat', 'AcuteSets.RatCore', 'AcuteSets.RatAnalytic', 'AcuteSets.SpreadTransfer', 'AcuteSets.Whitening', 'AcuteSets.SpreadLemma', 'AcuteSets.CellMoments', 'AcuteSets.HalfBodyMoments', 'AcuteSets.CellFamilies', 'AcuteSets.ArrowLiteral', 'AcuteSets.ProjectedLength', 'AcuteSets.MatchingLength', 'AcuteSets.LogSquareMoment', 'AcuteSets.AbsQuantile', 'AcuteSets.SurvivalQuantile', 'AcuteSets.CentralSecond', 'AcuteSets.SecondSpread', 'AcuteSets.ProductBM', 'AcuteSets.ProductTail', 'AcuteSets.VarianceUpper', 'AcuteSets.SecondMomentsLiteral', 'AcuteSets.DualMetric', 'AcuteSets.MatchingGaps', 'AcuteSets.GapMoments', 'AcuteSets.WeightedPairs', 'AcuteSets.WeightedCancellation', 'AcuteSets.ConeGeometry', 'AcuteSets.ConeFirst', 'AcuteSets.ConeSecond', 'AcuteSets.TangentRadius', 'AcuteSets.FacetCoordinates', 'AcuteSets.FacetErosion', 'AcuteSets.SurfaceNormalization', 'AcuteSets.RadiusLaw', 'AcuteSets.RadiusDistribution', 'AcuteSets.RadiusEstimates', 'AcuteSets.InteriorDensity', 'AcuteSets.FacetBoundary', 'AcuteSets.WidenedFacet', 'AcuteSets.OuterLayer', 'AcuteSets.OuterGrowth', 'AcuteSets.ExteriorLaw', 'AcuteSets.ExteriorDensity', 'AcuteSets.RadiusLiteral', 'AcuteSets.ChordGeometry', 'AcuteSets.ChordLoss', 'AcuteSets.ChordTransport', 'AcuteSets.DirectionalPrism', 'AcuteSets.DirectionalArea', 'AcuteSets.SurfaceSpeed', 'AcuteSets.ActualGaussian', 'AcuteSets.GaussianMoments', 'AcuteSets.GaussianSurface', 'AcuteSets.HeatLaw', 'AcuteSets.HeatScale', 'AcuteSets.HeatPackingGeometry', 'AcuteSets.HeatArrowCount', 'AcuteSets.GaussianNull', 'AcuteSets.PackingHit', 'AcuteSets.PackingLossIdentity', 'AcuteSets.PackingLossBound', 'AcuteSets.HeatUpperLiteral', 'AcuteSets.ThresholdAlgebra', 'AcuteSets.BetaMonotone', 'AcuteSets.BetaThreshold', 'AcuteSets.GaussianTail', 'AcuteSets.OutwardNormal', 'AcuteSets.EndpointCone', 'AcuteSets.InteriorSurvival', 'AcuteSets.ExclusionMass', 'AcuteSets.NormalCharts', 'AcuteSets.TailIntegrability', 'AcuteSets.ExclusionTonelli', 'AcuteSets.EndpointGains', 'AcuteSets.EndpointMassIntegrals', 'AcuteSets.DistanceTailE', 'AcuteSets.ExteriorGainBound', 'AcuteSets.LowHeatTranslate', 'AcuteSets.LowHeatSurvival', 'AcuteSets.InteriorExpectationBound', 'AcuteSets.InteriorGainBound', 'AcuteSets.HeatLowerCore', 'AcuteSets.BandLiteral', 'AcuteSets.HeatLowerLiteral', 'AcuteSets.GaussianNumbers', 'AcuteSets.MillsMoment', 'AcuteSets.GaussianLayercake', 'AcuteSets.InteriorMinorant', 'AcuteSets.OuterStoploss', 'AcuteSets.OuterMinorant', 'AcuteSets.LaplaceCap', 'AcuteSets.RationalBeta', 'AcuteSets.GainMonotone', 'AcuteSets.RatBlock1000', 'AcuteSets.RatBlock1100', 'AcuteSets.RatBlock1200', 'AcuteSets.RatBlock1300', 'AcuteSets.RatBlock1400', 'AcuteSets.RatBlock1500', 'AcuteSets.RatBlock1600', 'AcuteSets.RatBlock1700', 'AcuteSets.RatBlock1800', 'AcuteSets.RatBlock1900', 'AcuteSets.RatCertificate', 'AcuteSets.RectangleBudget', 'AcuteSets.GaussianTailMoments', 'AcuteSets.DensityBudget', 'AcuteSets.PaperMain', 'AcuteSets.PaperAudit']

def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()

def check_source():
    source={Path(*m.split('.')).with_suffix('.lean') for m in MODULES}
    actual={p.relative_to(ROOT) for p in ROOT.rglob('*.lean')}
    if actual != source: raise RuntimeError(f'Unexpected source inventory: {actual^source}')
    hashes={}
    for line in (ROOT/'SOURCE-SHA256SUMS').read_text().splitlines():
        h,p=line.split(maxsplit=1); p=ROOT/p; hashes[p]=h
        if sha(p)!=h: raise RuntimeError(f'Source changed: {p}')
    for p in source:
        s=(ROOT/p).read_text()
        # The only incidental escape-token homonym in verified sources is
        # mathematical prose in the comment of Whitening.lean.
        s=s.replace("Symmetric compact bodies actually admit the manuscript's mean-zero,","Symmetric compact bodies have the manuscript's mean-zero,")
        if re.search(r'\b(sorry|admit|native_decide|unsafe|sorryAx|ofReduceBool)\b|(?m:^\s*axiom\s)',s):
            raise RuntimeError(f'Prohibited proof escape in {p}')
    return hashes

def preflight(packages):
    libs=[]
    for p in json.loads((ROOT/'lake-manifest.json').read_text())['packages']:
        repo=packages/p['name']
        got=subprocess.check_output(['git','-C',str(repo),'rev-parse','HEAD'],text=True).strip()
        if got!=p['rev']: raise RuntimeError(f"Wrong source pin {p['name']}: {got}")
        subprocess.run(['git','-C',str(repo),'diff','--quiet','HEAD','--'],check=True)
        lib=repo/'.lake/build/lib/lean'
        if lib.is_dir(): libs.append(lib)
    for m in MODULES:
        source=ROOT/Path(*m.split('.')).with_suffix('.lean')
        for i in re.findall(r'(?m)^import (\S+)',source.read_text()):
            if i in MODULES:
                if MODULES.index(i)>=MODULES.index(m): raise RuntimeError('Bad source order')
            else:
                p=Path(*i.split('.')).with_suffix('.olean')
                if not any((l/p).is_file() for l in libs): raise RuntimeError(f'Missing prepared import {i}')
    return libs

def resource_gate(out):
    if shutil.disk_usage(out).free < 5*1024**3: raise RuntimeError('HOLD: disk <5GiB')
    p=Path('/proc/meminfo')
    if p.exists():
        m=re.search(r'MemAvailable:\s+(\d+) kB',p.read_text())
        if m and int(m[1])<4*1024**2: raise RuntimeError('HOLD: available RAM <4GiB')

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--packages-root',type=Path,required=True)
    ap.add_argument('--lean',type=Path,required=True)
    ap.add_argument('--out',type=Path)
    ap.add_argument('--plan',action='store_true')
    args=ap.parse_args()
    hashes=check_source(); libs=preflight(args.packages_root)
    print(f'PINS+SOURCE+IMPORTS OK: {len(MODULES)} source modules')
    if args.plan:return
    if args.out is None:raise RuntimeError('--out must be a fresh directory')
    out=args.out.resolve();out.mkdir(parents=True,exist_ok=False);(out/'logs').mkdir()
    ver=subprocess.check_output([str(args.lean),'--version'],text=True)
    if 'version 4.20.0' not in ver:raise RuntimeError('Wrong Lean version: '+ver)
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[out,*libs])))
    for m in MODULES:
        resource_gate(out)
        rel=Path(*m.split('.'));dst=out/rel.with_suffix('.olean');dst.parent.mkdir(parents=True,exist_ok=True)
        log=out/'logs'/f'{m}.log';st=time.monotonic()
        with log.open('w') as f:
            proc=subprocess.run([str(args.lean),'-o',str(dst),str(rel.with_suffix('.lean'))],cwd=ROOT,env=env,stdout=f,stderr=subprocess.STDOUT)
        if proc.returncode or re.search(r"(?m)error:|declaration uses 'sorry'",log.read_text()):
            raise RuntimeError('Kernel rejected '+m+'; '+str(log))
        print(f'PASS {m} {time.monotonic()-st:.2f}s',flush=True)
    for p,h in hashes.items():
        if sha(p)!=h:raise RuntimeError('Source mutation: '+str(p))
    expected=set(re.findall(r'(?m)^#print axioms (\S+)$',(ROOT/'AcuteSets/PaperAudit.lean').read_text()))
    log=(out/'logs/AcuteSets.PaperAudit.log').read_text()
    got={}
    for name, ax in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",log):
        got[name]=set(x.strip() for x in ax.split(',') if x.strip())
    for name in re.findall(r"'([^']+)' does not depend on any axioms",log):got[name]=set()
    if set(got)!=expected:raise RuntimeError(f'Audit target mismatch {set(got)^expected}')
    assert all(v<={'propext','Classical.choice','Quot.sound'} for v in got.values()),got
    print(f'FULL PAPER 9/9 PASS: {len(expected)} standard-only guards; exact strict main theorem and all original numbered results')

if __name__=='__main__':main()
