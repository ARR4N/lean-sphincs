module

public import Proof.Checkers.UnifiedFast

@[expose] public section

/-! Phase 2 fast kernel-verified checkers (`checkFastAuxFast`, `checkPoisEnvFast`, `IvPrecomp`,
`W30`, and `checkIntervalsFast3`). Every checker has a proven implication lemma lifting directly
to the original definitions in `Proof/Checkers/Unified.lean`. -/

set_option exponentiation.threshold 512

namespace leanSphincs.Security.Unified

open leanSphincs.Base.H0 leanSphincs.Security.H0

/-! ### Section 1: Fast `UEnv` checkers (`checkFastAuxFast` and `checkPoisEnvFast`) -/

private theorem yM1Hi_eq_p0 (D H k a n : ℕ) (hn : n < 9) :
    (((mkPrecomp0 D H k a).m1Hi.getD n 0 : ℕ) : ℚ) / (S64 : ℚ) = yM1Hi D H k a n := by
  have hget : (mkPrecomp0 D H k a).m1Hi.getD n 0 = qToN64Up (yM1Hi D H k a n) := by
    unfold mkPrecomp0
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hn, Option.map_some,
      Option.getD_some]
  rw [hget]
  have hnn : 0 ≤ (p1HiQ a n) ^ k * (2 : ℚ) ^ (D - H) := by unfold p1HiQ; positivity
  exact (rup64_eq_qToN64Up hnn).symm

private theorem yM1Lo_eq_p0 (D H k a n : ℕ) (hn : n < 9) :
    (((mkPrecomp0 D H k a).m1Lo.getD n 0 : ℕ) : ℚ) / (S64 : ℚ) = yM1Lo D H k a n := by
  have hget : (mkPrecomp0 D H k a).m1Lo.getD n 0 = qToN64Lo (yM1Lo D H k a n) := by
    unfold mkPrecomp0
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hn, Option.map_some,
      Option.getD_some]
  rw [hget]
  have hnn : 0 ≤ (p1LoQ a n) ^ k * (2 : ℚ) ^ (D - H) := by unfold p1LoQ; positivity
  exact (rdown64_eq_qToN64Lo hnn).symm

private theorem yM2Hi_eq_p0 (D H k a n : ℕ) (hn : n < 9) :
    (((mkPrecomp0 D H k a).m2Hi.getD n 0 : ℕ) : ℚ) / (S64 : ℚ) = yM2Hi D H k a n := by
  have hget : (mkPrecomp0 D H k a).m2Hi.getD n 0 = qToN64Up (yM2Hi D H k a n) := by
    unfold mkPrecomp0
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hn, Option.map_some,
      Option.getD_some]
  rw [hget]
  have hnn : 0 ≤ (p2HiQ a n) ^ k * (2 : ℚ) ^ (2 * (D - H)) := by unfold p2HiQ; positivity
  exact (rup64_eq_qToN64Up hnn).symm

/-- Precomputed per-count moments and small-count summaries for exact `cellMeanHi`/`cellVarHi` evaluation. -/
structure CovPre where
  m1_4 : ℚ
  m1_5 : ℚ
  m1_6 : ℚ
  m1_7 : ℚ
  m1_8 : ℚ
  vb_4 : ℚ
  vb_5 : ℚ
  vb_6 : ℚ
  vb_7 : ℚ
  vb_8 : ℚ
  smM1_4 : ℚ
  smM1_5 : ℚ
  smV_4 : ℚ
  smV_5 : ℚ

def mkCovPre (p0 : Precomp0) (env : PoisEnvCert) : CovPre :=
  let m1Hi (n : ℕ) : ℚ := (p0.m1Hi.getD n 0 : ℚ) / (S64 : ℚ)
  let m1Lo (n : ℕ) : ℚ := (p0.m1Lo.getD n 0 : ℚ) / (S64 : ℚ)
  let m2Hi (n : ℕ) : ℚ := (p0.m2Hi.getD n 0 : ℚ) / (S64 : ℚ)
  let vb (n : ℕ) : ℚ := let v := m2Hi n - m1Lo n ^ 2; if v ≤ 0 then 0 else v
  let smM1_4 := ((List.range 4).map fun n => (env.pW.getD n 0 / env.pSm3Lo) * m1Hi n).sum
  let smM1_5 := ((List.range 5).map fun n => (env.pW.getD n 0 / env.pSmLo) * m1Hi n).sum
  let smM2_4 := ((List.range 4).map fun n => (env.pW.getD n 0 / env.pSm3Lo) * m2Hi n).sum
  let smM1Lo_4 := ((List.range 4).map fun n => (env.pWLo.getD n 0 / env.pSm3Hi) * m1Lo n).sum
  let smV_4 := let v := smM2_4 - smM1Lo_4 ^ 2; if v ≤ 0 then 0 else v
  let smM2_5 := ((List.range 5).map fun n => (env.pW.getD n 0 / env.pSmLo) * m2Hi n).sum
  let smM1Lo_5 := ((List.range 5).map fun n => (env.pWLo.getD n 0 / env.pSmHi) * m1Lo n).sum
  let smV_5 := let v := smM2_5 - smM1Lo_5 ^ 2; if v ≤ 0 then 0 else v
  ⟨m1Hi 4, m1Hi 5, m1Hi 6, m1Hi 7, m1Hi 8,
   vb 4, vb 5, vb 6, vb 7, vb 8,
   smM1_4, smM1_5, smV_4, smV_5⟩

def cellMeanHiPre (cp : CovPre) (b : ℕ) (c : UCell) : ℚ :=
  let sm := if c.1.isSome then cp.smM1_4 else cp.smM1_5
  (n4OfQ c : ℚ) * cp.m1_4 + (c.2.1 : ℚ) * cp.m1_5 + (c.2.2.1 : ℚ) * cp.m1_6 +
    (c.2.2.2.1 : ℚ) * cp.m1_7 + (c.2.2.2.2 : ℚ) * cp.m1_8 +
    ((2 ^ b - cellSumQ c : ℕ) : ℚ) * sm

def cellVarHiPre (cp : CovPre) (b : ℕ) (c : UCell) : ℚ :=
  let smV := if c.1.isSome then cp.smV_4 else cp.smV_5
  (n4OfQ c : ℚ) * cp.vb_4 + (c.2.1 : ℚ) * cp.vb_5 + (c.2.2.1 : ℚ) * cp.vb_6 +
    (c.2.2.2.1 : ℚ) * cp.vb_7 + (c.2.2.2.2 : ℚ) * cp.vb_8 +
    ((2 ^ b - cellSumQ c : ℕ) : ℚ) * smV

def checkCovInfoFast (cp : CovPre) (b : ℕ) :
    List ℚ → List UCell → List (ℚ × ℚ × ℚ) → Bool
  | [], [], [] => true
  | p :: ps, c :: cs, (p', m', v') :: rest =>
      decide (p' = p) &&
      decide (m' = cellMeanHiPre cp b c) &&
      decide (v' = cellVarHiPre cp b c) &&
      checkCovInfoFast cp b ps cs rest
  | _, _, _ => false

def checkFastAuxFast (D H b k a : ℕ) (p0 : Precomp0) (envE envD : PoisEnvCert)
    (excTabs nearTabs p1Tabs : List HingeTableCert)
    (deltaCands : List DeltaCandCert) (aux : UnifiedFastAux) : Bool :=
  let _ := (D, H, k, a)
  let cp := mkCovPre p0 envE
  decide (aux.nCellsE = envE.cells.length) &&
  decide (aux.nCellsD = envD.cells.length) &&
  decide (aux.dcLen = deltaCands.length) &&
  decide (envE.cellP.length = envE.cells.length) &&
  envE.cellP.all (fun p => decide (0 ≤ p)) &&
  decide (envE.tail < 1) &&
  decide (envD.cellPLo.length = envD.cells.length) &&
  allZipFast (fun (thr, hs) tab =>
    decide (thr = tab.thr) &&
    decide (hs.length = envE.cells.length) &&
    allZipFast (fun h ch => decide (h = ch.val)) hs tab.certs) aux.excVals excTabs &&
  allZipFast (fun (thr, s) tab =>
    decide (thr = tab.thr) &&
    decide (tab.certs.length = envE.cells.length) &&
    decide (s = sumZipFast (fun p ch => p * ch.val) envE.cellP tab.certs)) aux.nearSums nearTabs &&
  allZipFast (fun (thr, s) tab =>
    decide (thr = tab.thr) &&
    decide (tab.certs.length = envE.cells.length) &&
    decide (s = sumZipFast (fun p ch => p * ch.val) envE.cellP tab.certs)) aux.p1Sums p1Tabs &&
  checkCovInfoFast cp b envE.cellP envE.cells aux.covInfo &&
  (match aux.dcTree.checkWf with
   | some n => decide (n = deltaCands.length)
   | none => false) &&
  allZipFast (fun (cid, rIdx, keep) dc =>
    decide (cid = dc.cellIdx) &&
    decide (rIdx < aux.rGrid.length) &&
    decide (aux.rGrid.getD rIdx 0 = dc.rEff) &&
    decide (keep = if dc.pCut.val ≤ 1 then 1 - dc.pCut.val else 0)) aux.dcTree.toList deltaCands

private theorem cellMeanHiPre_eq (D H b k a : ℕ) (env : PoisEnvCert) (c : UCell) :
    cellMeanHiPre (mkCovPre (mkPrecomp0 D H k a) env) b c = cellMeanHi D H b k a 0 env c := by
  unfold cellMeanHiPre mkCovPre cellMeanHi varM1Hi smCutQ envPSmLo
  dsimp only [↓reduceIte]
  rw [yM1Hi_eq_p0 D H k a 4 (by omega), yM1Hi_eq_p0 D H k a 5 (by omega),
      yM1Hi_eq_p0 D H k a 6 (by omega), yM1Hi_eq_p0 D H k a 7 (by omega),
      yM1Hi_eq_p0 D H k a 8 (by omega)]
  cases c.1.isSome <;> simp only [↓reduceIte, Bool.false_eq_true]
  · congr 3; apply List.map_congr_left; intro n hn
    rw [List.mem_range] at hn; rw [yM1Hi_eq_p0 D H k a n (by omega)]
  · congr 3; apply List.map_congr_left; intro n hn
    rw [List.mem_range] at hn; rw [yM1Hi_eq_p0 D H k a n (by omega)]

private theorem cellVarHiPre_eq (D H b k a : ℕ) (env : PoisEnvCert) (c : UCell) :
    cellVarHiPre (mkCovPre (mkPrecomp0 D H k a) env) b c = cellVarHi D H b k a 0 env c := by
  unfold cellVarHiPre mkCovPre cellVarHi varBinHi varM2Hi varM1Lo smCutQ envPSmLo envPSmHi
  dsimp only [↓reduceIte]
  simp only [yM1Lo_eq_p0 D H k a 4 (by omega), yM1Lo_eq_p0 D H k a 5 (by omega),
      yM1Lo_eq_p0 D H k a 6 (by omega), yM1Lo_eq_p0 D H k a 7 (by omega),
      yM1Lo_eq_p0 D H k a 8 (by omega),
      yM2Hi_eq_p0 D H k a 4 (by omega), yM2Hi_eq_p0 D H k a 5 (by omega),
      yM2Hi_eq_p0 D H k a 6 (by omega), yM2Hi_eq_p0 D H k a 7 (by omega),
      yM2Hi_eq_p0 D H k a 8 (by omega)]
  have hsm : (if c.1.isSome = true then
      let v := ((List.range 4).map fun n => (env.pW.getD n 0 / env.pSm3Lo) * (((mkPrecomp0 D H k a).m2Hi.getD n 0 : ℚ) / (S64 : ℚ))).sum -
        (((List.range 4).map fun n => (env.pWLo.getD n 0 / env.pSm3Hi) * (((mkPrecomp0 D H k a).m1Lo.getD n 0 : ℚ) / (S64 : ℚ))).sum) ^ 2
      if v ≤ 0 then 0 else v
    else
      let v := ((List.range 5).map fun n => (env.pW.getD n 0 / env.pSmLo) * (((mkPrecomp0 D H k a).m2Hi.getD n 0 : ℚ) / (S64 : ℚ))).sum -
        (((List.range 5).map fun n => (env.pWLo.getD n 0 / env.pSmHi) * (((mkPrecomp0 D H k a).m1Lo.getD n 0 : ℚ) / (S64 : ℚ))).sum) ^ 2
      if v ≤ 0 then 0 else v) =
    (let v := ((List.range (if c.1.isSome = true then 4 else 5)).map fun n =>
        (env.pW.getD n 0 / (if c.1.isSome = true then env.pSm3Lo else env.pSmLo)) * yM2Hi D H k a n).sum -
      (((List.range (if c.1.isSome = true then 4 else 5)).map fun n =>
        (env.pWLo.getD n 0 / (if c.1.isSome = true then env.pSm3Hi else env.pSmHi)) * yM1Lo D H k a n).sum) ^ 2
     if v ≤ 0 then 0 else v) := by
    cases c.1.isSome <;> simp only [↓reduceIte, Bool.false_eq_true]
    · have h1 : ((List.range 5).map fun n => (env.pW.getD n 0 / env.pSmLo) * (((mkPrecomp0 D H k a).m2Hi.getD n 0 : ℚ) / (S64 : ℚ))) =
          ((List.range 5).map fun n => (env.pW.getD n 0 / env.pSmLo) * yM2Hi D H k a n) := by
        apply List.map_congr_left; intro n hn; rw [List.mem_range] at hn; rw [yM2Hi_eq_p0 D H k a n (by omega)]
      have h2 : ((List.range 5).map fun n => (env.pWLo.getD n 0 / env.pSmHi) * (((mkPrecomp0 D H k a).m1Lo.getD n 0 : ℚ) / (S64 : ℚ))) =
          ((List.range 5).map fun n => (env.pWLo.getD n 0 / env.pSmHi) * yM1Lo D H k a n) := by
        apply List.map_congr_left; intro n hn; rw [List.mem_range] at hn; rw [yM1Lo_eq_p0 D H k a n (by omega)]
      rw [h1, h2]
    · have h1 : ((List.range 4).map fun n => (env.pW.getD n 0 / env.pSm3Lo) * (((mkPrecomp0 D H k a).m2Hi.getD n 0 : ℚ) / (S64 : ℚ))) =
          ((List.range 4).map fun n => (env.pW.getD n 0 / env.pSm3Lo) * yM2Hi D H k a n) := by
        apply List.map_congr_left; intro n hn; rw [List.mem_range] at hn; rw [yM2Hi_eq_p0 D H k a n (by omega)]
      have h2 : ((List.range 4).map fun n => (env.pWLo.getD n 0 / env.pSm3Hi) * (((mkPrecomp0 D H k a).m1Lo.getD n 0 : ℚ) / (S64 : ℚ))) =
          ((List.range 4).map fun n => (env.pWLo.getD n 0 / env.pSm3Hi) * yM1Lo D H k a n) := by
        apply List.map_congr_left; intro n hn; rw [List.mem_range] at hn; rw [yM1Lo_eq_p0 D H k a n (by omega)]
      rw [h1, h2]
  rw [hsm]
  simp only [↓reduceIte]

private theorem checkCovInfoFast_eq (D H b k a : ℕ) (env : PoisEnvCert) :
    ∀ (ps : List ℚ) (cs : List UCell) (info : List (ℚ × ℚ × ℚ)),
      checkCovInfoFast (mkCovPre (mkPrecomp0 D H k a) env) b ps cs info =
        checkCovInfo D H b k a env ps cs info
  | [], [], [] => rfl
  | p :: ps, c :: cs, (p', m', v') :: rest => by
      simp only [checkCovInfoFast, checkCovInfo, cellMeanHiPre_eq, cellVarHiPre_eq,
        checkCovInfoFast_eq D H b k a env ps cs rest]
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: _, _ :: _, [] => rfl
  | [], [], _ :: _ => rfl

theorem checkFastAux_of_fast {D H b k a : ℕ} {p0 : Precomp0} {envE envD : PoisEnvCert}
    {excTabs nearTabs p1Tabs : List HingeTableCert}
    {deltaCands : List DeltaCandCert} {aux : UnifiedFastAux}
    (hp0 : p0 = mkPrecomp0 D H k a)
    (hok : checkFastAuxFast D H b k a p0 envE envD excTabs nearTabs p1Tabs deltaCands aux = true) :
    checkFastAux D H b k a envE envD excTabs nearTabs p1Tabs deltaCands aux = true := by
  subst hp0
  unfold checkFastAuxFast at hok
  dsimp only at hok
  unfold checkFastAux
  rwa [checkCovInfoFast_eq] at hok

/-! ### Section 1b: 128-bit `PowSplit7` (upper & lower) and `checkPoisEnvFast` -/

def powLoGoN (scale : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | _ + 1, _, 0 => scale
  | bits + 1, m, e =>
      let h := powLoGoN scale bits ((m * m) / scale) (e / 2)
      if e % 2 == 0 then h else (m * h) / scale

def powUpN128 (m e : ℕ) : ℕ := powUpGoN S128 S128m1 32 m e
def powLoN128 (m e : ℕ) : ℕ := powLoGoN S128 32 m e

def sq128Up (x : ℕ) : ℕ := (x * x + S128m1) / S128
def mul128Up (x h : ℕ) : ℕ := (x * h + S128m1) / S128
def sq128Lo (x : ℕ) : ℕ := (x * x) / S128
def mul128Lo (x h : ℕ) : ℕ := (x * h) / S128

def qToN128Up (q : ℚ) : ℕ := (q.num.toNat * S128 + q.den - 1) / q.den
def qToN128Lo (q : ℚ) : ℕ := (q.num.toNat * S128) / q.den

def mkPowSplit7Up128 (m topQ : ℕ) : PowSplit7 :=
  let m1 := sq128Up m; let m2 := sq128Up m1; let m3 := sq128Up m2
  let m4 := sq128Up m3; let m5 := sq128Up m4; let m6 := sq128Up m5; let m7 := sq128Up m6
  ⟨m, m1, m2, m3, m4, m5, m6, topQ, powUpGoN S128 S128m1 25 m7 topQ⟩

def evalPowSplit7Up128 (ps : PowSplit7) (e : ℕ) : ℕ :=
  if e / 128 == ps.topQ then
    let h6 := if (e / 64) % 2 == 0 then ps.topVal else mul128Up ps.m6 ps.topVal
    let h5 := if (e / 32) % 2 == 0 then h6 else mul128Up ps.m5 h6
    let h4 := if (e / 16) % 2 == 0 then h5 else mul128Up ps.m4 h5
    let h3 := if (e / 8) % 2 == 0 then h4 else mul128Up ps.m3 h4
    let h2 := if (e / 4) % 2 == 0 then h3 else mul128Up ps.m2 h3
    let h1 := if (e / 2) % 2 == 0 then h2 else mul128Up ps.m1 h2
    if e % 2 == 0 then h1 else mul128Up ps.m0 h1
  else
    powUpN128 ps.m0 e

def mkPowSplit7Lo128 (m topQ : ℕ) : PowSplit7 :=
  let m1 := sq128Lo m; let m2 := sq128Lo m1; let m3 := sq128Lo m2
  let m4 := sq128Lo m3; let m5 := sq128Lo m4; let m6 := sq128Lo m5; let m7 := sq128Lo m6
  ⟨m, m1, m2, m3, m4, m5, m6, topQ, powLoGoN S128 25 m7 topQ⟩

def evalPowSplit7Lo128 (ps : PowSplit7) (e : ℕ) : ℕ :=
  if e / 128 == ps.topQ then
    let h6 := if (e / 64) % 2 == 0 then ps.topVal else mul128Lo ps.m6 ps.topVal
    let h5 := if (e / 32) % 2 == 0 then h6 else mul128Lo ps.m5 h6
    let h4 := if (e / 16) % 2 == 0 then h5 else mul128Lo ps.m4 h5
    let h3 := if (e / 8) % 2 == 0 then h4 else mul128Lo ps.m3 h4
    let h2 := if (e / 4) % 2 == 0 then h3 else mul128Lo ps.m2 h3
    let h1 := if (e / 2) % 2 == 0 then h2 else mul128Lo ps.m1 h2
    if e % 2 == 0 then h1 else mul128Lo ps.m0 h1
  else
    powLoN128 ps.m0 e

private theorem le_qToN128Up {q : ℚ} (hq : 0 ≤ q) : q ≤ (qToN128Up q : ℚ) / (S128 : ℚ) := by
  unfold qToN128Up
  rw [le_div_iff₀ (by rw [S128_cast]; positivity)]
  conv_lhs => rw [← rat_nonneg_eq_div hq]
  rw [div_mul_eq_mul_div]
  have h := div_le_cdiv_nat (q.num.toNat * S128) q.den q.den_pos
  rwa [Nat.cast_mul] at h

private theorem qToN128Lo_le {q : ℚ} (hq : 0 ≤ q) : (qToN128Lo q : ℚ) / (S128 : ℚ) ≤ q := by
  unfold qToN128Lo
  rw [div_le_iff₀ (by rw [S128_cast]; positivity)]
  conv_rhs => rw [← rat_nonneg_eq_div hq]
  rw [div_mul_eq_mul_div]
  have h := nat_div_le_div (q.num.toNat * S128) q.den q.den_pos
  rwa [Nat.cast_mul] at h

private theorem powUpGoN_step_128 (bits m e : ℕ) (he : e ≠ 0) :
    powUpGoN S128 S128m1 (bits + 1) m e =
      let h := powUpGoN S128 S128m1 bits (sq128Up m) (e / 2)
      if e % 2 == 0 then h else mul128Up m h := by
  cases e with
  | zero => contradiction
  | succ k => rfl

private theorem evalPowSplit7Up128_eq (m topQ e : ℕ) (he : 128 ≤ e) :
    evalPowSplit7Up128 (mkPowSplit7Up128 m topQ) e = powUpN128 m e := by
  unfold evalPowSplit7Up128 mkPowSplit7Up128 powUpN128
  dsimp only
  by_cases hq : e / 128 = topQ
  · simp only [beq_iff_eq.mpr hq, ↓reduceIte]
    have h0 : e ≠ 0 := by omega
    have h1 : e / 2 ≠ 0 := by omega
    have h2 : e / 2 / 2 ≠ 0 := by omega
    have h3 : e / 2 / 2 / 2 ≠ 0 := by omega
    have h4 : e / 2 / 2 / 2 / 2 ≠ 0 := by omega
    have h5 : e / 2 / 2 / 2 / 2 / 2 ≠ 0 := by omega
    have h6 : e / 2 / 2 / 2 / 2 / 2 / 2 ≠ 0 := by omega
    rw [powUpGoN_step_128 31 m e h0, powUpGoN_step_128 30 _ (e / 2) h1,
        powUpGoN_step_128 29 _ _ h2, powUpGoN_step_128 28 _ _ h3,
        powUpGoN_step_128 27 _ _ h4, powUpGoN_step_128 26 _ _ h5,
        powUpGoN_step_128 25 _ _ h6]
    have d2 : e / 2 / 2 = e / 4 := by omega
    have d3 : e / 4 / 2 = e / 8 := by omega
    have d4 : e / 8 / 2 = e / 16 := by omega
    have d5 : e / 16 / 2 = e / 32 := by omega
    have d6 : e / 32 / 2 = e / 64 := by omega
    have d7 : e / 64 / 2 = e / 128 := by omega
    rw [d2, d3, d4, d5, d6, d7, hq]
  · simp only [beq_false_of_ne hq, Bool.false_eq_true, ↓reduceIte]

private theorem powLoGoN_step_128 (bits m e : ℕ) (he : e ≠ 0) :
    powLoGoN S128 (bits + 1) m e =
      let h := powLoGoN S128 bits (sq128Lo m) (e / 2)
      if e % 2 == 0 then h else mul128Lo m h := by
  cases e with
  | zero => contradiction
  | succ k => rfl

private theorem evalPowSplit7Lo128_eq (m topQ e : ℕ) (he : 128 ≤ e) :
    evalPowSplit7Lo128 (mkPowSplit7Lo128 m topQ) e = powLoN128 m e := by
  unfold evalPowSplit7Lo128 mkPowSplit7Lo128 powLoN128
  dsimp only
  by_cases hq : e / 128 = topQ
  · simp only [beq_iff_eq.mpr hq, ↓reduceIte]
    have h0 : e ≠ 0 := by omega
    have h1 : e / 2 ≠ 0 := by omega
    have h2 : e / 2 / 2 ≠ 0 := by omega
    have h3 : e / 2 / 2 / 2 ≠ 0 := by omega
    have h4 : e / 2 / 2 / 2 / 2 ≠ 0 := by omega
    have h5 : e / 2 / 2 / 2 / 2 / 2 ≠ 0 := by omega
    have h6 : e / 2 / 2 / 2 / 2 / 2 / 2 ≠ 0 := by omega
    rw [powLoGoN_step_128 31 m e h0, powLoGoN_step_128 30 _ (e / 2) h1,
        powLoGoN_step_128 29 _ _ h2, powLoGoN_step_128 28 _ _ h3,
        powLoGoN_step_128 27 _ _ h4, powLoGoN_step_128 26 _ _ h5,
        powLoGoN_step_128 25 _ _ h6]
    have d2 : e / 2 / 2 = e / 4 := by omega
    have d3 : e / 4 / 2 = e / 8 := by omega
    have d4 : e / 8 / 2 = e / 16 := by omega
    have d5 : e / 16 / 2 = e / 32 := by omega
    have d6 : e / 32 / 2 = e / 64 := by omega
    have d7 : e / 64 / 2 = e / 128 := by omega
    rw [d2, d3, d4, d5, d6, d7, hq]
  · simp only [beq_false_of_ne hq, Bool.false_eq_true, ↓reduceIte]

private theorem powLoGoN_le_powLoGo (P : ℕ) :
    ∀ (bits : ℕ) {x : ℚ} {m : ℕ} (e : ℕ),
      0 ≤ x → (m : ℚ) / (2 : ℚ) ^ P ≤ x →
      (powLoGoN (2 ^ P) bits m e : ℚ) / (2 : ℚ) ^ P ≤ powLoGo P bits x e
  | 0, _, _, _, _, _ => by simp [powLoGoN, powLoGo]
  | _ + 1, _, _, 0, _, _ => by
      simp only [powLoGoN, powLoGo, Nat.cast_pow, Nat.cast_ofNat]
      rw [div_self (by positivity)]
  | bits + 1, x, m, e + 1, hx, hmx => by
      simp only [powLoGoN, powLoGo]
      have h2p : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
      have h2pPos : 0 < 2 ^ P := Nat.two_pow_pos P
      have hsq : (((m * m) / 2 ^ P : ℕ) : ℚ) / (2 : ℚ) ^ P ≤ rdown (x * x) P := by
        unfold rdown
        apply div_le_div_of_nonneg_right _ (le_of_lt h2p)
        have h1 : (((m * m) / 2 ^ P : ℕ) : ℚ) ≤ ((m * m : ℕ) : ℚ) / ((2 ^ P : ℕ) : ℚ) :=
          nat_div_le_div (m * m) (2 ^ P) h2pPos
        have h2 : ((m * m : ℕ) : ℚ) / ((2 ^ P : ℕ) : ℚ) ≤ x * x * (2 : ℚ) ^ P := by
          have hm2 := mul_le_mul hmx hmx (by positivity) hx
          have h3 := mul_le_mul_of_nonneg_right hm2 (le_of_lt h2p)
          have heq : (m : ℚ) / (2 : ℚ) ^ P * ((m : ℚ) / (2 : ℚ) ^ P) * (2 : ℚ) ^ P =
              ((m * m : ℕ) : ℚ) / ((2 ^ P : ℕ) : ℚ) := by push_cast; field_simp
          rwa [heq] at h3
        have hfl : (((m * m) / 2 ^ P : ℕ) : ℤ) ≤ ⌊x * x * (2 : ℚ) ^ P⌋ := by
          rw [Int.le_floor]; exact_mod_cast le_trans h1 h2
        have hflQ : ((((m * m) / 2 ^ P : ℕ) : ℤ) : ℚ) ≤ (⌊x * x * (2 : ℚ) ^ P⌋ : ℚ) := Int.cast_le.mpr hfl
        rwa [Int.cast_natCast] at hflQ
      have hrnn : 0 ≤ rdown (x * x) P := by
        unfold rdown; apply div_nonneg _ (by positivity)
        exact_mod_cast Int.floor_nonneg.mpr (mul_nonneg (mul_nonneg hx hx) (by positivity))
      have ih := powLoGoN_le_powLoGo P bits ((e + 1) / 2) hrnn hsq
      by_cases hev : (e + 1) % 2 = 0
      · simp only [hev, beq_self_eq_true, ↓reduceIte]; exact ih
      · have hbf : ((e + 1) % 2 == 0) = false := beq_false_of_ne hev
        simp only [hev, hbf, Bool.false_eq_true, ↓reduceIte]
        unfold rdown
        apply div_le_div_of_nonneg_right _ (le_of_lt h2p)
        set hN := powLoGoN (2 ^ P) bits (m * m / 2 ^ P) ((e + 1) / 2)
        set hQ := powLoGo P bits (rdown (x * x) P) ((e + 1) / 2)
        have h1 : (((m * hN) / 2 ^ P : ℕ) : ℚ) ≤ ((m * hN : ℕ) : ℚ) / ((2 ^ P : ℕ) : ℚ) :=
          nat_div_le_div (m * hN) (2 ^ P) h2pPos
        have h2 : ((m * hN : ℕ) : ℚ) / ((2 ^ P : ℕ) : ℚ) ≤ x * hQ * (2 : ℚ) ^ P := by
          have hm2 := mul_le_mul hmx ih (by positivity) hx
          have h3 := mul_le_mul_of_nonneg_right hm2 (le_of_lt h2p)
          have heq : (m : ℚ) / (2 : ℚ) ^ P * ((hN : ℚ) / (2 : ℚ) ^ P) * (2 : ℚ) ^ P =
              ((m * hN : ℕ) : ℚ) / ((2 ^ P : ℕ) : ℚ) := by push_cast; field_simp
          rwa [heq] at h3
        have hfl : (((m * hN) / 2 ^ P : ℕ) : ℤ) ≤ ⌊x * hQ * (2 : ℚ) ^ P⌋ := by
          rw [Int.le_floor]; exact_mod_cast le_trans h1 h2
        have hflQ : ((((m * hN) / 2 ^ P : ℕ) : ℤ) : ℚ) ≤ (⌊x * hQ * (2 : ℚ) ^ P⌋ : ℚ) := Int.cast_le.mpr hfl
        rwa [Int.cast_natCast] at hflQ

private theorem powUpQ_le_powUpN128 {x : ℚ} {m : ℕ} (e : ℕ) (hx : 0 ≤ x)
    (hxm : x ≤ (m : ℚ) / (S128 : ℚ)) :
    powUpQ 128 x e ≤ (powUpN128 m e : ℚ) / (S128 : ℚ) := by
  unfold powUpQ powUpN128
  rw [S128_cast] at hxm ⊢
  rw [S128_eq, S128m1_eq]
  exact powUpGo_le_powUpGoN 128 32 e hx hxm

private theorem powLoN128_le_powLoQ {x : ℚ} {m : ℕ} (e : ℕ) (hx : 0 ≤ x)
    (hmx : (m : ℚ) / (S128 : ℚ) ≤ x) :
    (powLoN128 m e : ℚ) / (S128 : ℚ) ≤ powLoQ 128 x e := by
  unfold powLoQ powLoN128
  rw [S128_cast] at hmx ⊢
  rw [S128_eq]
  exact powLoGoN_le_powLoGo 128 32 e hx hmx

/-- Fast checker for `checkPoisEnv`, precomputing `cellMeanLo` moments and 128-bit `PowSplit7` tables once. -/
def checkPoisEnvFast (D H b k a N : ℕ) (p0 : Precomp0) (env : PoisEnvCert) : Bool :=
  let S := N + env.kMax
  let m := S - 1
  let lam := (2 ^ b : ℚ) * env.mu
  let delta := lam - (m : ℚ)
  let eLo := delta * delta / (2 * (m : ℚ)) - delta * delta * delta / (3 * (m : ℚ) * (m : ℚ))
  if !(decide (0 < env.mu) && decide (env.mu < 45) && decide (env.mu < (2 : ℚ) ^ env.sExp) &&
       decide (2 ^ b < 2 ^ 32) && decide (2 ≤ S) && decide (0 < delta) && decide (0 ≤ eLo) &&
       decide (0 < env.tail) && decide (env.tail < 1) &&
       decide (env.pW.length = 45) && decide (env.pW.all fun x => decide (0 ≤ x)) &&
       decide (env.pWLo.length = 10) && decide (env.pWLo.all fun x => decide (0 ≤ x)) &&
       decide (0 < env.pSmLo) && decide (env.pSmHi ≤ 1) &&
       decide (0 < env.pSm3Lo) && decide (env.pSm3Hi ≤ 1) &&
       decide (0 ≤ env.pSmHi) && decide (0 ≤ env.pSm3Hi)) then false
  else
    let eTailQ : ℚ := (expLowNat S64 eLo.num.toNat eLo.den env.jTail : ℚ) / (S64 : ℚ)
    let eExpQ : ℚ := (expLowNat S64 env.mu.num.toNat env.mu.den env.jExp : ℚ) / (S64 : ℚ)
    let eUpQ : ℚ := (expUpN S128 S128m1 env.mu.num.toNat env.mu.den env.sExp : ℚ) / (S128 : ℚ)
    let cellSumP := env.cellPLo.sum
    let sumP := ((List.range 44).map fun n => env.pW.getD n 0 * yM1Hi D H k a n).sum
    let sumC := ((List.range 44).map fun n => env.pW.getD n 0 * yN1Hi D H k a n).sum
    let tail44 := env.pW.getD 44 0 / (1 - env.mu / 45)
    -- Precompute `cellMeanLo` moments once for var = 0 (from `p0.m1Lo`) and var = 1 (`yN1Lo`)
    let m0 (n : ℕ) : ℚ := (p0.m1Lo.getD n 0 : ℚ) / (S64 : ℚ)
    let m1s : List ℚ := (List.range 9).map (yN1Lo D H k a)
    let m1 (n : ℕ) : ℚ := m1s.getD n 0
    let sm0_4 := ((List.range 4).map fun n => (env.pWLo.getD n 0 / env.pSm3Hi) * m0 n).sum
    let sm0_5 := ((List.range 5).map fun n => (env.pWLo.getD n 0 / env.pSmHi) * m0 n).sum
    let sm1_4 := ((List.range 4).map fun n => (env.pWLo.getD n 0 / env.pSm3Hi) * m1 n).sum
    let sm1_5 := ((List.range 5).map fun n => (env.pWLo.getD n 0 / env.pSmHi) * m1 n).sum
    let m0_4 := m0 4; let m0_5 := m0 5; let m0_6 := m0 6; let m0_7 := m0 7; let m0_8 := m0 8
    let m1_4 := m1 4; let m1_5 := m1 5; let m1_6 := m1 6; let m1_7 := m1 7; let m1_8 := m1 8
    let cmLo0 (c : UCell) : ℚ :=
      (n4OfQ c : ℚ) * m0_4 + (c.2.1 : ℚ) * m0_5 + (c.2.2.1 : ℚ) * m0_6 +
      (c.2.2.2.1 : ℚ) * m0_7 + (c.2.2.2.2 : ℚ) * m0_8 +
      ((2 ^ b - cellSumQ c : ℕ) : ℚ) * (if c.1.isSome then sm0_4 else sm0_5)
    let cmLo1 (c : UCell) : ℚ :=
      (n4OfQ c : ℚ) * m1_4 + (c.2.1 : ℚ) * m1_5 + (c.2.2.1 : ℚ) * m1_6 +
      (c.2.2.2.1 : ℚ) * m1_7 + (c.2.2.2.2 : ℚ) * m1_8 +
      ((2 ^ b - cellSumQ c : ℕ) : ℚ) * (if c.1.isSome then sm1_4 else sm1_5)
    let cellsMeanPLo := sumZipFast (fun c p => p * cmLo0 c) env.cells env.cellPLo
    let cellsMeanCLo := sumZipFast (fun c p => p * cmLo1 c) env.cells env.cellPLo
    -- Precompute 128-bit PowSplit7 tables for the 4 small-count bases
    let topQ := (2 ^ b - 1) / 128
    let psHi := mkPowSplit7Up128 (qToN128Up env.pSmHi) topQ
    let ps3Hi := mkPowSplit7Up128 (qToN128Up env.pSm3Hi) topQ
    let psLo := mkPowSplit7Lo128 (qToN128Lo env.pSmLo) topQ
    let ps3Lo := mkPowSplit7Lo128 (qToN128Lo env.pSm3Lo) topQ
    let pw4 := env.pW.getD 4 0; let pw5 := env.pW.getD 5 0; let pw6 := env.pW.getD 6 0
    let pw7 := env.pW.getD 7 0; let pw8 := env.pW.getD 8 0
    let pwl4 := env.pWLo.getD 4 0; let pwl5 := env.pWLo.getD 5 0; let pwl6 := env.pWLo.getD 6 0
    let pwl7 := env.pWLo.getD 7 0; let pwl8 := env.pWLo.getD 8 0
    let rec checkCells : List UCell → List ℚ → List ℚ → Bool
      | [], [], [] => true
      | c :: cs, p :: ps, pL :: pLs =>
          let n4 := n4OfQ c
          let eSm := 2 ^ b - cellSumQ c
          let cnt : ℚ := (cellCountQ (2 ^ b) c : ℚ)
          let pSmHiN := if 128 ≤ eSm then evalPowSplit7Up128 (if c.1.isSome then ps3Hi else psHi) eSm
                        else powUpN128 (if c.1.isSome then ps3Hi.m0 else psHi.m0) eSm
          let pSmLoN := if 128 ≤ eSm then evalPowSplit7Lo128 (if c.1.isSome then ps3Lo else psLo) eSm
                        else powLoN128 (if c.1.isSome then ps3Lo.m0 else psLo.m0) eSm
          let pHi := cnt * pw4 ^ n4 * pw5 ^ c.2.1 * pw6 ^ c.2.2.1 * pw7 ^ c.2.2.2.1 * pw8 ^ c.2.2.2.2 *
            ((pSmHiN : ℚ) / (S128 : ℚ))
          let pLo := cnt * pwl4 ^ n4 * pwl5 ^ c.2.1 * pwl6 ^ c.2.2.1 * pwl7 ^ c.2.2.2.1 * pwl8 ^ c.2.2.2.2 *
            ((pSmLoN : ℚ) / (S128 : ℚ))
          decide (cellSumQ c ≤ 2 ^ b) &&
          decide (0 ≤ pL) &&
          decide (pL ≤ pLo) &&
          decide (pHi ≤ p) &&
          checkCells cs ps pLs
      | _, _, _ => false
    decide (lam * lam ≤ env.tail * env.tail * delta * delta * ((628 / 100 : ℚ) * (m : ℚ)) * eTailQ ^ 2) &&
    decide (1 ≤ env.pW.getD 0 0 * eExpQ) &&
    ((List.range 44).all fun n =>
      decide (env.pW.getD n 0 * env.mu ≤ ((n + 1 : ℕ) : ℚ) * env.pW.getD (n + 1) 0)) &&
    decide (env.pWLo.getD 0 0 * eUpQ ≤ 1) &&
    ((List.range 9).all fun n =>
      decide (((n + 1 : ℕ) : ℚ) * env.pWLo.getD (n + 1) 0 ≤ env.pWLo.getD n 0 * env.mu)) &&
    decide (((List.range 5).map fun n => env.pW.getD n 0).sum ≤ env.pSmHi) &&
    decide (env.pSmLo ≤ ((List.range 5).map fun n => env.pWLo.getD n 0).sum) &&
    decide (((List.range 4).map fun n => env.pW.getD n 0).sum ≤ env.pSm3Hi) &&
    decide (env.pSm3Lo ≤ ((List.range 4).map fun n => env.pWLo.getD n 0).sum) &&
    checkCellsDisjoint env.cells &&
    decide (env.cellP.length = env.cells.length) &&
    decide (env.cellPLo.length = env.cells.length) &&
    checkCells env.cells env.cellP env.cellPLo &&
    decide (0 ≤ env.restProb) &&
    decide (1 - cellSumP ≤ env.restProb) &&
    decide ((2 ^ b : ℚ) * (sumP + tail44 * (2 : ℚ) ^ (D - H)) ≤ env.meanPTot) &&
    decide ((2 ^ b : ℚ) * (sumC + tail44 * (k : ℚ) * (2 : ℚ) ^ (D - H)) ≤ env.meanCTot) &&
    decide (0 ≤ env.restP) &&
    decide (env.meanPTot - cellsMeanPLo ≤ env.restP) &&
    decide (0 ≤ env.restC) &&
    decide (env.meanCTot - cellsMeanCLo ≤ env.restC)

private theorem sumZipFast_eq_zip_sum {α β : Type} (f : α → β → ℚ) :
    ∀ (as : List α) (bs : List β),
      sumZipFast f as bs = ((as.zip bs).map fun p => f p.1 p.2).sum
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by
      simp only [sumZipFast, List.zip_cons_cons, List.map_cons, List.sum_cons,
        sumZipFast_eq_zip_sum f as bs]

private theorem checkPoisEnvFast_cells_sound {b : ℕ} {env : PoisEnvCert}
    (hpWnn : ∀ n < 45, 0 ≤ env.pW.getD n 0)
    (hpWLonn : ∀ n < 10, 0 ≤ env.pWLo.getD n 0)
    (hpSmHiNN : 0 ≤ env.pSmHi) (hpSm3HiNN : 0 ≤ env.pSm3Hi)
    (hpSmLoNN : 0 ≤ env.pSmLo) (hpSm3LoNN : 0 ≤ env.pSm3Lo) :
    ∀ (cs : List UCell) (ps pLs : List ℚ),
      checkPoisEnvFast.checkCells b
        (mkPowSplit7Up128 (qToN128Up env.pSmHi) ((2 ^ b - 1) / 128))
        (mkPowSplit7Up128 (qToN128Up env.pSm3Hi) ((2 ^ b - 1) / 128))
        (mkPowSplit7Lo128 (qToN128Lo env.pSmLo) ((2 ^ b - 1) / 128))
        (mkPowSplit7Lo128 (qToN128Lo env.pSm3Lo) ((2 ^ b - 1) / 128))
        (env.pW.getD 4 0) (env.pW.getD 5 0) (env.pW.getD 6 0) (env.pW.getD 7 0) (env.pW.getD 8 0)
        (env.pWLo.getD 4 0) (env.pWLo.getD 5 0) (env.pWLo.getD 6 0) (env.pWLo.getD 7 0) (env.pWLo.getD 8 0)
        cs ps pLs = true →
      ((List.range cs.length).all fun i =>
        let c := cs.getD i defUCell
        let n4 := n4OfQ c
        let cnt : ℚ := (cellCountQ (2 ^ b) c : ℚ)
        let pHi := cnt * env.pW.getD 4 0 ^ n4 * env.pW.getD 5 0 ^ c.2.1 * env.pW.getD 6 0 ^ c.2.2.1 *
          env.pW.getD 7 0 ^ c.2.2.2.1 * env.pW.getD 8 0 ^ c.2.2.2.2 *
          powUpQ 128 (envPSmHi env c) (2 ^ b - cellSumQ c)
        let pLo := cnt * env.pWLo.getD 4 0 ^ n4 * env.pWLo.getD 5 0 ^ c.2.1 * env.pWLo.getD 6 0 ^ c.2.2.1 *
          env.pWLo.getD 7 0 ^ c.2.2.2.1 * env.pWLo.getD 8 0 ^ c.2.2.2.2 *
          powLoQ 128 (envPSmLo env c) (2 ^ b - cellSumQ c)
        decide (cellSumQ c ≤ 2 ^ b) &&
        decide (0 ≤ pLs.getD i 0) &&
        decide (pLs.getD i 0 ≤ pLo) &&
        decide (pHi ≤ ps.getD i 0)) = true
  | [], [], [], _ => rfl
  | c :: cs, p :: ps, pL :: pLs, h => by
      simp only [checkPoisEnvFast.checkCells, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨⟨hsum, hpLnn⟩, hpLle⟩, hpHile⟩, hrest⟩
      have ih := checkPoisEnvFast_cells_sound hpWnn hpWLonn hpSmHiNN hpSm3HiNN hpSmLoNN hpSm3LoNN cs ps pLs hrest
      simp only [List.length_cons, List.range_succ_eq_map, List.all_cons, List.all_map,
        List.getD_cons_zero, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨⟨⟨hsum, hpLnn⟩, ?_⟩, ?_⟩, by simpa [Function.comp_def] using ih⟩
      · have hfacNN : 0 ≤ (cellCountQ (2 ^ b) c : ℚ) * env.pWLo.getD 4 0 ^ n4OfQ c *
            env.pWLo.getD 5 0 ^ c.2.1 * env.pWLo.getD 6 0 ^ c.2.2.1 *
            env.pWLo.getD 7 0 ^ c.2.2.2.1 * env.pWLo.getD 8 0 ^ c.2.2.2.2 := by
          have h4 := hpWLonn 4 (by omega); have h5 := hpWLonn 5 (by omega)
          have h6 := hpWLonn 6 (by omega); have h7 := hpWLonn 7 (by omega); have h8 := hpWLonn 8 (by omega)
          positivity
        have hpow : ((if 128 ≤ 2 ^ b - cellSumQ c then
              evalPowSplit7Lo128 (if c.1.isSome = true then mkPowSplit7Lo128 (qToN128Lo env.pSm3Lo) ((2 ^ b - 1) / 128)
                else mkPowSplit7Lo128 (qToN128Lo env.pSmLo) ((2 ^ b - 1) / 128)) (2 ^ b - cellSumQ c)
            else powLoN128 (if c.1.isSome = true then (mkPowSplit7Lo128 (qToN128Lo env.pSm3Lo) ((2 ^ b - 1) / 128)).m0
              else (mkPowSplit7Lo128 (qToN128Lo env.pSmLo) ((2 ^ b - 1) / 128)).m0) (2 ^ b - cellSumQ c) : ℕ) : ℚ) / (S128 : ℚ) ≤
            powLoQ 128 (envPSmLo env c) (2 ^ b - cellSumQ c) := by
          unfold envPSmLo
          cases c.1.isSome <;> simp only [↓reduceIte, Bool.false_eq_true]
          · split_ifs with h128
            · rw [evalPowSplit7Lo128_eq _ _ _ h128]; exact powLoN128_le_powLoQ _ hpSmLoNN (qToN128Lo_le hpSmLoNN)
            · exact powLoN128_le_powLoQ _ hpSmLoNN (qToN128Lo_le hpSmLoNN)
          · split_ifs with h128
            · rw [evalPowSplit7Lo128_eq _ _ _ h128]; exact powLoN128_le_powLoQ _ hpSm3LoNN (qToN128Lo_le hpSm3LoNN)
            · exact powLoN128_le_powLoQ _ hpSm3LoNN (qToN128Lo_le hpSm3LoNN)
        exact le_trans hpLle (mul_le_mul_of_nonneg_left hpow hfacNN)
      · have hfacNN : 0 ≤ (cellCountQ (2 ^ b) c : ℚ) * env.pW.getD 4 0 ^ n4OfQ c *
            env.pW.getD 5 0 ^ c.2.1 * env.pW.getD 6 0 ^ c.2.2.1 *
            env.pW.getD 7 0 ^ c.2.2.2.1 * env.pW.getD 8 0 ^ c.2.2.2.2 := by
          have h4 := hpWnn 4 (by omega); have h5 := hpWnn 5 (by omega)
          have h6 := hpWnn 6 (by omega); have h7 := hpWnn 7 (by omega); have h8 := hpWnn 8 (by omega)
          positivity
        have hpow : powUpQ 128 (envPSmHi env c) (2 ^ b - cellSumQ c) ≤
            ((if 128 ≤ 2 ^ b - cellSumQ c then
              evalPowSplit7Up128 (if c.1.isSome = true then mkPowSplit7Up128 (qToN128Up env.pSm3Hi) ((2 ^ b - 1) / 128)
                else mkPowSplit7Up128 (qToN128Up env.pSmHi) ((2 ^ b - 1) / 128)) (2 ^ b - cellSumQ c)
            else powUpN128 (if c.1.isSome = true then (mkPowSplit7Up128 (qToN128Up env.pSm3Hi) ((2 ^ b - 1) / 128)).m0
              else (mkPowSplit7Up128 (qToN128Up env.pSmHi) ((2 ^ b - 1) / 128)).m0) (2 ^ b - cellSumQ c) : ℕ) : ℚ) / (S128 : ℚ) := by
          unfold envPSmHi
          cases c.1.isSome <;> simp only [↓reduceIte, Bool.false_eq_true]
          · split_ifs with h128
            · rw [evalPowSplit7Up128_eq _ _ _ h128]; exact powUpQ_le_powUpN128 _ hpSmHiNN (le_qToN128Up hpSmHiNN)
            · exact powUpQ_le_powUpN128 _ hpSmHiNN (le_qToN128Up hpSmHiNN)
          · split_ifs with h128
            · rw [evalPowSplit7Up128_eq _ _ _ h128]; exact powUpQ_le_powUpN128 _ hpSm3HiNN (le_qToN128Up hpSm3HiNN)
            · exact powUpQ_le_powUpN128 _ hpSm3HiNN (le_qToN128Up hpSm3HiNN)
        exact le_trans (mul_le_mul_of_nonneg_left hpow hfacNN) hpHile
  | [], _ :: _, _, h => by simp [checkPoisEnvFast.checkCells] at h
  | [], [], _ :: _, h => by simp [checkPoisEnvFast.checkCells] at h
  | _ :: _, [], _, h => by simp [checkPoisEnvFast.checkCells] at h
  | _ :: _, _ :: _, [], h => by simp [checkPoisEnvFast.checkCells] at h

theorem checkPoisEnv_of_fast {D H b k a N : ℕ} {p0 : Precomp0} {env : PoisEnvCert}
    (hp0 : p0 = mkPrecomp0 D H k a)
    (hok : checkPoisEnvFast D H b k a N p0 env = true) :
    checkPoisEnv D H b k a N env = true := by
  subst hp0
  unfold checkPoisEnvFast at hok
  dsimp only at hok
  split_ifs at hok with hhdr
  rw [Bool.not_eq_true'] at hhdr
  replace hhdr := Bool.eq_true_of_not_eq_false hhdr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hhdr
  rcases hhdr with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hmuPos, hmu45⟩, hmuExp⟩, hb32⟩, hS2⟩, hdelPos⟩, heLoNN⟩, htailPos⟩, htailLt1⟩, hpWlen⟩, hpWall⟩, hpWLolen⟩, hpWLoall⟩, hpSmLoPos⟩, hpSmHiLe1⟩, hpSm3LoPos⟩, hpSm3HiLe1⟩, hpSmHiNN⟩, hpSm3HiNN⟩
  have hpWnn : ∀ n < 45, 0 ≤ env.pW.getD n 0 := by
    intro n hn
    rw [List.all_eq_true] at hpWall
    have hmem : env.pW.getD n 0 ∈ env.pW := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : n < env.pW.length), Option.getD_some]
      exact List.getElem_mem _
    exact decide_eq_true_eq.mp (hpWall _ hmem)
  have hpWLonn : ∀ n < 10, 0 ≤ env.pWLo.getD n 0 := by
    intro n hn
    rw [List.all_eq_true] at hpWLoall
    have hmem : env.pWLo.getD n 0 ∈ env.pWLo := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : n < env.pWLo.length), Option.getD_some]
      exact List.getElem_mem _
    exact decide_eq_true_eq.mp (hpWLoall _ hmem)
  -- Unpack body of checkPoisEnvFast
  simp only [Bool.and_eq_true] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hStirling, hpW0⟩, hpWrec⟩, hpWLo0⟩, hpWLorec⟩, hpSmHi⟩, hpSmLo⟩, hpSm3Hi⟩, hpSm3Lo⟩, hDisj⟩, hLenP⟩, hLenPLo⟩, hCells⟩, hRestProbNN⟩, hRestProbLe⟩, hMeanP⟩, hMeanC⟩, hRestPNN⟩, hRestPLe⟩, hRestCNN⟩, hRestCLe⟩
  -- Equivalence of expLow / expUp
  set eLo := ((2 ^ b : ℚ) * env.mu - ((N + env.kMax - 1 : ℕ) : ℚ)) * ((2 ^ b : ℚ) * env.mu - ((N + env.kMax - 1 : ℕ) : ℚ)) /
      (2 * ((N + env.kMax - 1 : ℕ) : ℚ)) -
    ((2 ^ b : ℚ) * env.mu - ((N + env.kMax - 1 : ℕ) : ℚ)) * ((2 ^ b : ℚ) * env.mu - ((N + env.kMax - 1 : ℕ) : ℚ)) *
      ((2 ^ b : ℚ) * env.mu - ((N + env.kMax - 1 : ℕ) : ℚ)) /
      (3 * ((N + env.kMax - 1 : ℕ) : ℚ) * ((N + env.kMax - 1 : ℕ) : ℚ))
  have heTailEq : (expLowNat S64 eLo.num.toNat eLo.den env.jTail : ℚ) / (S64 : ℚ) = expLow eLo env.jTail 64 := by
    have h := expLow_eq_expLowNat 64 heLoNN env.jTail
    rw [← S64_eq, ← S64_cast] at h; exact h.symm
  have heExpEq : (expLowNat S64 env.mu.num.toNat env.mu.den env.jExp : ℚ) / (S64 : ℚ) = expLow env.mu env.jExp 64 := by
    have h := expLow_eq_expLowNat 64 (le_of_lt hmuPos) env.jExp
    rw [← S64_eq, ← S64_cast] at h; exact h.symm
  have heUpLe : expUp env.mu env.sExp 128 ≤ (expUpN S128 S128m1 env.mu.num.toNat env.mu.den env.sExp : ℚ) / (S128 : ℚ) := by
    have hlt : env.mu.num.toNat < env.mu.den * 2 ^ env.sExp := by
      have hd : (0 : ℚ) < (env.mu.den : ℚ) := by exact_mod_cast env.mu.den_pos
      have h1 : (env.mu.num.toNat : ℚ) / (env.mu.den : ℚ) < (2 : ℚ) ^ env.sExp := by
        rwa [rat_nonneg_eq_div (le_of_lt hmuPos)]
      rw [div_lt_iff₀ hd, mul_comm] at h1
      exact_mod_cast h1
    have h := expUp_le_expUpN 128 env.mu.den_pos (le_of_eq (rat_nonneg_eq_div (le_of_lt hmuPos)).symm) hlt
    rwa [← S128m1_eq, ← S128_eq, ← S128_cast] at h
  have hpWLo0' : env.pWLo.getD 0 0 * expUp env.mu env.sExp 128 ≤ 1 := by
    rw [decide_eq_true_eq] at hpWLo0
    exact le_trans (mul_le_mul_of_nonneg_left heUpLe (hpWLonn 0 (by omega))) hpWLo0
  -- Equivalence of cellsMeanPLo and cellsMeanCLo
  have hcm0 : ∀ c : UCell,
      ((n4OfQ c : ℚ) * (((mkPrecomp0 D H k a).m1Lo.getD 4 0 : ℚ) / (S64 : ℚ)) +
       (c.2.1 : ℚ) * (((mkPrecomp0 D H k a).m1Lo.getD 5 0 : ℚ) / (S64 : ℚ)) +
       (c.2.2.1 : ℚ) * (((mkPrecomp0 D H k a).m1Lo.getD 6 0 : ℚ) / (S64 : ℚ)) +
       (c.2.2.2.1 : ℚ) * (((mkPrecomp0 D H k a).m1Lo.getD 7 0 : ℚ) / (S64 : ℚ)) +
       (c.2.2.2.2 : ℚ) * (((mkPrecomp0 D H k a).m1Lo.getD 8 0 : ℚ) / (S64 : ℚ)) +
       ((2 ^ b - cellSumQ c : ℕ) : ℚ) *
         (if c.1.isSome = true then
            ((List.range 4).map fun n => (env.pWLo.getD n 0 / env.pSm3Hi) * (((mkPrecomp0 D H k a).m1Lo.getD n 0 : ℚ) / (S64 : ℚ))).sum
          else
            ((List.range 5).map fun n => (env.pWLo.getD n 0 / env.pSmHi) * (((mkPrecomp0 D H k a).m1Lo.getD n 0 : ℚ) / (S64 : ℚ))).sum)) =
      cellMeanLo D H b k a 0 env c := by
    intro c
    unfold cellMeanLo varM1Lo smCutQ envPSmHi
    dsimp only [↓reduceIte]
    rw [yM1Lo_eq_p0 D H k a 4 (by omega), yM1Lo_eq_p0 D H k a 5 (by omega),
        yM1Lo_eq_p0 D H k a 6 (by omega), yM1Lo_eq_p0 D H k a 7 (by omega),
        yM1Lo_eq_p0 D H k a 8 (by omega)]
    cases c.1.isSome <;> simp only [↓reduceIte, Bool.false_eq_true]
    · congr 3; apply List.map_congr_left; intro n hn; rw [List.mem_range] at hn; rw [yM1Lo_eq_p0 D H k a n (by omega)]
    · congr 3; apply List.map_congr_left; intro n hn; rw [List.mem_range] at hn; rw [yM1Lo_eq_p0 D H k a n (by omega)]
  have hm1get : ∀ n < 9, ((List.range 9).map (yN1Lo D H k a)).getD n 0 = yN1Lo D H k a n := by
    intro n hn
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hn, Option.map_some, Option.getD_some]
  have hcm1 : ∀ c : UCell,
      ((n4OfQ c : ℚ) * ((List.range 9).map (yN1Lo D H k a)).getD 4 0 +
       (c.2.1 : ℚ) * ((List.range 9).map (yN1Lo D H k a)).getD 5 0 +
       (c.2.2.1 : ℚ) * ((List.range 9).map (yN1Lo D H k a)).getD 6 0 +
       (c.2.2.2.1 : ℚ) * ((List.range 9).map (yN1Lo D H k a)).getD 7 0 +
       (c.2.2.2.2 : ℚ) * ((List.range 9).map (yN1Lo D H k a)).getD 8 0 +
       ((2 ^ b - cellSumQ c : ℕ) : ℚ) *
         (if c.1.isSome = true then
            ((List.range 4).map fun n => (env.pWLo.getD n 0 / env.pSm3Hi) * ((List.range 9).map (yN1Lo D H k a)).getD n 0).sum
          else
            ((List.range 5).map fun n => (env.pWLo.getD n 0 / env.pSmHi) * ((List.range 9).map (yN1Lo D H k a)).getD n 0).sum)) =
      cellMeanLo D H b k a 1 env c := by
    intro c
    unfold cellMeanLo varM1Lo smCutQ envPSmHi
    dsimp only [one_ne_zero, ↓reduceIte]
    rw [hm1get 4 (by omega), hm1get 5 (by omega), hm1get 6 (by omega), hm1get 7 (by omega), hm1get 8 (by omega)]
    cases c.1.isSome <;> simp only [↓reduceIte, Bool.false_eq_true]
    · congr 2
    · congr 2
  rw [sumZipFast_eq_zip_sum] at hRestPLe hRestCLe
  have hPeq : ((env.cells.zip env.cellPLo).map fun p => p.2 *
      ((n4OfQ p.1 : ℚ) * (((mkPrecomp0 D H k a).m1Lo.getD 4 0 : ℚ) / (S64 : ℚ)) +
       (p.1.2.1 : ℚ) * (((mkPrecomp0 D H k a).m1Lo.getD 5 0 : ℚ) / (S64 : ℚ)) +
       (p.1.2.2.1 : ℚ) * (((mkPrecomp0 D H k a).m1Lo.getD 6 0 : ℚ) / (S64 : ℚ)) +
       (p.1.2.2.2.1 : ℚ) * (((mkPrecomp0 D H k a).m1Lo.getD 7 0 : ℚ) / (S64 : ℚ)) +
       (p.1.2.2.2.2 : ℚ) * (((mkPrecomp0 D H k a).m1Lo.getD 8 0 : ℚ) / (S64 : ℚ)) +
       ((2 ^ b - cellSumQ p.1 : ℕ) : ℚ) *
         (if p.1.1.isSome = true then
            ((List.range 4).map fun n => (env.pWLo.getD n 0 / env.pSm3Hi) * (((mkPrecomp0 D H k a).m1Lo.getD n 0 : ℚ) / (S64 : ℚ))).sum
          else
            ((List.range 5).map fun n => (env.pWLo.getD n 0 / env.pSmHi) * (((mkPrecomp0 D H k a).m1Lo.getD n 0 : ℚ) / (S64 : ℚ))).sum))).sum =
      ((env.cells.zip env.cellPLo).map fun p => p.2 * cellMeanLo D H b k a 0 env p.1).sum := by
    congr 1; apply List.map_congr_left; intro p _; rw [hcm0 p.1]
  have hCeq : ((env.cells.zip env.cellPLo).map fun p => p.2 *
      ((n4OfQ p.1 : ℚ) * ((List.range 9).map (yN1Lo D H k a)).getD 4 0 +
       (p.1.2.1 : ℚ) * ((List.range 9).map (yN1Lo D H k a)).getD 5 0 +
       (p.1.2.2.1 : ℚ) * ((List.range 9).map (yN1Lo D H k a)).getD 6 0 +
       (p.1.2.2.2.1 : ℚ) * ((List.range 9).map (yN1Lo D H k a)).getD 7 0 +
       (p.1.2.2.2.2 : ℚ) * ((List.range 9).map (yN1Lo D H k a)).getD 8 0 +
       ((2 ^ b - cellSumQ p.1 : ℕ) : ℚ) *
         (if p.1.1.isSome = true then
            ((List.range 4).map fun n => (env.pWLo.getD n 0 / env.pSm3Hi) * ((List.range 9).map (yN1Lo D H k a)).getD n 0).sum
          else
            ((List.range 5).map fun n => (env.pWLo.getD n 0 / env.pSmHi) * ((List.range 9).map (yN1Lo D H k a)).getD n 0).sum))).sum =
      ((env.cells.zip env.cellPLo).map fun p => p.2 * cellMeanLo D H b k a 1 env p.1).sum := by
    congr 1; apply List.map_congr_left; intro p _; rw [hcm1 p.1]
  rw [hPeq] at hRestPLe
  rw [hCeq] at hRestCLe
  rw [heTailEq] at hStirling
  rw [heExpEq] at hpW0
  have hCellsOrig := checkPoisEnvFast_cells_sound hpWnn hpWLonn hpSmHiNN hpSm3HiNN
    (le_of_lt hpSmLoPos) (le_of_lt hpSm3LoPos) env.cells env.cellP env.cellPLo hCells
  unfold checkPoisEnv
  dsimp only
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hmuPos, hmu45⟩, hmuExp⟩, hb32⟩, hS2⟩, hdelPos⟩, heLoNN⟩,
    htailPos⟩, htailLt1⟩, decide_eq_true_eq.mp hStirling⟩, hpWlen⟩, hpWall⟩,
    decide_eq_true_eq.mp hpW0⟩, hpWrec⟩, hpWLolen⟩, hpWLoall⟩, hpWLo0'⟩, hpWLorec⟩,
    decide_eq_true_eq.mp hpSmHi⟩, decide_eq_true_eq.mp hpSmLo⟩, hpSmLoPos⟩, hpSmHiLe1⟩,
    decide_eq_true_eq.mp hpSm3Hi⟩, decide_eq_true_eq.mp hpSm3Lo⟩, hpSm3LoPos⟩, hpSm3HiLe1⟩,
    hDisj⟩, decide_eq_true_eq.mp hLenP⟩, decide_eq_true_eq.mp hLenPLo⟩, hCellsOrig⟩,
    decide_eq_true_eq.mp hRestProbNN⟩, decide_eq_true_eq.mp hRestProbLe⟩,
    decide_eq_true_eq.mp hMeanP⟩, decide_eq_true_eq.mp hMeanC⟩,
    decide_eq_true_eq.mp hRestPNN⟩, decide_eq_true_eq.mp hRestPLe⟩,
    decide_eq_true_eq.mp hRestCNN⟩, decide_eq_true_eq.mp hRestCLe⟩

/-! ### Section 2: `IvPrecomp` (checked once in `UEnv`) and depth-2 `W30` Abel accumulator -/

/-- Precomputed interval data verified once in `UEnv`, shared across all `UIvs*` files. -/
structure IvPrecomp where
  dcTreeN : BinTree (ℕ × ℕ × ℕ)
  covSumPMN : ℕ
  covSumPM2VN : ℕ
  covTriples : List (ℕ × ℕ × ℕ)
  cellPEN64 : List ℕ
  cellPLoN64 : List ℕ
  rGridPairs : List (ℕ × ℕ)

def checkDcTreeN : BinTree (ℕ × ℕ × ℚ) → BinTree (ℕ × ℕ × ℕ) → Bool
  | .empty, .empty => true
  | .leaf (c, r, k), .leaf (c', r', kN) =>
      decide (c' = c) && decide (r' = r) && decide (0 ≤ k) && decide (kN * k.den ≤ k.num.toNat * S64)
  | .node sz l1 r1, .node sz' l2 r2 =>
      decide (sz' = sz) && checkDcTreeN l1 l2 && checkDcTreeN r1 r2
  | _, _ => false

theorem checkDcTreeN_getD :
    ∀ {t1 : BinTree (ℕ × ℕ × ℚ)} {t2 : BinTree (ℕ × ℕ × ℕ)},
      checkDcTreeN t1 t2 = true →
      ∀ j,
        let a := t1.getD j (0, 0, 0)
        let b := t2.getD j (0, 0, 0)
        b.1 = a.1 ∧ b.2.1 = a.2.1 ∧ 0 ≤ a.2.2 ∧ (b.2.2 : ℚ) / (S64 : ℚ) ≤ a.2.2
  | .empty, .empty, _, _ => by simp [BinTree.getD]
  | .leaf (c, r, k), .leaf (c', r', kN), h, 0 => by
      simp only [checkDcTreeN, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨rfl, rfl⟩, hk⟩, hle⟩
      dsimp only [BinTree.getD]
      refine ⟨rfl, rfl, hk, ?_⟩
      have hS64 : (0 : ℚ) < (S64 : ℚ) := by rw [S64_cast]; positivity
      have hd : (0 : ℚ) < (k.den : ℚ) := by exact_mod_cast k.den_pos
      rw [← rat_nonneg_eq_div hk, div_le_div_iff₀ hS64 hd]
      exact_mod_cast hle
  | .leaf _, .leaf _, _, _ + 1 => by simp [BinTree.getD]
  | .node sz l1 r1, .node sz' l2 r2, h, j => by
      simp only [checkDcTreeN, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨rfl, hl⟩, hr⟩
      simp only [BinTree.getD]
      split_ifs
      · exact checkDcTreeN_getD hl j
      · exact checkDcTreeN_getD hr (j - sz')
  | .empty, .leaf _, h, _ => by simp [checkDcTreeN] at h
  | .empty, .node _ _ _, h, _ => by simp [checkDcTreeN] at h
  | .leaf _, .empty, h, _ => by simp [checkDcTreeN] at h
  | .leaf _, .node _ _ _, h, _ => by simp [checkDcTreeN] at h
  | .node _ _ _, .empty, h, _ => by simp [checkDcTreeN] at h
  | .node _ _ _, .leaf _, h, _ => by simp [checkDcTreeN] at h

@[inline] def rUp64 (q : ℚ) : ℕ :=
  if q.num ≤ 0 then 0 else (q.num.toNat * S64 + q.den - 1) / q.den

@[inline] def rLo64 (q : ℚ) : ℕ :=
  if q.num ≤ 0 then 0 else (q.num.toNat * S64) / q.den

@[inline] def mulUp64 (a b : ℕ) : ℕ := (a * b + S64m1) / S64
@[inline] def divUp64 (a b : ℕ) : ℕ := (a * S64 + b - 1) / b
@[inline] def divLo64 (a b : ℕ) : ℕ := (a * S64) / b

def checkIvPrecomp (envE envD : PoisEnvCert) (exactN6 : Option ExactN6Cert)
    (aux : UnifiedFastAux) (pre : IvPrecomp) : Bool :=
  rGridSorted aux.rGrid &&
  envD.cellPLo.all (fun p => decide (0 ≤ p)) &&
  aux.covInfo.all (fun (p, m, v) => decide (0 ≤ p) && decide (0 ≤ m) && decide (0 ≤ m * m + v)) &&
  decide (0 < 1 - envE.tail) && decide (0 < 1 - envD.tail) &&
  decide (0 < rLo64 (1 - envE.tail)) && decide (0 < rLo64 (1 - envD.tail)) &&
  decide (0 ≤ envE.restProb) && decide (0 ≤ envE.restP) && decide (0 ≤ envE.meanPTot) &&
  decide (0 ≤ envD.tail) &&
  aux.nearSums.all (fun (_, s) => decide (0 ≤ s)) &&
  aux.p1Sums.all (fun (_, s) => decide (0 ≤ s)) &&
  (match exactN6 with
   | none => true
   | some n6 =>
       decide (0 ≤ n6.meanRest) && decide (0 ≤ n6.pBin6) && decide (0 ≤ n6.pBin7) &&
       decide (0 ≤ n6.pBin8Ge) && decide (0 ≤ n6.price8Ge)) &&
  decide (aux.rGrid.length ≤ 30) &&
  checkDcTreeN aux.dcTree pre.dcTreeN &&
  decide (sumCovTriples (mkCovTriples aux.covInfo) = (pre.covSumPMN, pre.covSumPM2VN)) &&
  decide (mkCovTriples aux.covInfo = pre.covTriples) &&
  decide ((envE.cellP.map fun p => (p.num.toNat * S64 + p.den - 1) / p.den) = pre.cellPEN64) &&
  decide ((envD.cellPLo.map fun p => (p.num.toNat * S64) / p.den) = pre.cellPLoN64) &&
  decide ((aux.rGrid.map fun r => (r.num.toNat, r.den)) = pre.rGridPairs)

/-- Flat 6-lane accumulator for depth-2 `W30` (`5 × 6 = 30` slots, covering `nR ≤ 30`). -/
structure V6 where
  a0 : ℕ
  a1 : ℕ
  a2 : ℕ
  a3 : ℕ
  a4 : ℕ
  a5 : ℕ

structure W30 where
  g0 : V6
  g1 : V6
  g2 : V6
  g3 : V6
  g4 : V6

def zV6 : V6 := ⟨0, 0, 0, 0, 0, 0⟩
def zW30 : W30 := ⟨zV6, zV6, zV6, zV6, zV6⟩

@[inline] def addV6 (g : V6) (i v : ℕ) : V6 :=
  match i with
  | 0 => { g with a0 := g.a0 + v }
  | 1 => { g with a1 := g.a1 + v }
  | 2 => { g with a2 := g.a2 + v }
  | 3 => { g with a3 := g.a3 + v }
  | 4 => { g with a4 := g.a4 + v }
  | _ => { g with a5 := g.a5 + v }

@[inline] def addW30 (w : W30) (r v : ℕ) : W30 :=
  match r / 6 with
  | 0 => { w with g0 := addV6 w.g0 (r % 6) v }
  | 1 => { w with g1 := addV6 w.g1 (r % 6) v }
  | 2 => { w with g2 := addV6 w.g2 (r % 6) v }
  | 3 => { w with g3 := addV6 w.g3 (r % 6) v }
  | _ => { w with g4 := addV6 w.g4 (r % 6) v }

def w30ToList (w : W30) : List ℕ :=
  [w.g0.a0, w.g0.a1, w.g0.a2, w.g0.a3, w.g0.a4, w.g0.a5,
   w.g1.a0, w.g1.a1, w.g1.a2, w.g1.a3, w.g1.a4, w.g1.a5,
   w.g2.a0, w.g2.a1, w.g2.a2, w.g2.a3, w.g2.a4, w.g2.a5,
   w.g3.a0, w.g3.a1, w.g3.a2, w.g3.a3, w.g3.a4, w.g3.a5,
   w.g4.a0, w.g4.a1, w.g4.a2, w.g4.a3, w.g4.a4, w.g4.a5]

theorem w30ToList_length (w : W30) : (w30ToList w).length = 30 := rfl

theorem w30ToList_zW30 : w30ToList zW30 = List.replicate 30 0 := rfl

theorem w30ToList_addW30 (w : W30) (r v : ℕ) (hr : r < 30) :
    w30ToList (addW30 w r v) = addAtNat (w30ToList w) r v := by
  rcases w with ⟨⟨_, _, _, _, _, _⟩, ⟨_, _, _, _, _, _⟩, ⟨_, _, _, _, _, _⟩, ⟨_, _, _, _, _, _⟩, ⟨_, _, _, _, _, _⟩⟩
  match r, hr with
  | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl
  | 6, _ => rfl | 7, _ => rfl | 8, _ => rfl | 9, _ => rfl | 10, _ => rfl | 11, _ => rfl
  | 12, _ => rfl | 13, _ => rfl | 14, _ => rfl | 15, _ => rfl | 16, _ => rfl | 17, _ => rfl
  | 18, _ => rfl | 19, _ => rfl | 20, _ => rfl | 21, _ => rfl | 22, _ => rfl | 23, _ => rfl
  | 24, _ => rfl | 25, _ => rfl | 26, _ => rfl | 27, _ => rfl | 28, _ => rfl | 29, _ => rfl
  | _ + 30, hr => omega

/-! ### Section 3: Pure-`ℕ` S64 interval checker `checkIntervalsFast3` -/

private theorem rUp64_ge {q : ℚ} (hq : 0 ≤ q) : q ≤ (rUp64 q : ℚ) / (S64 : ℚ) := by
  unfold rUp64
  split_ifs with h0
  · have hnum : q.num = 0 := le_antisymm h0 (Rat.num_nonneg.mpr hq)
    have hq0 : q = 0 := by rw [← Rat.num_div_den q, hnum]; simp
    rw [hq0]; simp
  · exact qToN64Up_ge_self hq

private theorem rLo64_le {q : ℚ} (hq : 0 ≤ q) : (rLo64 q : ℚ) / (S64 : ℚ) ≤ q := by
  unfold rLo64
  split_ifs with h0
  · simp [hq]
  · exact qToN64Lo_le_self hq

private theorem mulUp64_ge (a b : ℕ) :
    ((a : ℚ) / (S64 : ℚ)) * ((b : ℚ) / (S64 : ℚ)) ≤ (mulUp64 a b : ℚ) / (S64 : ℚ) := by
  have hS64 : (0 : ℚ) < (S64 : ℚ) := by rw [S64_cast]; positivity
  have hS64pos : 0 < S64 := by rw [S64_eq]; positivity
  have h1 := div_le_div_of_nonneg_right (div_le_cdiv_nat (a * b) S64 hS64pos) (le_of_lt hS64)
  unfold mulUp64; rw [S64m1_eq, ← S64_eq]
  have hsub : a * b + (S64 - 1) = a * b + S64 - 1 := by omega
  rw [hsub]
  have heq : ((a * b : ℕ) : ℚ) / (S64 : ℚ) / (S64 : ℚ) = ((a : ℚ) / (S64 : ℚ)) * ((b : ℚ) / (S64 : ℚ)) := by
    push_cast; ring
  rwa [heq] at h1

private theorem divUp64_ge (a : ℕ) {b : ℕ} (hb : 0 < b) :
    ((a : ℚ) / (S64 : ℚ)) / ((b : ℚ) / (S64 : ℚ)) ≤ (divUp64 a b : ℚ) / (S64 : ℚ) := by
  have hS64 : (0 : ℚ) < (S64 : ℚ) := by rw [S64_cast]; positivity
  have hbQ : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
  have h1 := div_le_div_of_nonneg_right (div_le_cdiv_nat (a * S64) b hb) (le_of_lt hS64)
  unfold divUp64
  have heq : ((a * S64 : ℕ) : ℚ) / (b : ℚ) / (S64 : ℚ) = ((a : ℚ) / (S64 : ℚ)) / ((b : ℚ) / (S64 : ℚ)) := by
    push_cast; field_simp
  rwa [heq] at h1

private theorem divLo64_le (a : ℕ) {b : ℕ} (hb : 0 < b) :
    (divLo64 a b : ℚ) / (S64 : ℚ) ≤ ((a : ℚ) / (S64 : ℚ)) / ((b : ℚ) / (S64 : ℚ)) := by
  have hS64 : (0 : ℚ) < (S64 : ℚ) := by rw [S64_cast]; positivity
  have hbQ : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
  have h1 := div_le_div_of_nonneg_right (nat_div_le_div (a * S64) b hb) (le_of_lt hS64)
  unfold divLo64
  have heq : ((a * S64 : ℕ) : ℚ) / (b : ℚ) / (S64 : ℚ) = ((a : ℚ) / (S64 : ℚ)) / ((b : ℚ) / (S64 : ℚ)) := by
    push_cast; field_simp
  rwa [heq] at h1

private theorem nat_div_le_div_of_cross {a b c d : ℕ} (hb : 0 < b) (hd : 0 < d) (h : a * d ≤ c * b) :
    a / b ≤ c / d := by
  rw [Nat.le_div_iff_mul_le hd]
  have h1 : (a / b) * b ≤ a := Nat.div_mul_le_self a b
  have h2 : (a / b) * d * b ≤ c * b := by
    calc (a / b) * d * b = (a / b) * b * d := by ring
      _ ≤ a * d := Nat.mul_le_mul_right d h1
      _ ≤ c * b := h
  exact Nat.le_of_mul_le_mul_right h2 hb

private theorem expLowGoN_mono {p₁ q₁ p₂ q₂ : ℕ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hle : p₁ * q₂ ≤ p₂ * q₁) :
    ∀ r j t₁ t₂ acc₁ acc₂, t₁ ≤ t₂ → acc₁ ≤ acc₂ →
      expLowGoN p₁ q₁ r j t₁ acc₁ ≤ expLowGoN p₂ q₂ r j t₂ acc₂
  | 0, _, _, _, _, _, ht, ha => Nat.add_le_add ha ht
  | r + 1, j, t₁, t₂, acc₁, acc₂, ht, ha => by
      simp only [expLowGoN]
      apply expLowGoN_mono hq₁ hq₂ hle r (j + 1) _ _ _ _ _ (Nat.add_le_add ha ht)
      apply nat_div_le_div_of_cross (Nat.mul_pos hq₁ (Nat.succ_pos j)) (Nat.mul_pos hq₂ (Nat.succ_pos j))
      calc t₁ * p₁ * (q₂ * (j + 1)) = t₁ * (p₁ * q₂) * (j + 1) := by ring
        _ ≤ t₂ * (p₂ * q₁) * (j + 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul ht hle)
        _ = t₂ * p₂ * (q₁ * (j + 1)) := by ring

private theorem expLowGoN_zero_term (p q : ℕ) :
    ∀ r j acc, expLowGoN p q r j 0 acc = acc
  | 0, _, acc => by simp [expLowGoN]
  | r + 1, j, acc => by simp [expLowGoN, expLowGoN_zero_term p q r (j + 1) acc]

private theorem expLowGoN4_eq' (p q : ℕ) :
    ∀ r j t acc, expLowGoN4 p q r j t acc = expLowGoN p q r j t acc
  | 0, _, _, _ => rfl
  | 1, j, t, acc => by
      simp only [expLowGoN4, expLowGoN]
      by_cases ht : t = 0
      · subst ht; simp
      · simp [ht]
  | 2, j, t, acc => by
      simp only [expLowGoN4, expLowGoN]
      by_cases ht : t = 0
      · subst ht; simp
      · simp [ht, Nat.add_assoc]
  | 3, j, t, acc => by
      simp only [expLowGoN4, expLowGoN]
      by_cases ht : t = 0
      · subst ht; simp
      · simp [ht, Nat.add_assoc]
  | r + 4, j, t, acc => by
      simp only [expLowGoN4]
      by_cases ht : t = 0
      · subst ht; simp [expLowGoN_zero_term]
      · simp only [beq_iff_eq, ht, ↓reduceIte]
        rw [expLowGoN4_eq' p q r (j + 4)]
        simp only [expLowGoN, Nat.add_assoc]

private theorem expLowNat_mono {scale p₁ q₁ p₂ q₂ J : ℕ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hle : p₁ * q₂ ≤ p₂ * q₁) :
    expLowNat scale p₁ q₁ J ≤ expLowNat scale p₂ q₂ J := by
  unfold expLowNat
  rw [expLowGoN4_eq', expLowGoN4_eq']
  exact expLowGoN_mono hq₁ hq₂ hle J 0 scale scale 0 0 le_rfl le_rfl

/-- 4-step unrolled squaring parameterized by `scale` and `sm1` (so `rfl` never unfolds `S64`). -/
@[inline] def sqUp4 (scale sm1 b : ℕ) : ℕ :=
  let b1 := (b * b + sm1) / scale
  let b2 := (b1 * b1 + sm1) / scale
  let b3 := (b2 * b2 + sm1) / scale
  (b3 * b3 + sm1) / scale

/-- Non-recursive 12-squaring `expUpN` (`s = 12`, `P = 64`), identical to `expUpN S64 S64m1 num den 12`. -/
@[inline] def expUpN12 (num den : ℕ) : ℕ :=
  let d := 4096 * den - num
  let b := (4096 * den * S64 + d - 1) / d
  sqUp4 S64 S64m1 (sqUp4 S64 S64m1 (sqUp4 S64 S64m1 b))

private theorem sqUpN4_step4 (scale sm1 s b : ℕ) :
    sqUpN4 scale sm1 (s + 4) b = sqUpN4 scale sm1 s (sqUp4 scale sm1 b) := rfl

private theorem sqUpN4_zero (scale sm1 b : ℕ) : sqUpN4 scale sm1 0 b = b := rfl

private theorem expUpN12_eq (num den : ℕ) : expUpN12 num den = expUpN S64 S64m1 num den 12 := by
  unfold expUpN12 expUpN
  have h12 : (2 : ℕ) ^ 12 = 4096 := by decide
  rw [h12]
  dsimp only
  rw [Nat.mul_comm den 4096, sqUpN4_step4 S64 S64m1 8, sqUpN4_step4 S64 S64m1 4, sqUpN4_step4 S64 S64m1 0, sqUpN4_zero]

/-- Pure-`ℕ` tight upper bound on `excCells` using `expUpN12` (skips `linN` when `numA ≥ 16 * denArg`). -/
def excCellsPureNat12 (xLo sbN sbD : ℕ) : List ℕ → List (ℕ × ℕ) → ℕ
  | [], _ => 0
  | _, [] => 0
  | pN64 :: ps, (hN, hD) :: hs =>
      let numA := xLo * hN * sbD
      let denA := hD * sbN
      let termN :=
        if numA * 4294967296 ≤ denA then (numA * S96 + denA - 1) / denA
        else
          let denArg := denA - hN * sbD
          if numA < 16 * denArg then
            let linN := (numA * S96 + denA - 1) / denA
            let eU := expUpN12 numA denArg
            let expBN := if eU ≤ S64 then 0 else ((eU - S64) * S96 + eU - 1) / eU
            Nat.min linN expBN
          else S96
      pN64 * termN + excCellsPureNat12 xLo sbN sbD ps hs

private theorem excCellsPureNat_le_12 (xLo sbN sbD : ℕ) :
    ∀ ps hs, excCellsPureNat xLo sbN sbD ps hs ≤ excCellsPureNat12 xLo sbN sbD ps hs
  | [], _ => le_rfl
  | _ :: _, [] => le_rfl
  | pN64 :: ps, (hN, hD) :: hs => by
      simp only [excCellsPureNat, excCellsPureNat12]
      apply Nat.add_le_add _ (excCellsPureNat_le_12 xLo sbN sbD ps hs)
      apply Nat.mul_le_mul_left
      rw [expUpN12_eq]
      by_cases hsm : xLo * hN * sbD * 4294967296 ≤ hD * sbN
      · simp only [hsm, ↓reduceIte, le_rfl]
      · simp only [hsm, ↓reduceIte]
        by_cases h16 : xLo * hN * sbD < 16 * (hD * sbN - hN * sbD)
        · simp only [h16, ↓reduceIte, le_rfl]
        · simp only [h16, ↓reduceIte]; exact Nat.min_le_right _ _

/-- Pure-`ℕ` `classLawExc` element bound (zero `ℚ` arithmetic, uses `expUpN12`). -/
def classLawExcFValNat2 (scDen xLo bsN bsD mrN mrD sbN sbD yNat : ℕ) : ℕ :=
  let hN := if yNat * bsD ≤ bsN * scDen then mrN * scDen * bsD
            else (yNat * bsD - bsN * scDen) * mrD + mrN * scDen * bsD
  let hD := scDen * bsD * mrD
  let num := xLo * hN * sbD
  let den := hD * sbN
  if num * 4294967296 ≤ den then (num * S96 + den - 1) / den
  else
    let aDen := den - hN * sbD
    if num < 16 * aDen then
      let linN := (num * S96 + den - 1) / den
      let eU := expUpN12 num aDen
      let expN := if eU ≤ S64 then 0 else ((eU - S64) * S96 + eU - 1) / eU
      Nat.min linN expN
    else S96

def classLawExcFast2Go (scDen xLo bsN bsD mrN mrD sbN sbD : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (wt, yNat) :: rest =>
      wt * classLawExcFValNat2 scDen xLo bsN bsD mrN mrD sbN sbD yNat +
        classLawExcFast2Go scDen xLo bsN bsD mrN mrD sbN sbD rest

def classLawExcFast2N96 (scDen xLo bsN bsD mrN mrD sbN sbD : ℕ) (cl : CLTable) : ℕ :=
  let s1 := classLawExcFast2Go scDen xLo bsN bsD mrN mrD sbN sbD cl.states
  let fT := classLawExcFValNat2 scDen xLo bsN bsD mrN mrD sbN sbD cl.yT
  (s1 + cl.rem * fT + cl.den - 1) / cl.den

private theorem classLawExcFValNat2_ge {scDen xLo yNat : ℕ} {bStar meanRest SsubB : ℚ}
    (hscPos : 0 < scDen) (hbs : 0 ≤ bStar) (hmr : 0 ≤ meanRest) (hSb : 0 < SsubB)
    (hhLt : (if (yNat : ℚ) / (scDen : ℚ) ≤ bStar then 0 else (yNat : ℚ) / (scDen : ℚ) - bStar) + meanRest < SsubB) :
    let y : ℚ := (yNat : ℚ) / (scDen : ℚ)
    let h := (if y ≤ bStar then 0 else y - bStar) + meanRest
    let a0 := h / SsubB
    let lin := (xLo : ℚ) * a0
    let expB := if lin / (1 - a0) < 16 then 1 - 1 / expUp (lin / (1 - a0)) 12 64 else 1
    (if lin ≤ expB then lin else expB) ≤
      (classLawExcFValNat2 scDen xLo bStar.num.toNat bStar.den meanRest.num.toNat meanRest.den
        SsubB.num.toNat SsubB.den yNat : ℚ) / (S96 : ℚ) := by
  unfold classLawExcFValNat2
  dsimp only
  have hS64 : (0 : ℚ) < (S64 : ℚ) := by rw [S64_cast]; positivity
  have hS96 : (0 : ℚ) < (S96 : ℚ) := by rw [S96_cast]; positivity
  have hscQ : (0 : ℚ) < (scDen : ℚ) := by exact_mod_cast hscPos
  have hbsD : (0 : ℚ) < (bStar.den : ℚ) := by exact_mod_cast bStar.den_pos
  have hmrD : (0 : ℚ) < (meanRest.den : ℚ) := by exact_mod_cast meanRest.den_pos
  have hsbD : (0 : ℚ) < (SsubB.den : ℚ) := by exact_mod_cast SsubB.den_pos
  have hsbN : 0 < SsubB.num.toNat := by
    have h1 : (0 : ℚ) < (SsubB.num.toNat : ℚ) / (SsubB.den : ℚ) := by rwa [rat_nonneg_eq_div (le_of_lt hSb)]
    rw [lt_div_iff₀ hsbD, zero_mul] at h1; exact_mod_cast h1
  set hN := if yNat * bStar.den ≤ bStar.num.toNat * scDen then meanRest.num.toNat * scDen * bStar.den
            else (yNat * bStar.den - bStar.num.toNat * scDen) * meanRest.den + meanRest.num.toNat * scDen * bStar.den
  set hD := scDen * bStar.den * meanRest.den
  have hhDpos : 0 < hD := Nat.mul_pos (Nat.mul_pos hscPos bStar.den_pos) meanRest.den_pos
  have hhDQ : (0 : ℚ) < (hD : ℚ) := by exact_mod_cast hhDpos
  have hhEq : ((hN : ℚ) / (hD : ℚ)) =
      (if (yNat : ℚ) / (scDen : ℚ) ≤ bStar then 0 else (yNat : ℚ) / (scDen : ℚ) - bStar) + meanRest := by
    have h1 : (yNat : ℚ) / (scDen : ℚ) ≤ bStar ↔ yNat * bStar.den ≤ bStar.num.toNat * scDen := by
      conv_lhs => rw [← rat_nonneg_eq_div hbs]
      rw [div_le_div_iff₀ hscQ hbsD]; exact_mod_cast Iff.rfl
    unfold hN hD
    by_cases hc : yNat * bStar.den ≤ bStar.num.toNat * scDen
    · simp only [hc, ↓reduceIte, h1.mpr hc, zero_add]
      conv_rhs => rw [← rat_nonneg_eq_div hmr]
      push_cast; field_simp
    · simp only [hc, ↓reduceIte, show ¬((yNat : ℚ) / (scDen : ℚ) ≤ bStar) from fun h => hc (h1.mp h)]
      conv_rhs => rw [← rat_nonneg_eq_div hbs, ← rat_nonneg_eq_div hmr]
      have hge : bStar.num.toNat * scDen ≤ yNat * bStar.den := by omega
      push_cast; rw [Nat.cast_sub hge]; push_cast; field_simp
  set h := (if (yNat : ℚ) / (scDen : ℚ) ≤ bStar then 0 else (yNat : ℚ) / (scDen : ℚ) - bStar) + meanRest
  have hhNN : 0 ≤ h := by rw [← hhEq]; positivity
  set num := xLo * hN * SsubB.den
  set den := hD * SsubB.num.toNat
  have hdenPos : 0 < den := Nat.mul_pos hhDpos hsbN
  have hdenQ : (0 : ℚ) < (den : ℚ) := by exact_mod_cast hdenPos
  have hlinEq : (xLo : ℚ) * (h / SsubB) = (num : ℚ) / (den : ℚ) := by
    rw [← hhEq]
    conv_lhs => rw [← rat_nonneg_eq_div (le_of_lt hSb)]
    unfold num den; push_cast; field_simp
  have hlinN : (xLo : ℚ) * (h / SsubB) ≤ (((num * S96 + den - 1) / den : ℕ) : ℚ) / (S96 : ℚ) := by
    rw [hlinEq]
    have h1 := div_le_div_of_nonneg_right (div_le_cdiv_nat (num * S96) den hdenPos) (le_of_lt hS96)
    have heq : ((num * S96 : ℕ) : ℚ) / (den : ℚ) / (S96 : ℚ) = (num : ℚ) / (den : ℚ) := by push_cast; field_simp
    rwa [heq] at h1
  by_cases hsm : num * 4294967296 ≤ den
  · simp only [hsm, ↓reduceIte]
    exact le_trans (by split_ifs <;> linarith) hlinN
  · simp only [hsm, ↓reduceIte]
    have hhLt' : hN * SsubB.den < den := by
      have h1 : (hN : ℚ) / (hD : ℚ) < (SsubB.num.toNat : ℚ) / (SsubB.den : ℚ) := by
        rw [hhEq, rat_nonneg_eq_div (le_of_lt hSb)]; exact hhLt
      rw [div_lt_div_iff₀ hhDQ hsbD] at h1
      have hnat : hN * SsubB.den < SsubB.num.toNat * hD := by exact_mod_cast h1
      calc hN * SsubB.den < SsubB.num.toNat * hD := hnat
        _ = den := Nat.mul_comm _ _
    set aDen := den - hN * SsubB.den
    have haDenPos : 0 < aDen := by omega
    have haDenQ : (0 : ℚ) < (aDen : ℚ) := by exact_mod_cast haDenPos
    have hargEq : (xLo : ℚ) * (h / SsubB) / (1 - h / SsubB) = (num : ℚ) / (aDen : ℚ) := by
      have h1sub : 1 - h / SsubB = (aDen : ℚ) / (den : ℚ) := by
        rw [← hhEq]
        conv_lhs => rw [← rat_nonneg_eq_div (le_of_lt hSb)]
        have hdenCast : (den : ℚ) = (hD : ℚ) * (SsubB.num.toNat : ℚ) := by unfold den; push_cast; rfl
        have hsbNQ : (0 : ℚ) < (SsubB.num.toNat : ℚ) := by exact_mod_cast hsbN
        unfold aDen; rw [Nat.cast_sub (le_of_lt hhLt'), hdenCast]; push_cast; field_simp
      rw [hlinEq, h1sub]; field_simp
    have h16iff : (xLo : ℚ) * (h / SsubB) / (1 - h / SsubB) < 16 ↔ num < 16 * aDen := by
      rw [hargEq, div_lt_iff₀ haDenQ]; exact_mod_cast Iff.rfl
    by_cases h16 : num < 16 * aDen
    · simp only [h16, ↓reduceIte, h16iff.mpr h16]
      have hargNN : 0 ≤ (num : ℚ) / (aDen : ℚ) := by positivity
      have hargLt : num < aDen * 2 ^ 12 := by omega
      have hexpUp := expUp_le_expUpN 64 haDenPos (le_of_eq hargEq) hargLt
      rw [← S64m1_eq, ← S64_eq, ← S64_cast, ← expUpN12_eq] at hexpUp
      set eU := expUpN12 num aDen
      have hge1 := expUp_ge_one ((xLo : ℚ) * (h / SsubB) / (1 - h / SsubB)) 12 64
        (by rw [hargEq]; exact hargNN) (lt_trans (h16iff.mpr h16) (by norm_num))
      have heUge : S64 ≤ eU := by
        have h1 : (1 : ℚ) ≤ (eU : ℚ) / (S64 : ℚ) := le_trans hge1 hexpUp
        rw [le_div_iff₀ hS64, one_mul] at h1; exact_mod_cast h1
      have heUPos : 0 < eU := Nat.lt_of_lt_of_le (by rw [S64_eq]; positivity) heUge
      have h1 : 1 - 1 / expUp ((xLo : ℚ) * (h / SsubB) / (1 - h / SsubB)) 12 64 ≤ 1 - (S64 : ℚ) / (eU : ℚ) := by
        have hinv := one_div_le_one_div_of_le (by linarith : (0 : ℚ) < expUp _ 12 64) hexpUp
        have heq : 1 / ((eU : ℚ) / (S64 : ℚ)) = (S64 : ℚ) / (eU : ℚ) := by field_simp
        rw [heq] at hinv; linarith
      have hexpNGe : 1 - 1 / expUp ((xLo : ℚ) * (h / SsubB) / (1 - h / SsubB)) 12 64 ≤
          ((if eU ≤ S64 then 0 else ((eU - S64) * S96 + eU - 1) / eU : ℕ) : ℚ) / (S96 : ℚ) := by
        by_cases heqS : eU ≤ S64
        · have heq : eU = S64 := le_antisymm heqS heUge
          simp only [heqS, ↓reduceIte, Nat.cast_zero, zero_div]
          rw [heq, div_self (ne_of_gt hS64), sub_self] at h1; exact h1
        · simp only [heqS, ↓reduceIte]
          have hsub : 1 - (S64 : ℚ) / (eU : ℚ) = ((eU - S64 : ℕ) : ℚ) / (eU : ℚ) := by
            rw [Nat.cast_sub heUge]; field_simp
          rw [hsub] at h1
          have h2 := div_le_div_of_nonneg_right (div_le_cdiv_nat ((eU - S64) * S96) eU heUPos) (le_of_lt hS96)
          have heq : (((eU - S64) * S96 : ℕ) : ℚ) / (eU : ℚ) / (S96 : ℚ) = ((eU - S64 : ℕ) : ℚ) / (eU : ℚ) := by
            push_cast; field_simp
          linarith
      by_cases hmn : (num * S96 + den - 1) / den ≤ (if eU ≤ S64 then 0 else ((eU - S64) * S96 + eU - 1) / eU)
      · simp only [Nat.min_def, hmn, ↓reduceIte]
        exact le_trans (by split_ifs <;> linarith) hlinN
      · simp only [Nat.min_def, hmn, ↓reduceIte]
        exact le_trans (by split_ifs <;> linarith) hexpNGe
    · simp only [h16, ↓reduceIte, show ¬((xLo : ℚ) * (h / SsubB) / (1 - h / SsubB) < 16) from fun h => h16 (h16iff.mp h)]
      rw [div_self (ne_of_gt hS96)]
      split_ifs <;> linarith

private theorem classLawExc_le_fast2 {D H k a n xLo : ℕ} {bStar meanRest : ℚ}
    (hH : D - H ≤ a * k) (hk4 : 4 ≤ k) (hbStar : 0 ≤ bStar)
    (hSb : 0 < (2 : ℚ) ^ D - bStar) (hmr : 0 ≤ meanRest)
    (hLt0 : (lawY k n 0 0 : ℚ) / ((2 ^ (a * k - (D - H)) : ℕ) : ℚ) + meanRest < (2 : ℚ) ^ D - bStar) :
    classLawExc D H k a n xLo bStar meanRest ≤
      (classLawExcFast2N96 (2 ^ (a * k - (D - H))) xLo bStar.num.toNat bStar.den meanRest.num.toNat meanRest.den
        ((2 : ℚ) ^ D - bStar).num.toNat ((2 : ℚ) ^ D - bStar).den (mkCL k a n) : ℚ) / (S96 : ℚ) := by
  unfold classLawExc classLawExcFast2N96 mkCL
  dsimp only
  have hsc := sc_eq_inv_scDen hH
  have hscPos : 0 < 2 ^ (a * k - (D - H)) := by positivity
  have hscQ : (0 : ℚ) < ((2 ^ (a * k - (D - H)) : ℕ) : ℚ) := by positivity
  have hdenPos : 0 < (2 ^ a) ^ (n * k) := by positivity
  have hdenQ : (0 : ℚ) < ((2 ^ a : ℚ) ^ (n * k)) := by positivity
  have hS96 : (0 : ℚ) < (S96 : ℚ) := by rw [S96_cast]; positivity
  have hltOf : ∀ {w v : ℕ}, v ≤ w → w ≤ 4 →
      (if (lawY k n w v : ℚ) / ((2 ^ (a * k - (D - H)) : ℕ) : ℚ) ≤ bStar then 0
       else (lawY k n w v : ℚ) / ((2 ^ (a * k - (D - H)) : ℕ) : ℚ) - bStar) + meanRest < (2 : ℚ) ^ D - bStar := by
    intro w v hvw hw
    have hle : (lawY k n w v : ℚ) / ((2 ^ (a * k - (D - H)) : ℕ) : ℚ) ≤
        (lawY k n 0 0 : ℚ) / ((2 ^ (a * k - (D - H)) : ℕ) : ℚ) := by
      apply div_le_div_of_nonneg_right _ (le_of_lt hscQ)
      exact_mod_cast lawY_le_zero_fast k n w v hvw (by omega)
    have hy0 : 0 ≤ (lawY k n 0 0 : ℚ) / ((2 ^ (a * k - (D - H)) : ℕ) : ℚ) := by positivity
    split_ifs <;> linarith
  have hstates : ∀ (ps : List (ℕ × ℕ)), (∀ p ∈ ps, p.2 ≤ p.1 ∧ p.1 ≤ 4) →
      (ps.map fun p =>
        (lawWt k a n p.1 p.2 : ℚ) *
        (let y := (lawY k n p.1 p.2 : ℚ) * ((2 : ℚ) ^ (D - H) / (2 ^ a : ℚ) ^ k)
         let h := (if y ≤ bStar then 0 else y - bStar) + meanRest
         let a0 := h / ((2 : ℚ) ^ D - bStar)
         let lin := (xLo : ℚ) * a0
         let expB := if lin / (1 - a0) < 16 then 1 - 1 / expUp (lin / (1 - a0)) 12 64 else 1
         if lin ≤ expB then lin else expB)).sum ≤
      (classLawExcFast2Go (2 ^ (a * k - (D - H))) xLo bStar.num.toNat bStar.den meanRest.num.toNat meanRest.den
        ((2 : ℚ) ^ D - bStar).num.toNat ((2 : ℚ) ^ D - bStar).den
        (ps.map fun p => (lawWt k a n p.1 p.2, lawY k n p.1 p.2)) : ℚ) / (S96 : ℚ) := by
    intro ps hps
    induction ps with
    | nil => simp [classLawExcFast2Go]
    | cons p rest ih =>
        simp only [List.map_cons, List.sum_cons, classLawExcFast2Go]
        have hp4 := hps p (List.mem_cons_self ..)
        have hih := ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))
        have hyEq : (lawY k n p.1 p.2 : ℚ) * ((2 : ℚ) ^ (D - H) / (2 ^ a : ℚ) ^ k) =
            (lawY k n p.1 p.2 : ℚ) / ((2 ^ (a * k - (D - H)) : ℕ) : ℚ) := by rw [hsc]; ring
        rw [hyEq]
        have hf := classLawExcFValNat2_ge (xLo := xLo) hscPos hbStar hmr hSb (hltOf hp4.1 hp4.2)
        have ht := mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg (lawWt k a n p.1 p.2))
        have hadd : ((lawWt k a n p.1 p.2 * classLawExcFValNat2 (2 ^ (a * k - (D - H))) xLo
            bStar.num.toNat bStar.den meanRest.num.toNat meanRest.den
            ((2 : ℚ) ^ D - bStar).num.toNat ((2 : ℚ) ^ D - bStar).den (lawY k n p.1 p.2) +
            classLawExcFast2Go (2 ^ (a * k - (D - H))) xLo bStar.num.toNat bStar.den meanRest.num.toNat meanRest.den
            ((2 : ℚ) ^ D - bStar).num.toNat ((2 : ℚ) ^ D - bStar).den
              (rest.map fun p => (lawWt k a n p.1 p.2, lawY k n p.1 p.2)) : ℕ) : ℚ) / (S96 : ℚ) =
            (lawWt k a n p.1 p.2 : ℚ) * ((classLawExcFValNat2 (2 ^ (a * k - (D - H))) xLo
              bStar.num.toNat bStar.den meanRest.num.toNat meanRest.den
              ((2 : ℚ) ^ D - bStar).num.toNat ((2 : ℚ) ^ D - bStar).den (lawY k n p.1 p.2) : ℚ) / (S96 : ℚ)) +
            (classLawExcFast2Go (2 ^ (a * k - (D - H))) xLo bStar.num.toNat bStar.den meanRest.num.toNat meanRest.den
              ((2 : ℚ) ^ D - bStar).num.toNat ((2 : ℚ) ^ D - bStar).den
              (rest.map fun p => (lawWt k a n p.1 p.2, lawY k n p.1 p.2)) : ℚ) / (S96 : ℚ) := by
          push_cast; ring
        rw [hadd]; linarith
  have hs1 := hstates (lawStates 4) (by decide)
  have hyT : (lawY k n 4 0 : ℚ) * ((2 : ℚ) ^ (D - H) / (2 ^ a : ℚ) ^ k) =
      (lawY k n 4 0 : ℚ) / ((2 ^ (a * k - (D - H)) : ℕ) : ℚ) := by rw [hsc]; ring
  rw [hyT]
  have hfT := mul_le_mul_of_nonneg_left
    (classLawExcFValNat2_ge (xLo := xLo) hscPos hbStar hmr hSb (hltOf (w := 4) (v := 0) (by omega) (by omega)))
    (Nat.cast_nonneg ((2 ^ a) ^ (n * k) - lawMass k a n 4))
  set totN := classLawExcFast2Go (2 ^ (a * k - (D - H))) xLo bStar.num.toNat bStar.den meanRest.num.toNat meanRest.den
      ((2 : ℚ) ^ D - bStar).num.toNat ((2 : ℚ) ^ D - bStar).den
      ((lawStates 4).map fun p => (lawWt k a n p.1 p.2, lawY k n p.1 p.2)) +
      ((2 ^ a) ^ (n * k) - lawMass k a n 4) *
      classLawExcFValNat2 (2 ^ (a * k - (D - H))) xLo bStar.num.toNat bStar.den meanRest.num.toNat meanRest.den
      ((2 : ℚ) ^ D - bStar).num.toNat ((2 : ℚ) ^ D - bStar).den (lawY k n 4 0)
  have hnum : ((((lawStates 4).map fun p =>
        (lawWt k a n p.1 p.2 : ℚ) *
        (let y := (lawY k n p.1 p.2 : ℚ) * ((2 : ℚ) ^ (D - H) / (2 ^ a : ℚ) ^ k)
         let h := (if y ≤ bStar then 0 else y - bStar) + meanRest
         let a0 := h / ((2 : ℚ) ^ D - bStar)
         let lin := (xLo : ℚ) * a0
         let expB := if lin / (1 - a0) < 16 then 1 - 1 / expUp (lin / (1 - a0)) 12 64 else 1
         if lin ≤ expB then lin else expB)).sum) +
      (((2 ^ a) ^ (n * k) - lawMass k a n 4 : ℕ) : ℚ) *
        (let y := (lawY k n 4 0 : ℚ) / ((2 ^ (a * k - (D - H)) : ℕ) : ℚ)
         let h := (if y ≤ bStar then 0 else y - bStar) + meanRest
         let a0 := h / ((2 : ℚ) ^ D - bStar)
         let lin := (xLo : ℚ) * a0
         let expB := if lin / (1 - a0) < 16 then 1 - 1 / expUp (lin / (1 - a0)) 12 64 else 1
         if lin ≤ expB then lin else expB)) ≤ (totN : ℚ) / (S96 : ℚ) := by
    have heq : (totN : ℚ) / (S96 : ℚ) =
        (classLawExcFast2Go (2 ^ (a * k - (D - H))) xLo bStar.num.toNat bStar.den meanRest.num.toNat meanRest.den
          ((2 : ℚ) ^ D - bStar).num.toNat ((2 : ℚ) ^ D - bStar).den
          ((lawStates 4).map fun p => (lawWt k a n p.1 p.2, lawY k n p.1 p.2)) : ℚ) / (S96 : ℚ) +
        (((2 ^ a) ^ (n * k) - lawMass k a n 4 : ℕ) : ℚ) *
          ((classLawExcFValNat2 (2 ^ (a * k - (D - H))) xLo bStar.num.toNat bStar.den meanRest.num.toNat meanRest.den
            ((2 : ℚ) ^ D - bStar).num.toNat ((2 : ℚ) ^ D - bStar).den (lawY k n 4 0) : ℚ) / (S96 : ℚ)) := by
      simp only [totN]; push_cast; ring
    rw [heq]; linarith
  have hdiv := div_le_div_of_nonneg_right hnum (le_of_lt hdenQ)
  have hcdiv := div_le_div_of_nonneg_right (div_le_cdiv_nat totN ((2 ^ a) ^ (n * k)) hdenPos) (le_of_lt hS96)
  have heq2 : (totN : ℚ) / (S96 : ℚ) / ((2 ^ a : ℚ) ^ (n * k)) =
      (totN : ℚ) / (((2 ^ a) ^ (n * k) : ℕ) : ℚ) / (S96 : ℚ) := by push_cast; ring
  linarith

/-- Pure-`ℕ` tight `excN6Val` upper bound (scaled by `S64`). -/
def excN6ValTightN64 (b : ℕ) (p0 : Precomp0) (S_nat xLo bsN bsD sbN sbD bLoUbUp binE_div2uLo : ℕ)
    (exactN6 : Option ExactN6Cert) : ℕ :=
  match exactN6 with
  | none => 0
  | some n6 =>
      let mrN := n6.meanRest.num.toNat; let mrD := n6.meanRest.den
      let cl6 := p0.cl.getD 2 ⟨[], 0, 0, 1, [], 0, 0⟩
      let cl7 := p0.cl.getD 3 ⟨[], 0, 0, 1, [], 0, 0⟩
      let f6N := classLawExcFast2N96 p0.scDen xLo bsN bsD mrN mrD sbN sbD cl6
      let f7N := classLawExcFast2N96 p0.scDen xLo bsN bsD mrN mrD sbN sbD cl7
      let p6N := n6.pBin6.num.toNat; let p6D := n6.pBin6.den
      let p7N := n6.pBin7.num.toNat; let p7D := n6.pBin7.den
      let t6 := (bLoUbUp * (2 ^ b) * p6N * f6N * S_nat + p6D * S96 * 2 * xLo - 1) / (p6D * S96 * 2 * xLo)
      let t7 := (bLoUbUp * (2 ^ b) * p7N * f7N * S_nat + p7D * S96 * 2 * xLo - 1) / (p7D * S96 * 2 * xLo)
      let p8N := n6.pBin8Ge.num.toNat; let p8D := n6.pBin8Ge.den
      let pr8N := n6.price8Ge.num.toNat; let pr8D := n6.price8Ge.den
      let t8a := (bLoUbUp * (2 ^ b) * p8N * S_nat + p8D * 2 * xLo - 1) / (p8D * 2 * xLo)
      let t8b := (pr8N * S64 + 2 * pr8D - 1) / (2 * pr8D)
      t6 + t7 + Nat.min t8a t8b + binE_div2uLo

/-- Pure-`ℕ` linear `excN6Val` upper bound (scaled by `S64`). -/
def excN6ValLinN64 (b : ℕ) (S_nat xLo sbN sbD bLoUbUp binE_div2uLo hBar6N96 hBar7N96 : ℕ)
    (exactN6 : Option ExactN6Cert) : ℕ :=
  match exactN6 with
  | none => 0
  | some n6 =>
      let p6N := n6.pBin6.num.toNat; let p6D := n6.pBin6.den
      let p7N := n6.pBin7.num.toNat; let p7D := n6.pBin7.den
      let t6 := (bLoUbUp * (2 ^ b) * p6N * hBar6N96 * S_nat * sbD + p6D * S96 * 2 * sbN - 1) / (p6D * S96 * 2 * sbN)
      let t7 := (bLoUbUp * (2 ^ b) * p7N * hBar7N96 * S_nat * sbD + p7D * S96 * 2 * sbN - 1) / (p7D * S96 * 2 * sbN)
      let p8N := n6.pBin8Ge.num.toNat; let p8D := n6.pBin8Ge.den
      let pr8N := n6.price8Ge.num.toNat; let pr8D := n6.price8Ge.den
      let t8a := (bLoUbUp * (2 ^ b) * p8N * S_nat + p8D * 2 * xLo - 1) / (p8D * 2 * xLo)
      let t8b := (pr8N * S64 + 2 * pr8D - 1) / (2 * pr8D)
      t6 + t7 + Nat.min t8a t8b + binE_div2uLo

private def ExactN6NN2 : Option ExactN6Cert → Prop
  | none => True
  | some n6 => 0 ≤ n6.meanRest ∧ 0 ≤ n6.pBin6 ∧ 0 ≤ n6.pBin7 ∧ 0 ≤ n6.pBin8Ge ∧ 0 ≤ n6.price8Ge

private theorem excN6_t8_le {b D xLo bLoUbUp : ℕ} {bLoUb p8 pr8 : ℚ}
    (hxLo : 0 < xLo) (_hbLoUbNN : 0 ≤ bLoUb) (hbLoUbLe : bLoUb ≤ (bLoUbUp : ℚ) / (S64 : ℚ))
    (hp8 : 0 ≤ p8) (hpr8 : 0 ≤ pr8) :
    let uLo : ℚ := (xLo : ℚ) / (2 : ℚ) ^ D
    (if bLoUb * (2 ^ b : ℚ) * p8 ≤ uLo * pr8 then bLoUb * (2 ^ b : ℚ) * p8 else uLo * pr8) / (2 * uLo) ≤
      (Nat.min ((bLoUbUp * 2 ^ b * p8.num.toNat * 2 ^ D + p8.den * 2 * xLo - 1) / (p8.den * 2 * xLo))
        ((pr8.num.toNat * S64 + 2 * pr8.den - 1) / (2 * pr8.den)) : ℚ) / (S64 : ℚ) := by
  dsimp only
  have hS64 : (0 : ℚ) < (S64 : ℚ) := by rw [S64_cast]; positivity
  have hSD : (0 : ℚ) < (2 : ℚ) ^ D := by positivity
  have hxQ : (0 : ℚ) < (xLo : ℚ) := by exact_mod_cast hxLo
  have huLoPos : (0 : ℚ) < (xLo : ℚ) / (2 : ℚ) ^ D := div_pos hxQ hSD
  have ht8a : bLoUb * (2 ^ b : ℚ) * p8 / (2 * ((xLo : ℚ) / (2 : ℚ) ^ D)) ≤
      (((bLoUbUp * 2 ^ b * p8.num.toNat * 2 ^ D + p8.den * 2 * xLo - 1) / (p8.den * 2 * xLo) : ℕ) : ℚ) / (S64 : ℚ) := by
    have hmul : bLoUb * (2 ^ b : ℚ) * p8 ≤ ((bLoUbUp : ℚ) / (S64 : ℚ)) * (2 ^ b : ℚ) * p8 := by
      have h1 := mul_le_mul_of_nonneg_right hbLoUbLe (by positivity : (0 : ℚ) ≤ (2 ^ b : ℚ))
      exact mul_le_mul_of_nonneg_right h1 hp8
    have hdiv := div_le_div_of_nonneg_right hmul (by linarith only [huLoPos] : (0 : ℚ) ≤ 2 * ((xLo : ℚ) / (2 : ℚ) ^ D))
    have hcd := div_le_div_of_nonneg_right
      (div_le_cdiv_nat (bLoUbUp * 2 ^ b * p8.num.toNat * 2 ^ D) (p8.den * 2 * xLo) (by positivity)) (le_of_lt hS64)
    have hp8D : (0 : ℚ) < (p8.den : ℚ) := by exact_mod_cast p8.den_pos
    have heq : ((bLoUbUp : ℚ) / (S64 : ℚ)) * (2 ^ b : ℚ) * p8 / (2 * ((xLo : ℚ) / (2 : ℚ) ^ D)) =
        ((bLoUbUp * 2 ^ b * p8.num.toNat * 2 ^ D : ℕ) : ℚ) / ((p8.den * 2 * xLo : ℕ) : ℚ) / (S64 : ℚ) := by
      conv_lhs => rw [← rat_nonneg_eq_div hp8]
      push_cast; field_simp
    rw [heq] at hdiv; exact le_trans hdiv hcd
  have ht8b : ((xLo : ℚ) / (2 : ℚ) ^ D) * pr8 / (2 * ((xLo : ℚ) / (2 : ℚ) ^ D)) ≤
      (((pr8.num.toNat * S64 + 2 * pr8.den - 1) / (2 * pr8.den) : ℕ) : ℚ) / (S64 : ℚ) := by
    have hcd := div_le_div_of_nonneg_right
      (div_le_cdiv_nat (pr8.num.toNat * S64) (2 * pr8.den) (by positivity)) (le_of_lt hS64)
    have hpr8D : (0 : ℚ) < (pr8.den : ℚ) := by exact_mod_cast pr8.den_pos
    have heq : ((xLo : ℚ) / (2 : ℚ) ^ D) * pr8 / (2 * ((xLo : ℚ) / (2 : ℚ) ^ D)) =
        ((pr8.num.toNat * S64 : ℕ) : ℚ) / ((2 * pr8.den : ℕ) : ℚ) / (S64 : ℚ) := by
      conv_lhs => rw [← rat_nonneg_eq_div hpr8]
      push_cast; field_simp
    rw [heq]; exact hcd
  have hle1 : (if bLoUb * (2 ^ b : ℚ) * p8 ≤ ((xLo : ℚ) / (2 : ℚ) ^ D) * pr8
      then bLoUb * (2 ^ b : ℚ) * p8 else ((xLo : ℚ) / (2 : ℚ) ^ D) * pr8) / (2 * ((xLo : ℚ) / (2 : ℚ) ^ D)) ≤
      bLoUb * (2 ^ b : ℚ) * p8 / (2 * ((xLo : ℚ) / (2 : ℚ) ^ D)) := by
    apply div_le_div_of_nonneg_right _ (by linarith only [huLoPos]); split_ifs <;> linarith
  have hle2 : (if bLoUb * (2 ^ b : ℚ) * p8 ≤ ((xLo : ℚ) / (2 : ℚ) ^ D) * pr8
      then bLoUb * (2 ^ b : ℚ) * p8 else ((xLo : ℚ) / (2 : ℚ) ^ D) * pr8) / (2 * ((xLo : ℚ) / (2 : ℚ) ^ D)) ≤
      ((xLo : ℚ) / (2 : ℚ) ^ D) * pr8 / (2 * ((xLo : ℚ) / (2 : ℚ) ^ D)) := by
    apply div_le_div_of_nonneg_right _ (by linarith only [huLoPos]); split_ifs <;> linarith
  by_cases hmn : (bLoUbUp * 2 ^ b * p8.num.toNat * 2 ^ D + p8.den * 2 * xLo - 1) / (p8.den * 2 * xLo) ≤
      (pr8.num.toNat * S64 + 2 * pr8.den - 1) / (2 * pr8.den)
  · simp only [Nat.min_def, hmn, ↓reduceIte]; exact le_trans hle1 ht8a
  · simp only [Nat.min_def, hmn, ↓reduceIte]; exact le_trans hle2 ht8b

private theorem excN6Val_le_tightN64 {D H b k a xLo bLoUbUp binE_div2uLo : ℕ}
    {bStar bLoUb binE : ℚ} {exactN6 : Option ExactN6Cert}
    (hH : D - H ≤ a * k) (hk4 : 4 ≤ k) (hxLo : 0 < xLo)
    (hbStar : 0 ≤ bStar) (hSb : 0 < (2 : ℚ) ^ D - bStar)
    (hbLoUbNN : 0 ≤ bLoUb) (hbLoUbLe : bLoUb ≤ (bLoUbUp : ℚ) / (S64 : ℚ))
    (hbinELe : binE / (2 * ((xLo : ℚ) / (2 : ℚ) ^ D)) ≤ (binE_div2uLo : ℚ) / (S64 : ℚ))
    (hnn : ExactN6NN2 exactN6) (hok : okExactN6 D H k a bStar ((2 : ℚ) ^ D) exactN6 = true) :
    excN6Val D H b k a xLo bStar bLoUb ((xLo : ℚ) / (2 : ℚ) ^ D) binE exactN6 ≤
      (excN6ValTightN64 b (mkPrecomp0 D H k a) (2 ^ D) xLo bStar.num.toNat bStar.den
        ((2 : ℚ) ^ D - bStar).num.toNat ((2 : ℚ) ^ D - bStar).den bLoUbUp binE_div2uLo exactN6 : ℚ) / (S64 : ℚ) := by
  cases exactN6 with
  | none => simp [excN6Val, excN6ValTightN64]
  | some n6 =>
      rcases hnn with ⟨hmr, hp6, hp7, hp8, hpr8⟩
      unfold okExactN6 at hok; simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      have hsc := sc_eq_inv_scDen hH
      have hLt6 : (lawY k 6 0 0 : ℚ) / ((2 ^ (a * k - (D - H)) : ℕ) : ℚ) + n6.meanRest < (2 : ℚ) ^ D - bStar := by
        have h := hok.1; rw [hsc] at h; rw [show (lawY k 6 0 0 : ℚ) * (1 / ((2 ^ (a * k - (D - H)) : ℕ) : ℚ)) = (lawY k 6 0 0 : ℚ) / ((2 ^ (a * k - (D - H)) : ℕ) : ℚ) by ring] at h; exact h
      have hLt7 : (lawY k 7 0 0 : ℚ) / ((2 ^ (a * k - (D - H)) : ℕ) : ℚ) + n6.meanRest < (2 : ℚ) ^ D - bStar := by
        have h := hok.2; rw [hsc] at h; rw [show (lawY k 7 0 0 : ℚ) * (1 / ((2 ^ (a * k - (D - H)) : ℕ) : ℚ)) = (lawY k 7 0 0 : ℚ) / ((2 ^ (a * k - (D - H)) : ℕ) : ℚ) by ring] at h; exact h
      have hf6 := classLawExc_le_fast2 (n := 6) (xLo := xLo) hH hk4 hbStar hSb hmr hLt6
      have hf7 := classLawExc_le_fast2 (n := 7) (xLo := xLo) hH hk4 hbStar hSb hmr hLt7
      have hS64 : (0 : ℚ) < (S64 : ℚ) := by rw [S64_cast]; positivity
      have hS96 : (0 : ℚ) < (S96 : ℚ) := by rw [S96_cast]; positivity
      have hS96pos : 0 < S96 := by rw [S96_eq]; positivity
      have hxQ : (0 : ℚ) < (xLo : ℚ) := by exact_mod_cast hxLo
      have hSD : (0 : ℚ) < (2 : ℚ) ^ D := by positivity
      have huLoPos : (0 : ℚ) < (xLo : ℚ) / (2 : ℚ) ^ D := div_pos hxQ hSD
      have hcl6 : (mkPrecomp0 D H k a).cl.getD 2 ⟨[], 0, 0, 1, [], 0, 0⟩ = mkCL k a 6 := rfl
      have hcl7 : (mkPrecomp0 D H k a).cl.getD 3 ⟨[], 0, 0, 1, [], 0, 0⟩ = mkCL k a 7 := rfl
      have hscDen : (mkPrecomp0 D H k a).scDen = 2 ^ (a * k - (D - H)) := rfl
      unfold excN6Val excN6ValTightN64
      dsimp only
      rw [hcl6, hcl7, hscDen]
      set f6N := classLawExcFast2N96 (2 ^ (a * k - (D - H))) xLo bStar.num.toNat bStar.den
        n6.meanRest.num.toNat n6.meanRest.den ((2 : ℚ) ^ D - bStar).num.toNat ((2 : ℚ) ^ D - bStar).den (mkCL k a 6)
      set f7N := classLawExcFast2N96 (2 ^ (a * k - (D - H))) xLo bStar.num.toNat bStar.den
        n6.meanRest.num.toNat n6.meanRest.den ((2 : ℚ) ^ D - bStar).num.toNat ((2 : ℚ) ^ D - bStar).den (mkCL k a 7)
      have ht6 : bLoUb * (2 ^ b : ℚ) * (n6.pBin6 * classLawExc D H k a 6 xLo bStar n6.meanRest) /
            (2 * ((xLo : ℚ) / (2 : ℚ) ^ D)) ≤
          (((bLoUbUp * 2 ^ b * n6.pBin6.num.toNat * f6N * 2 ^ D + n6.pBin6.den * S96 * 2 * xLo - 1) /
            (n6.pBin6.den * S96 * 2 * xLo) : ℕ) : ℚ) / (S64 : ℚ) := by
        have hmul : bLoUb * (2 ^ b : ℚ) * (n6.pBin6 * classLawExc D H k a 6 xLo bStar n6.meanRest) ≤
            ((bLoUbUp : ℚ) / (S64 : ℚ)) * (2 ^ b : ℚ) * (n6.pBin6 * ((f6N : ℚ) / (S96 : ℚ))) := by
          have h1 : n6.pBin6 * classLawExc D H k a 6 xLo bStar n6.meanRest ≤ n6.pBin6 * ((f6N : ℚ) / (S96 : ℚ)) :=
            mul_le_mul_of_nonneg_left hf6 hp6
          have h2 : bLoUb * (2 ^ b : ℚ) * (n6.pBin6 * classLawExc D H k a 6 xLo bStar n6.meanRest) ≤
              bLoUb * (2 ^ b : ℚ) * (n6.pBin6 * ((f6N : ℚ) / (S96 : ℚ))) :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg hbLoUbNN (by positivity))
          have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbLoUbLe (by positivity : (0 : ℚ) ≤ (2 ^ b : ℚ)))
            (by positivity : 0 ≤ n6.pBin6 * ((f6N : ℚ) / (S96 : ℚ)))
          linarith only [h2, h3]
        have hdiv := div_le_div_of_nonneg_right hmul (by linarith only [huLoPos] : (0 : ℚ) ≤ 2 * ((xLo : ℚ) / (2 : ℚ) ^ D))
        have hcd := div_le_div_of_nonneg_right
          (div_le_cdiv_nat (bLoUbUp * 2 ^ b * n6.pBin6.num.toNat * f6N * 2 ^ D) (n6.pBin6.den * S96 * 2 * xLo)
            (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos n6.pBin6.den_pos hS96pos) (by omega)) hxLo)) (le_of_lt hS64)
        have hp6D : (0 : ℚ) < (n6.pBin6.den : ℚ) := by exact_mod_cast n6.pBin6.den_pos
        have heq : ((bLoUbUp : ℚ) / (S64 : ℚ)) * (2 ^ b : ℚ) * (n6.pBin6 * ((f6N : ℚ) / (S96 : ℚ))) /
              (2 * ((xLo : ℚ) / (2 : ℚ) ^ D)) =
            ((bLoUbUp * 2 ^ b * n6.pBin6.num.toNat * f6N * 2 ^ D : ℕ) : ℚ) /
              ((n6.pBin6.den * S96 * 2 * xLo : ℕ) : ℚ) / (S64 : ℚ) := by
          conv_lhs => rw [← rat_nonneg_eq_div hp6]
          push_cast; field_simp
        rw [heq] at hdiv; exact le_trans hdiv hcd
      have ht7 : bLoUb * (2 ^ b : ℚ) * (n6.pBin7 * classLawExc D H k a 7 xLo bStar n6.meanRest) /
            (2 * ((xLo : ℚ) / (2 : ℚ) ^ D)) ≤
          (((bLoUbUp * 2 ^ b * n6.pBin7.num.toNat * f7N * 2 ^ D + n6.pBin7.den * S96 * 2 * xLo - 1) /
            (n6.pBin7.den * S96 * 2 * xLo) : ℕ) : ℚ) / (S64 : ℚ) := by
        have hmul : bLoUb * (2 ^ b : ℚ) * (n6.pBin7 * classLawExc D H k a 7 xLo bStar n6.meanRest) ≤
            ((bLoUbUp : ℚ) / (S64 : ℚ)) * (2 ^ b : ℚ) * (n6.pBin7 * ((f7N : ℚ) / (S96 : ℚ))) := by
          have h1 : n6.pBin7 * classLawExc D H k a 7 xLo bStar n6.meanRest ≤ n6.pBin7 * ((f7N : ℚ) / (S96 : ℚ)) :=
            mul_le_mul_of_nonneg_left hf7 hp7
          have h2 : bLoUb * (2 ^ b : ℚ) * (n6.pBin7 * classLawExc D H k a 7 xLo bStar n6.meanRest) ≤
              bLoUb * (2 ^ b : ℚ) * (n6.pBin7 * ((f7N : ℚ) / (S96 : ℚ))) :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg hbLoUbNN (by positivity))
          have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbLoUbLe (by positivity : (0 : ℚ) ≤ (2 ^ b : ℚ)))
            (by positivity : 0 ≤ n6.pBin7 * ((f7N : ℚ) / (S96 : ℚ)))
          linarith only [h2, h3]
        have hdiv := div_le_div_of_nonneg_right hmul (by linarith only [huLoPos] : (0 : ℚ) ≤ 2 * ((xLo : ℚ) / (2 : ℚ) ^ D))
        have hcd := div_le_div_of_nonneg_right
          (div_le_cdiv_nat (bLoUbUp * 2 ^ b * n6.pBin7.num.toNat * f7N * 2 ^ D) (n6.pBin7.den * S96 * 2 * xLo)
            (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos n6.pBin7.den_pos hS96pos) (by omega)) hxLo)) (le_of_lt hS64)
        have hp7D : (0 : ℚ) < (n6.pBin7.den : ℚ) := by exact_mod_cast n6.pBin7.den_pos
        have heq : ((bLoUbUp : ℚ) / (S64 : ℚ)) * (2 ^ b : ℚ) * (n6.pBin7 * ((f7N : ℚ) / (S96 : ℚ))) /
              (2 * ((xLo : ℚ) / (2 : ℚ) ^ D)) =
            ((bLoUbUp * 2 ^ b * n6.pBin7.num.toNat * f7N * 2 ^ D : ℕ) : ℚ) /
              ((n6.pBin7.den * S96 * 2 * xLo : ℕ) : ℚ) / (S64 : ℚ) := by
          conv_lhs => rw [← rat_nonneg_eq_div hp7]
          push_cast; field_simp
        rw [heq] at hdiv; exact le_trans hdiv hcd
      have ht8 := excN6_t8_le (b := b) (D := D) hxLo hbLoUbNN hbLoUbLe hp8 hpr8
      have hsplit : (bLoUb * (2 ^ b : ℚ) * (n6.pBin6 * classLawExc D H k a 6 xLo bStar n6.meanRest +
            n6.pBin7 * classLawExc D H k a 7 xLo bStar n6.meanRest) +
          (if bLoUb * (2 ^ b : ℚ) * n6.pBin8Ge ≤ ((xLo : ℚ) / (2 : ℚ) ^ D) * n6.price8Ge
           then bLoUb * (2 ^ b : ℚ) * n6.pBin8Ge else ((xLo : ℚ) / (2 : ℚ) ^ D) * n6.price8Ge) + binE) /
            (2 * ((xLo : ℚ) / (2 : ℚ) ^ D)) =
          bLoUb * (2 ^ b : ℚ) * (n6.pBin6 * classLawExc D H k a 6 xLo bStar n6.meanRest) / (2 * ((xLo : ℚ) / (2 : ℚ) ^ D)) +
          bLoUb * (2 ^ b : ℚ) * (n6.pBin7 * classLawExc D H k a 7 xLo bStar n6.meanRest) / (2 * ((xLo : ℚ) / (2 : ℚ) ^ D)) +
          (if bLoUb * (2 ^ b : ℚ) * n6.pBin8Ge ≤ ((xLo : ℚ) / (2 : ℚ) ^ D) * n6.price8Ge
           then bLoUb * (2 ^ b : ℚ) * n6.pBin8Ge else ((xLo : ℚ) / (2 : ℚ) ^ D) * n6.price8Ge) / (2 * ((xLo : ℚ) / (2 : ℚ) ^ D)) +
          binE / (2 * ((xLo : ℚ) / (2 : ℚ) ^ D)) := by ring
      rw [hsplit]
      have hsum : ∀ (a1 a2 a3 a4 : ℕ), ((a1 + a2 + a3 + a4 : ℕ) : ℚ) / (S64 : ℚ) =
          (a1 : ℚ) / (S64 : ℚ) + (a2 : ℚ) / (S64 : ℚ) + (a3 : ℚ) / (S64 : ℚ) + (a4 : ℚ) / (S64 : ℚ) := by
        intro a1 a2 a3 a4; push_cast; ring
      rw [hsum]
      exact add_le_add (add_le_add (add_le_add ht6 ht7) ht8) hbinELe

private def exactN6HBarN96 (p0 : Precomp0) (idx : ℕ) (bs : ℚ) : Option ExactN6Cert → ℕ
  | none => 0
  | some n6 =>
      let cl := p0.cl.getD idx ⟨[], 0, 0, 1, [], 0, 0⟩
      (classLawExcLinGo p0.scDen bs n6.meanRest cl.states + cl.rem * classLawHNat p0.scDen bs n6.meanRest cl.yT + cl.den - 1) / cl.den

private theorem excN6Val_le_linN64 {D H b k a xLo bLoUbUp binE_div2uLo : ℕ}
    {bStar bLoUb binE : ℚ} {exactN6 : Option ExactN6Cert}
    (hH : D - H ≤ a * k) (hxLo : 0 < xLo)
    (hSb : 0 < (2 : ℚ) ^ D - bStar)
    (hbLoUbNN : 0 ≤ bLoUb) (hbLoUbLe : bLoUb ≤ (bLoUbUp : ℚ) / (S64 : ℚ))
    (hbinELe : binE / (2 * ((xLo : ℚ) / (2 : ℚ) ^ D)) ≤ (binE_div2uLo : ℚ) / (S64 : ℚ))
    (hnn : ExactN6NN2 exactN6) :
    excN6Val D H b k a xLo bStar bLoUb ((xLo : ℚ) / (2 : ℚ) ^ D) binE exactN6 ≤
      (excN6ValLinN64 b (2 ^ D) xLo ((2 : ℚ) ^ D - bStar).num.toNat ((2 : ℚ) ^ D - bStar).den
        bLoUbUp binE_div2uLo (exactN6HBarN96 (mkPrecomp0 D H k a) 2 bStar exactN6)
        (exactN6HBarN96 (mkPrecomp0 D H k a) 3 bStar exactN6) exactN6 : ℚ) / (S64 : ℚ) := by
  cases exactN6 with
  | none => simp [excN6Val, excN6ValLinN64]
  | some n6 =>
      rcases hnn with ⟨hmr, hp6, hp7, hp8, hpr8⟩
      have hf6 := classLawExc_le_lin (n := 6) (xLo := xLo) hH hSb hmr
      have hf7 := classLawExc_le_lin (n := 7) (xLo := xLo) hH hSb hmr
      have hS64 : (0 : ℚ) < (S64 : ℚ) := by rw [S64_cast]; positivity
      have hS96 : (0 : ℚ) < (S96 : ℚ) := by rw [S96_cast]; positivity
      have hS96pos : 0 < S96 := by rw [S96_eq]; positivity
      have hxQ : (0 : ℚ) < (xLo : ℚ) := by exact_mod_cast hxLo
      have hSD : (0 : ℚ) < (2 : ℚ) ^ D := by positivity
      have huLoPos : (0 : ℚ) < (xLo : ℚ) / (2 : ℚ) ^ D := div_pos hxQ hSD
      have hsbD : (0 : ℚ) < (((2 : ℚ) ^ D - bStar).den : ℚ) := by exact_mod_cast ((2 : ℚ) ^ D - bStar).den_pos
      have hsbNpos : 0 < ((2 : ℚ) ^ D - bStar).num.toNat := by
        have h1 : (0 : ℚ) < (((2 : ℚ) ^ D - bStar).num.toNat : ℚ) / (((2 : ℚ) ^ D - bStar).den : ℚ) := by
          rwa [rat_nonneg_eq_div (le_of_lt hSb)]
        rw [lt_div_iff₀ hsbD, zero_mul] at h1; exact_mod_cast h1
      have hsbNQ : (0 : ℚ) < (((2 : ℚ) ^ D - bStar).num.toNat : ℚ) := by exact_mod_cast hsbNpos
      have hhb6 : classLawExcHBar (2 ^ (a * k - (D - H))) (mkCL k a 6) bStar n6.meanRest =
          (exactN6HBarN96 (mkPrecomp0 D H k a) 2 bStar (some n6) : ℚ) / (S96 : ℚ) := rfl
      have hhb7 : classLawExcHBar (2 ^ (a * k - (D - H))) (mkCL k a 7) bStar n6.meanRest =
          (exactN6HBarN96 (mkPrecomp0 D H k a) 3 bStar (some n6) : ℚ) / (S96 : ℚ) := rfl
      rw [hhb6] at hf6; rw [hhb7] at hf7
      set hb6 := exactN6HBarN96 (mkPrecomp0 D H k a) 2 bStar (some n6)
      set hb7 := exactN6HBarN96 (mkPrecomp0 D H k a) 3 bStar (some n6)
      unfold excN6Val excN6ValLinN64; dsimp only
      have ht6 : bLoUb * (2 ^ b : ℚ) * (n6.pBin6 * classLawExc D H k a 6 xLo bStar n6.meanRest) /
            (2 * ((xLo : ℚ) / (2 : ℚ) ^ D)) ≤
          (((bLoUbUp * 2 ^ b * n6.pBin6.num.toNat * hb6 * 2 ^ D * ((2 : ℚ) ^ D - bStar).den +
            n6.pBin6.den * S96 * 2 * ((2 : ℚ) ^ D - bStar).num.toNat - 1) /
            (n6.pBin6.den * S96 * 2 * ((2 : ℚ) ^ D - bStar).num.toNat) : ℕ) : ℚ) / (S64 : ℚ) := by
        have hmul : bLoUb * (2 ^ b : ℚ) * (n6.pBin6 * classLawExc D H k a 6 xLo bStar n6.meanRest) ≤
            ((bLoUbUp : ℚ) / (S64 : ℚ)) * (2 ^ b : ℚ) * (n6.pBin6 * (((xLo : ℚ) / ((2 : ℚ) ^ D - bStar)) * ((hb6 : ℚ) / (S96 : ℚ)))) := by
          have h1 := mul_le_mul_of_nonneg_left (hf6 : classLawExc D H k a 6 xLo bStar n6.meanRest ≤ _) hp6
          have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hbLoUbNN (by positivity : (0 : ℚ) ≤ (2 ^ b : ℚ)))
          have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbLoUbLe (by positivity : (0 : ℚ) ≤ (2 ^ b : ℚ)))
            (mul_nonneg hp6 (mul_nonneg (div_nonneg (Nat.cast_nonneg xLo) (le_of_lt hSb)) (by positivity : (0 : ℚ) ≤ (hb6 : ℚ) / (S96 : ℚ))))
          linarith only [h2, h3]
        have hdiv := div_le_div_of_nonneg_right hmul (by linarith only [huLoPos] : (0 : ℚ) ≤ 2 * ((xLo : ℚ) / (2 : ℚ) ^ D))
        have hcd := div_le_div_of_nonneg_right
          (div_le_cdiv_nat (bLoUbUp * 2 ^ b * n6.pBin6.num.toNat * hb6 * 2 ^ D * ((2 : ℚ) ^ D - bStar).den)
            (n6.pBin6.den * S96 * 2 * ((2 : ℚ) ^ D - bStar).num.toNat)
            (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos n6.pBin6.den_pos hS96pos) (by omega)) hsbNpos)) (le_of_lt hS64)
        have hp6D : (0 : ℚ) < (n6.pBin6.den : ℚ) := by exact_mod_cast n6.pBin6.den_pos
        have heq : ((bLoUbUp : ℚ) / (S64 : ℚ)) * (2 ^ b : ℚ) * (n6.pBin6 * (((xLo : ℚ) / ((2 : ℚ) ^ D - bStar)) * ((hb6 : ℚ) / (S96 : ℚ)))) /
              (2 * ((xLo : ℚ) / (2 : ℚ) ^ D)) =
            ((bLoUbUp * 2 ^ b * n6.pBin6.num.toNat * hb6 * 2 ^ D * ((2 : ℚ) ^ D - bStar).den : ℕ) : ℚ) /
              ((n6.pBin6.den * S96 * 2 * ((2 : ℚ) ^ D - bStar).num.toNat : ℕ) : ℚ) / (S64 : ℚ) := by
          conv_lhs => rw [← rat_nonneg_eq_div hp6, ← rat_nonneg_eq_div (le_of_lt hSb)]
          push_cast; field_simp
        rw [heq] at hdiv; exact le_trans hdiv hcd
      have ht7 : bLoUb * (2 ^ b : ℚ) * (n6.pBin7 * classLawExc D H k a 7 xLo bStar n6.meanRest) /
            (2 * ((xLo : ℚ) / (2 : ℚ) ^ D)) ≤
          (((bLoUbUp * 2 ^ b * n6.pBin7.num.toNat * hb7 * 2 ^ D * ((2 : ℚ) ^ D - bStar).den +
            n6.pBin7.den * S96 * 2 * ((2 : ℚ) ^ D - bStar).num.toNat - 1) /
            (n6.pBin7.den * S96 * 2 * ((2 : ℚ) ^ D - bStar).num.toNat) : ℕ) : ℚ) / (S64 : ℚ) := by
        have hmul : bLoUb * (2 ^ b : ℚ) * (n6.pBin7 * classLawExc D H k a 7 xLo bStar n6.meanRest) ≤
            ((bLoUbUp : ℚ) / (S64 : ℚ)) * (2 ^ b : ℚ) * (n6.pBin7 * (((xLo : ℚ) / ((2 : ℚ) ^ D - bStar)) * ((hb7 : ℚ) / (S96 : ℚ)))) := by
          have h1 := mul_le_mul_of_nonneg_left (hf7 : classLawExc D H k a 7 xLo bStar n6.meanRest ≤ _) hp7
          have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hbLoUbNN (by positivity : (0 : ℚ) ≤ (2 ^ b : ℚ)))
          have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbLoUbLe (by positivity : (0 : ℚ) ≤ (2 ^ b : ℚ)))
            (mul_nonneg hp7 (mul_nonneg (div_nonneg (Nat.cast_nonneg xLo) (le_of_lt hSb)) (by positivity : (0 : ℚ) ≤ (hb7 : ℚ) / (S96 : ℚ))))
          linarith only [h2, h3]
        have hdiv := div_le_div_of_nonneg_right hmul (by linarith only [huLoPos] : (0 : ℚ) ≤ 2 * ((xLo : ℚ) / (2 : ℚ) ^ D))
        have hcd := div_le_div_of_nonneg_right
          (div_le_cdiv_nat (bLoUbUp * 2 ^ b * n6.pBin7.num.toNat * hb7 * 2 ^ D * ((2 : ℚ) ^ D - bStar).den)
            (n6.pBin7.den * S96 * 2 * ((2 : ℚ) ^ D - bStar).num.toNat)
            (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos n6.pBin7.den_pos hS96pos) (by omega)) hsbNpos)) (le_of_lt hS64)
        have hp7D : (0 : ℚ) < (n6.pBin7.den : ℚ) := by exact_mod_cast n6.pBin7.den_pos
        have heq : ((bLoUbUp : ℚ) / (S64 : ℚ)) * (2 ^ b : ℚ) * (n6.pBin7 * (((xLo : ℚ) / ((2 : ℚ) ^ D - bStar)) * ((hb7 : ℚ) / (S96 : ℚ)))) /
              (2 * ((xLo : ℚ) / (2 : ℚ) ^ D)) =
            ((bLoUbUp * 2 ^ b * n6.pBin7.num.toNat * hb7 * 2 ^ D * ((2 : ℚ) ^ D - bStar).den : ℕ) : ℚ) /
              ((n6.pBin7.den * S96 * 2 * ((2 : ℚ) ^ D - bStar).num.toNat : ℕ) : ℚ) / (S64 : ℚ) := by
          conv_lhs => rw [← rat_nonneg_eq_div hp7, ← rat_nonneg_eq_div (le_of_lt hSb)]
          push_cast; field_simp
        rw [heq] at hdiv; exact le_trans hdiv hcd
      have ht8 := excN6_t8_le (b := b) (D := D) hxLo hbLoUbNN hbLoUbLe hp8 hpr8
      have hsplit : (bLoUb * (2 ^ b : ℚ) * (n6.pBin6 * classLawExc D H k a 6 xLo bStar n6.meanRest +
            n6.pBin7 * classLawExc D H k a 7 xLo bStar n6.meanRest) +
          (if bLoUb * (2 ^ b : ℚ) * n6.pBin8Ge ≤ ((xLo : ℚ) / (2 : ℚ) ^ D) * n6.price8Ge
           then bLoUb * (2 ^ b : ℚ) * n6.pBin8Ge else ((xLo : ℚ) / (2 : ℚ) ^ D) * n6.price8Ge) + binE) /
            (2 * ((xLo : ℚ) / (2 : ℚ) ^ D)) =
          bLoUb * (2 ^ b : ℚ) * (n6.pBin6 * classLawExc D H k a 6 xLo bStar n6.meanRest) / (2 * ((xLo : ℚ) / (2 : ℚ) ^ D)) +
          bLoUb * (2 ^ b : ℚ) * (n6.pBin7 * classLawExc D H k a 7 xLo bStar n6.meanRest) / (2 * ((xLo : ℚ) / (2 : ℚ) ^ D)) +
          (if bLoUb * (2 ^ b : ℚ) * n6.pBin8Ge ≤ ((xLo : ℚ) / (2 : ℚ) ^ D) * n6.price8Ge
           then bLoUb * (2 ^ b : ℚ) * n6.pBin8Ge else ((xLo : ℚ) / (2 : ℚ) ^ D) * n6.price8Ge) / (2 * ((xLo : ℚ) / (2 : ℚ) ^ D)) +
          binE / (2 * ((xLo : ℚ) / (2 : ℚ) ^ D)) := by ring
      rw [hsplit]
      have hsum : ∀ (a1 a2 a3 a4 : ℕ), ((a1 + a2 + a3 + a4 : ℕ) : ℚ) / (S64 : ℚ) =
          (a1 : ℚ) / (S64 : ℚ) + (a2 : ℚ) / (S64 : ℚ) + (a3 : ℚ) / (S64 : ℚ) + (a4 : ℚ) / (S64 : ℚ) := by
        intro a1 a2 a3 a4; push_cast; ring
      rw [hsum]
      exact add_le_add (add_le_add (add_le_add ht6 ht7) ht8) hbinELe

/-- Depth-2 `W30` Abel cell accumulator using precomputed literal `dcTreeN`. -/
def abelCellW30 (dcTreeN : BinTree (ℕ × ℕ × ℕ)) (dcLen nR cid pN64 : ℕ) :
    ℕ → ℕ → Bool → ℕ → W30 → List ℕ → Option (ℕ × W30)
  | prevR, prevKN, hasPrev, maxR, W, [] =>
      if hasPrev then some (maxR, addW30 W prevR (pN64 * prevKN)) else some (maxR, W)
  | prevR, prevKN, hasPrev, maxR, W, j :: rest =>
      if !(decide (j < dcLen)) then none
      else
        let (c, rIdx, kN) := dcTreeN.getD j (0, 0, 0)
        if !(decide (c = cid) && decide (rIdx < nR)) then none
        else if !hasPrev then
          abelCellW30 dcTreeN dcLen nR cid pN64 rIdx kN true (Nat.max maxR rIdx) W rest
        else if !(decide (prevR ≤ rIdx) && decide (kN ≤ prevKN)) then none
        else
          let WN := addW30 W prevR (pN64 * (prevKN - kN))
          abelCellW30 dcTreeN dcLen nR cid pN64 rIdx kN true (Nat.max maxR rIdx) WN rest

def buildAbelW30Go (dcTreeN : BinTree (ℕ × ℕ × ℕ)) (dcLen nR : ℕ) :
    ℕ → List ℕ → List (List ℕ) → ℕ → W30 → Option (ℕ × W30)
  | _, [], [], maxR, W => some (maxR, W)
  | cid, pN64 :: ps, chs :: rest, maxR, W =>
      match chs with
      | [] => buildAbelW30Go dcTreeN dcLen nR (cid + 1) ps rest maxR W
      | _ =>
        match abelCellW30 dcTreeN dcLen nR cid pN64 0 0 false maxR W chs with
        | none => none
        | some (maxRN, WN) => buildAbelW30Go dcTreeN dcLen nR (cid + 1) ps rest maxRN WN
  | _, _, _, _, _ => none

/-- Zero-skipping Abel dot product: skips `expLowNat` whenever `w == 0`! -/
def dotAbelGo (numMul denMul jDel : ℕ) : List ℕ → List (ℕ × ℕ) → ℕ
  | [], _ => 0
  | _, [] => 0
  | w :: ws, (rN, rD) :: rs =>
      let term :=
        if w == 0 then 0
        else
          let e := expLowNat S64 (numMul * rN) (denMul * rD) jDel
          if e ≤ S64 then 0 else w * (((e - S64) * S64) / e)
      term + dotAbelGo numMul denMul jDel ws rs

private theorem dotAbelGo_eq_dotNat (numMul denMul jDel : ℕ) :
    ∀ (ws : List ℕ) (rs : List (ℕ × ℕ)),
      dotAbelGo numMul denMul jDel ws rs =
      dotNat ws (rs.map fun (rN, rD) =>
        let e := expLowNat S64 (numMul * rN) (denMul * rD) jDel
        if e ≤ S64 then 0 else ((e - S64) * S64) / e)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | w :: ws, (rN, rD) :: rs => by
      simp only [dotAbelGo, List.map_cons, dotNat]
      rw [dotAbelGo_eq_dotNat numMul denMul jDel ws rs]
      by_cases hw : w = 0
      · subst hw; simp
      · simp [hw]

private theorem abelCellW30_spec {dcTree : BinTree (ℕ × ℕ × ℚ)} {dcTreeN : BinTree (ℕ × ℕ × ℕ)}
    {expTree : BinTree ℚ} {dcLen nR cid : ℕ} {efNs : List ℕ} {F : ℕ → ℚ}
    (hnR30 : nR ≤ 30) (hdcN : checkDcTreeN dcTree dcTreeN = true)
    (hElen : efNs.length = nR)
    (hFexp : ∀ r < nR, expTree.getD r 0 = F r)
    (hFnn : ∀ r < nR, 0 ≤ F r)
    (hEleF : ∀ r < nR, (efNs.getD r 0 : ℚ) / (S64 : ℚ) ≤ F r)
    (hFmono : ∀ r₁ r₂, r₁ ≤ r₂ → r₂ < nR → F r₁ ≤ F r₂)
    {p : ℚ} (hp : 0 ≤ p) :
    ∀ (prevR prevKN : ℕ) (hasPrev : Bool) (maxR : ℕ) (W W' : W30) (chs : List ℕ) (maxR' : ℕ),
      (hasPrev = true → prevR < nR) →
      abelCellW30 dcTreeN dcLen nR cid ((p.num.toNat * S64) / p.den) prevR prevKN hasPrev maxR W chs = some (maxR', W') →
      maxR ≤ maxR' ∧
      (∀ j ∈ chs, j < dcLen ∧ (dcTree.getD j (0, 0, 0)).1 = cid ∧
        (dcTree.getD j (0, 0, 0)).2.1 < nR ∧ (dcTree.getD j (0, 0, 0)).2.1 ≤ maxR') ∧
      (dotNat (w30ToList W') efNs : ℚ) / ((S128 : ℚ) * (S64 : ℚ)) ≤
        (dotNat (w30ToList W) efNs : ℚ) / ((S128 : ℚ) * (S64 : ℚ)) +
        (if hasPrev then p * ((prevKN : ℚ) / (S64 : ℚ)) * F prevR else 0) +
        p * staircaseValFast dcTree expTree (if hasPrev then F prevR else 0) chs
  | prevR, prevKN, hasPrev, maxR, W, W', [], maxR', hprevR, hok => by
      have hS64 : (0 : ℚ) < (S64 : ℚ) := by rw [S64_cast]; positivity
      have hS128 : (0 : ℚ) < (S128 : ℚ) := by rw [S128_cast]; positivity
      have hS128Eq : (S128 : ℚ) = (S64 : ℚ) * (S64 : ℚ) := by rw [S128_cast, S64_cast]; ring
      unfold abelCellW30 at hok
      cases hasPrev with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hok
          rcases hok with ⟨rfl, rfl⟩
          refine ⟨le_rfl, fun _ hj => by simp at hj, ?_⟩
          simp [staircaseValFast]
      | true =>
          simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hok
          rcases hok with ⟨rfl, rfl⟩
          have hrLt : prevR < nR := hprevR rfl
          refine ⟨le_rfl, fun _ hj => by simp at hj, ?_⟩
          simp only [staircaseValFast, mul_zero, add_zero, ↓reduceIte]
          rw [w30ToList_addW30 W prevR _ (by omega)]
          rw [dotNat_addAtNat (w30ToList W) efNs prevR _ (by rw [w30ToList_length]; omega) (by omega)]
          push_cast
          have hpLo := qToN64Lo_le_self hp
          have hEF := hEleF prevR hrLt
          have hF0 := hFnn prevR hrLt
          have hprod : (((p.num.toNat * S64) / p.den : ℕ) : ℚ) * (prevKN : ℚ) * (efNs.getD prevR 0 : ℚ) / ((S128 : ℚ) * (S64 : ℚ)) =
              (((p.num.toNat * S64) / p.den : ℕ) : ℚ) / (S64 : ℚ) * ((prevKN : ℚ) / (S64 : ℚ)) *
                ((efNs.getD prevR 0 : ℚ) / (S64 : ℚ)) := by
            rw [hS128Eq]; ring
          have hstep : (((p.num.toNat * S64) / p.den : ℕ) : ℚ) / (S64 : ℚ) * ((prevKN : ℚ) / (S64 : ℚ)) *
              ((efNs.getD prevR 0 : ℚ) / (S64 : ℚ)) ≤ p * ((prevKN : ℚ) / (S64 : ℚ)) * F prevR := by
            have h1 : (((p.num.toNat * S64) / p.den : ℕ) : ℚ) / (S64 : ℚ) * ((prevKN : ℚ) / (S64 : ℚ)) ≤
                p * ((prevKN : ℚ) / (S64 : ℚ)) := mul_le_mul_of_nonneg_right hpLo (by positivity)
            exact mul_le_mul h1 hEF (by positivity) (mul_nonneg hp (by positivity))
          rw [add_div, hprod]; linarith only [hstep]
  | prevR, prevKN, hasPrev, maxR, W, W', j :: rest, maxR', hprevR, hok => by
      have hS64 : (0 : ℚ) < (S64 : ℚ) := by rw [S64_cast]; positivity
      have hS128 : (0 : ℚ) < (S128 : ℚ) := by rw [S128_cast]; positivity
      have hS128Eq : (S128 : ℚ) = (S64 : ℚ) * (S64 : ℚ) := by rw [S128_cast, S64_cast]; ring
      unfold abelCellW30 at hok
      have ⟨hjLt, hok⟩ := ite_not_none_eq_some hok
      rw [decide_eq_true_eq] at hjLt
      dsimp only at hok
      have hget := checkDcTreeN_getD hdcN j
      dsimp only at hget
      rcases hget with ⟨hcEq, hrEq, hkNN, hkNLe⟩
      set tN := dcTreeN.getD j (0, 0, 0)
      set tQ := dcTree.getD j (0, 0, 0)
      have ⟨hcrOk, hok⟩ := ite_not_none_eq_some hok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcrOk
      rcases hcrOk with ⟨hcCid, hrLt⟩
      cases hasPrev with
      | false =>
          simp only [Bool.not_false, ↓reduceIte] at hok
          have ⟨hmaxLe, hRestMem, hDot⟩ :=
            abelCellW30_spec hnR30 hdcN hElen hFexp hFnn hEleF hFmono hp
              tN.2.1 tN.2.2 true (Nat.max maxR tN.2.1) W W' rest maxR' (fun _ => hrLt) hok
          refine ⟨le_trans (Nat.le_max_left maxR tN.2.1) hmaxLe, ?_, ?_⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hxm
            · exact ⟨hjLt, by rw [← hcEq, hcCid], by rw [← hrEq]; exact hrLt,
                by rw [← hrEq]; exact le_trans (Nat.le_max_right maxR tN.2.1) hmaxLe⟩
            · exact hRestMem x hxm
          · simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hDot ⊢
            unfold staircaseValFast; dsimp only
            rw [← hrEq, hFexp tN.2.1 hrLt]
            have hF0 := hFnn tN.2.1 hrLt
            simp only [hF0, ↓reduceIte, sub_zero]
            have hgain : p * ((tN.2.2 : ℚ) / (S64 : ℚ)) * F tN.2.1 ≤ p * (F tN.2.1 * tQ.2.2) := by
              have h1 := mul_le_mul_of_nonneg_left hkNLe hp
              have h2 := mul_le_mul_of_nonneg_right h1 hF0
              linarith only [h2]
            have hmulAdd : p * (F tN.2.1 * tQ.2.2 + staircaseValFast dcTree expTree (F tN.2.1) rest) =
                p * (F tN.2.1 * tQ.2.2) + p * staircaseValFast dcTree expTree (F tN.2.1) rest := by ring
            rw [hmulAdd]; linarith only [hDot, hgain]
      | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
          have ⟨hordOk, hok⟩ := ite_not_none_eq_some hok
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hordOk
          rcases hordOk with ⟨hprevLeR, hkNLePrev⟩
          have hprevLt : prevR < nR := hprevR rfl
          set WN := addW30 W prevR (((p.num.toNat * S64) / p.den) * (prevKN - tN.2.2))
          have ⟨hmaxLe, hRestMem, hDot⟩ :=
            abelCellW30_spec hnR30 hdcN hElen hFexp hFnn hEleF hFmono hp
              tN.2.1 tN.2.2 true (Nat.max maxR tN.2.1) WN W' rest maxR' (fun _ => hrLt) hok
          refine ⟨le_trans (Nat.le_max_left maxR tN.2.1) hmaxLe, ?_, ?_⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hxm
            · exact ⟨hjLt, by rw [← hcEq, hcCid], by rw [← hrEq]; exact hrLt,
                by rw [← hrEq]; exact le_trans (Nat.le_max_right maxR tN.2.1) hmaxLe⟩
            · exact hRestMem x hxm
          · simp only [↓reduceIte] at hDot ⊢
            have hWN : (dotNat (w30ToList WN) efNs : ℚ) / ((S128 : ℚ) * (S64 : ℚ)) ≤
                (dotNat (w30ToList W) efNs : ℚ) / ((S128 : ℚ) * (S64 : ℚ)) +
                p * (((prevKN - tN.2.2 : ℕ) : ℚ) / (S64 : ℚ)) * F prevR := by
              unfold WN
              rw [w30ToList_addW30 W prevR _ (by omega)]
              rw [dotNat_addAtNat (w30ToList W) efNs prevR _ (by rw [w30ToList_length]; omega) (by omega)]
              push_cast
              have hpLo := qToN64Lo_le_self hp
              have hEF := hEleF prevR hprevLt
              have hprod : (((p.num.toNat * S64) / p.den : ℕ) : ℚ) * ((prevKN - tN.2.2 : ℕ) : ℚ) * (efNs.getD prevR 0 : ℚ) / ((S128 : ℚ) * (S64 : ℚ)) =
                  (((p.num.toNat * S64) / p.den : ℕ) : ℚ) / (S64 : ℚ) * (((prevKN - tN.2.2 : ℕ) : ℚ) / (S64 : ℚ)) *
                    ((efNs.getD prevR 0 : ℚ) / (S64 : ℚ)) := by
                rw [hS128Eq]; ring
              have hstep : (((p.num.toNat * S64) / p.den : ℕ) : ℚ) / (S64 : ℚ) * (((prevKN - tN.2.2 : ℕ) : ℚ) / (S64 : ℚ)) *
                  ((efNs.getD prevR 0 : ℚ) / (S64 : ℚ)) ≤ p * (((prevKN - tN.2.2 : ℕ) : ℚ) / (S64 : ℚ)) * F prevR := by
                have h1 := mul_le_mul_of_nonneg_right hpLo (by positivity : 0 ≤ (((prevKN - tN.2.2 : ℕ) : ℚ) / (S64 : ℚ)))
                exact mul_le_mul h1 hEF (by positivity) (mul_nonneg hp (by positivity))
              rw [add_div, hprod]; linarith only [hstep]
            unfold staircaseValFast; dsimp only
            rw [← hrEq, hFexp tN.2.1 hrLt]
            have hFmono' := hFmono prevR tN.2.1 hprevLeR hrLt
            simp only [hFmono', ↓reduceIte]
            have hsubCast : (((prevKN - tN.2.2 : ℕ) : ℚ) / (S64 : ℚ)) =
                (prevKN : ℚ) / (S64 : ℚ) - (tN.2.2 : ℚ) / (S64 : ℚ) := by
              rw [Nat.cast_sub hkNLePrev]; ring
            have hdiffNN : 0 ≤ F tN.2.1 - F prevR := sub_nonneg.mpr hFmono'
            have hgain : p * ((tN.2.2 : ℚ) / (S64 : ℚ)) * (F tN.2.1 - F prevR) ≤
                p * ((F tN.2.1 - F prevR) * tQ.2.2) := by
              have h1 := mul_le_mul_of_nonneg_left hkNLe hp
              have h2 := mul_le_mul_of_nonneg_right h1 hdiffNN
              linarith only [h2]
            rw [hsubCast] at hWN
            have hident : p * ((prevKN : ℚ) / (S64 : ℚ) - (tN.2.2 : ℚ) / (S64 : ℚ)) * F prevR +
                p * ((tN.2.2 : ℚ) / (S64 : ℚ)) * F tN.2.1 =
                p * ((prevKN : ℚ) / (S64 : ℚ)) * F prevR +
                p * ((tN.2.2 : ℚ) / (S64 : ℚ)) * (F tN.2.1 - F prevR) := by ring
            have hmulAdd : p * ((F tN.2.1 - F prevR) * tQ.2.2 + staircaseValFast dcTree expTree (F tN.2.1) rest) =
                p * ((F tN.2.1 - F prevR) * tQ.2.2) + p * staircaseValFast dcTree expTree (F tN.2.1) rest := by ring
            rw [hmulAdd]; linarith only [hDot, hWN, hgain, hident]

private theorem buildAbelW30Go_spec {dcTree : BinTree (ℕ × ℕ × ℚ)} {dcTreeN : BinTree (ℕ × ℕ × ℕ)}
    {expTree : BinTree ℚ} {dcLen nR : ℕ} {efNs : List ℕ} {F : ℕ → ℚ}
    (hnR30 : nR ≤ 30) (hdcN : checkDcTreeN dcTree dcTreeN = true)
    (hElen : efNs.length = nR)
    (hFexp : ∀ r < nR, expTree.getD r 0 = F r)
    (hFnn : ∀ r < nR, 0 ≤ F r)
    (hEleF : ∀ r < nR, (efNs.getD r 0 : ℚ) / (S64 : ℚ) ≤ F r)
    (hFmono : ∀ r₁ r₂, r₁ ≤ r₂ → r₂ < nR → F r₁ ≤ F r₂) :
    ∀ (cid : ℕ) (ps : List ℚ) (chss : List (List ℕ)) (maxR : ℕ) (W W' : W30) (maxR' : ℕ),
      ps.all (fun p => decide (0 ≤ p)) = true →
      buildAbelW30Go dcTreeN dcLen nR cid (ps.map fun p => (p.num.toNat * S64) / p.den) chss maxR W = some (maxR', W') →
      chss.length = ps.length ∧
      maxR ≤ maxR' ∧
      (∀ i < ps.length, ∀ j ∈ chss.getD i [],
        j < dcLen ∧ (dcTree.getD j (0, 0, 0)).1 = cid + i ∧
        (dcTree.getD j (0, 0, 0)).2.1 < nR ∧ (dcTree.getD j (0, 0, 0)).2.1 ≤ maxR') ∧
      (dotNat (w30ToList W') efNs : ℚ) / ((S128 : ℚ) * (S64 : ℚ)) ≤
        (dotNat (w30ToList W) efNs : ℚ) / ((S128 : ℚ) * (S64 : ℚ)) +
        sumZipFast (fun p chs => p * staircaseValFast dcTree expTree 0 chs) ps chss
  | _, [], [], maxR, W, W', maxR', _, hok => by
      simp only [List.map_nil, buildAbelW30Go, Option.some.injEq, Prod.mk.injEq] at hok
      rcases hok with ⟨rfl, rfl⟩
      exact ⟨rfl, le_rfl, fun i hi => by simp at hi, by simp [sumZipFast]⟩
  | _, [], _ :: _, _, _, _, _, _, hok => by simp [buildAbelW30Go] at hok
  | _, _ :: _, [], _, _, _, _, _, hok => by simp [buildAbelW30Go] at hok
  | cid, p :: ps, chs :: rest, maxR, W, W', maxR', hpAll, hok => by
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hpAll
      rcases hpAll with ⟨hp, hpRest⟩
      simp only [List.map_cons, buildAbelW30Go] at hok
      cases chs with
      | nil =>
          dsimp only at hok
          have ⟨hLen, hMax, hMem, hDot⟩ :=
            buildAbelW30Go_spec hnR30 hdcN hElen hFexp hFnn hEleF hFmono (cid + 1) ps rest maxR W W' maxR' hpRest hok
          refine ⟨by simp [hLen], hMax, ?_, ?_⟩
          · intro i hi j hj
            cases i with
            | zero => simp at hj
            | succ i' =>
                have hi' : i' < ps.length := by simp only [List.length_cons] at hi; omega
                have h := hMem i' hi' j hj
                simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
          · simp only [sumZipFast, staircaseValFast, mul_zero, zero_add]; exact hDot
      | cons j0 rest0 =>
          dsimp only at hok
          cases ha : abelCellW30 dcTreeN dcLen nR cid ((p.num.toNat * S64) / p.den) 0 0 false maxR W (j0 :: rest0) with
          | none => rw [ha] at hok; simp at hok
          | some res =>
              rcases res with ⟨maxRN, WN⟩
              rw [ha] at hok; dsimp only at hok
              have ⟨hMax1, hMem1, hDot1⟩ :=
                abelCellW30_spec hnR30 hdcN hElen hFexp hFnn hEleF hFmono hp
                  0 0 false maxR W WN (j0 :: rest0) maxRN (fun h => by simp at h) ha
              simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hDot1
              have ⟨hLen2, hMax2, hMem2, hDot2⟩ :=
                buildAbelW30Go_spec hnR30 hdcN hElen hFexp hFnn hEleF hFmono (cid + 1) ps rest maxRN WN W' maxR' hpRest hok
              refine ⟨by simp [hLen2], le_trans hMax1 hMax2, ?_, ?_⟩
              · intro i hi j hj
                cases i with
                | zero =>
                    have ⟨h1, h2, h3, h4⟩ := hMem1 j hj
                    exact ⟨h1, by simpa using h2, h3, le_trans h4 hMax2⟩
                | succ i' =>
                    have hi' : i' < ps.length := by simp only [List.length_cons] at hi; omega
                    have h := hMem2 i' hi' j hj
                    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
              · simp only [sumZipFast]; linarith

structure IvCache3 where
  hasCands : Bool
  prevCands : List (List ℕ)
  prevMaxR : ℕ
  prevW : W30
  hasExc : Bool
  prevExcIdx : ℕ
  prevBStar : ℚ
  prevBsN : ℕ
  prevBsD : ℕ
  prevSbN : ℕ
  prevSbD : ℕ
  prevHPairs : List (ℕ × ℕ)
  prevAllLt : Bool
  prevSumPH : ℕ
  prevHBar6N96 : ℕ
  prevHBar7N96 : ℕ

private def IvCache3Valid (D H k a : ℕ) (envE envD : PoisEnvCert) (exactN6 : Option ExactN6Cert)
    (aux : UnifiedFastAux) (pre : IvPrecomp) (ca : IvCache3) : Prop :=
  (ca.hasCands = true →
    buildAbelW30Go pre.dcTreeN aux.dcLen aux.rGrid.length 0
      (envD.cellPLo.map fun p => (p.num.toNat * S64) / p.den)
      ca.prevCands 0 zW30 = some (ca.prevMaxR, ca.prevW)) ∧
  (ca.hasExc = true →
    let S : ℚ := (2 : ℚ) ^ D
    let bs := (aux.excVals.getD ca.prevExcIdx (0, [])).1
    let hs := (aux.excVals.getD ca.prevExcIdx (0, [])).2
    let sb := S - bs
    ca.prevBStar = bs ∧ ca.prevBsN = bs.num.toNat ∧ ca.prevBsD = bs.den ∧
    ca.prevSbN = sb.num.toNat ∧ ca.prevSbD = sb.den ∧
    ca.prevHPairs = (hs.map fun h => (h.num.toNat, h.den)) ∧
    ca.prevAllLt = (hs.all fun h => decide (0 ≤ h) && decide (h < sb)) ∧
    ca.prevSumPH = sumPHNat envE.cellP hs ∧
    ca.prevHBar6N96 = exactN6HBarN96 (mkPrecomp0 D H k a) 2 bs exactN6 ∧
    ca.prevHBar7N96 = exactN6HBarN96 (mkPrecomp0 D H k a) 3 bs exactN6)

def fetchExcCache3 (p0 : Precomp0) (envE : PoisEnvCert) (exactN6 : Option ExactN6Cert)
    (aux : UnifiedFastAux) (S : ℚ) (excIdx : ℕ) (ca : IvCache3) : IvCache3 :=
  if ca.hasExc && ca.prevExcIdx == excIdx then ca
  else
    let (bs, hs) := aux.excVals.getD excIdx (0, [])
    let sb := S - bs
    let sbn := sb.num.toNat; let sbd := sb.den
    let allLt := hs.all (fun h => decide (0 ≤ h) && decide (h < sb))
    let sPH := sumPHNat envE.cellP hs
    let hPairs := hs.map fun h => (h.num.toNat, h.den)
    let (hb6, hb7) :=
      match exactN6 with
      | none => (0, 0)
      | some n6 =>
          let cl6 := p0.cl.getD 2 ⟨[], 0, 0, 1, [], 0, 0⟩
          let cl7 := p0.cl.getD 3 ⟨[], 0, 0, 1, [], 0, 0⟩
          let q6 := (classLawExcLinGo p0.scDen bs n6.meanRest cl6.states + cl6.rem * classLawHNat p0.scDen bs n6.meanRest cl6.yT + cl6.den - 1) / cl6.den
          let q7 := (classLawExcLinGo p0.scDen bs n6.meanRest cl7.states + cl7.rem * classLawHNat p0.scDen bs n6.meanRest cl7.yT + cl7.den - 1) / cl7.den
          (q6, q7)
    { ca with
      hasExc := true, prevExcIdx := excIdx, prevBStar := bs, prevBsN := bs.num.toNat, prevBsD := bs.den,
      prevSbN := sbn, prevSbD := sbd, prevHPairs := hPairs, prevAllLt := allLt,
      prevSumPH := sPH, prevHBar6N96 := hb6, prevHBar7N96 := hb7 }

private theorem fetchExcCache3_spec {D H k a : ℕ} {envE envD : PoisEnvCert}
    {exactN6 : Option ExactN6Cert} {aux : UnifiedFastAux} {pre : IvPrecomp} {excIdx : ℕ} {ca : IvCache3}
    (hca : IvCache3Valid D H k a envE envD exactN6 aux pre ca) :
    let ca1 := fetchExcCache3 (mkPrecomp0 D H k a) envE exactN6 aux ((2 : ℚ) ^ D) excIdx ca
    let bs := (aux.excVals.getD excIdx (0, [])).1
    let hs := (aux.excVals.getD excIdx (0, [])).2
    let sb := (2 : ℚ) ^ D - bs
    ca1.prevBStar = bs ∧ ca1.prevBsN = bs.num.toNat ∧ ca1.prevBsD = bs.den ∧
    ca1.prevSbN = sb.num.toNat ∧ ca1.prevSbD = sb.den ∧
    ca1.prevHPairs = (hs.map fun h => (h.num.toNat, h.den)) ∧
    ca1.prevAllLt = (hs.all fun h => decide (0 ≤ h) && decide (h < sb)) ∧
    ca1.prevSumPH = sumPHNat envE.cellP hs ∧
    ca1.prevHBar6N96 = exactN6HBarN96 (mkPrecomp0 D H k a) 2 bs exactN6 ∧
    ca1.prevHBar7N96 = exactN6HBarN96 (mkPrecomp0 D H k a) 3 bs exactN6 ∧
    IvCache3Valid D H k a envE envD exactN6 aux pre ca1 := by
  unfold fetchExcCache3
  by_cases hh : (ca.hasExc && (ca.prevExcIdx == excIdx)) = true
  · simp only [hh, ↓reduceIte]
    simp only [Bool.and_eq_true, beq_iff_eq] at hh
    rcases hh with ⟨hHas, hEq⟩
    have hV := hca.2 hHas
    subst hEq
    exact ⟨hV.1, hV.2.1, hV.2.2.1, hV.2.2.2.1, hV.2.2.2.2.1, hV.2.2.2.2.2.1,
      hV.2.2.2.2.2.2.1, hV.2.2.2.2.2.2.2.1, hV.2.2.2.2.2.2.2.2.1, hV.2.2.2.2.2.2.2.2.2, hca⟩
  · dsimp only
    rw [ite_eq_right (fun h => absurd h hh)]
    cases hget : aux.excVals.getD excIdx (0, []) with
    | mk bs0 hs0 =>
        dsimp only
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ⟨hca.1, fun _ => ?_⟩⟩
        · cases exactN6 <;> rfl
        · cases exactN6 <;> rfl
        · dsimp only; rw [hget]
          refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
          · cases exactN6 <;> rfl
          · cases exactN6 <;> rfl

def fetchCandsCache3 (pre : IvPrecomp) (dcLen nR : ℕ)
    (candChoices : List (List ℕ)) (ca1 : IvCache3) : Option (ℕ × W30 × IvCache3) :=
  if ca1.hasCands && ca1.prevCands == candChoices then
    some (ca1.prevMaxR, ca1.prevW, ca1)
  else
    match buildAbelW30Go pre.dcTreeN dcLen nR 0 pre.cellPLoN64 candChoices 0 zW30 with
    | none => none
    | some (mR, W) =>
        some (mR, W, { ca1 with hasCands := true, prevCands := candChoices, prevMaxR := mR, prevW := W })

private theorem fetchCandsCache3_spec {D H k a : ℕ} {envE envD : PoisEnvCert}
    {exactN6 : Option ExactN6Cert} {aux : UnifiedFastAux} {pre : IvPrecomp}
    {candChoices : List (List ℕ)} {ca1 ca2 : IvCache3} {mR : ℕ} {W : W30}
    (hpLoEq : (envD.cellPLo.map fun p => (p.num.toNat * S64) / p.den) = pre.cellPLoN64)
    (hca1 : IvCache3Valid D H k a envE envD exactN6 aux pre ca1)
    (h : fetchCandsCache3 pre aux.dcLen aux.rGrid.length candChoices ca1 = some (mR, W, ca2)) :
    buildAbelW30Go pre.dcTreeN aux.dcLen aux.rGrid.length 0
      (envD.cellPLo.map fun p => (p.num.toNat * S64) / p.den)
      candChoices 0 zW30 = some (mR, W) ∧
    IvCache3Valid D H k a envE envD exactN6 aux pre ca2 := by
  unfold fetchCandsCache3 at h
  by_cases hh : (ca1.hasCands && (ca1.prevCands == candChoices)) = true
  · simp only [hh, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hh
    exact ⟨hh.2 ▸ hca1.1 hh.1, hca1⟩
  · simp only [hh, Bool.false_eq_true, ↓reduceIte] at h
    rw [← hpLoEq] at h
    cases hb : buildAbelW30Go pre.dcTreeN aux.dcLen aux.rGrid.length 0
        (envD.cellPLo.map fun p => (p.num.toNat * S64) / p.den) candChoices 0 zW30 with
    | none => rw [hb] at h; simp at h
    | some res =>
        rcases res with ⟨mR', W'⟩
        rw [hb] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨rfl, ⟨fun _ => hb, hca1.2⟩⟩

def checkIvFast3Bellman (_D v _H b _k N : ℕ) (p0 : Precomp0)
    (_envE _envD : PoisEnvCert) (exactN6 : Option ExactN6Cert) (aux : UnifiedFastAux) (pre : IvPrecomp)
    (S_nat Mscan nR c1Up64 : ℕ)
    (oneSubTailELo64 oneSubTailDLo64 oneSubTailDUp64 tailDUp64 : ℕ)
    (restProbEN restProbED restPEN restPED : ℕ)
    (iv : IntervalCert) (lmaxHi binE_div2uLo SbinEUp binEUp binDUp : ℕ)
    (bsN bsD sbN sbD : ℕ) (hPairs : List (ℕ × ℕ))
    (bLoUbUp lossUp excRest_div2uLo excRatLinUp meanPMulUp bHiUp bHiLo gNewUp price2Up targetLo : ℕ)
    (ca1 : IvCache3) : Option IvCache3 :=
  let wMinUpN := expUpN S64 S64m1 (2 * iv.xHi) (S_nat - iv.xHi - 1) 10
  let wMinLo := S128 / wMinUpN
  let ccNum := iv.xHi * (v + 1)
  let ccDen := S_nat - (v + 1)
  if !(decide (v + 1 < S_nat) && decide (ccNum < 16 * ccDen)) then none
  else
    let ccUpN := expUpN S64 S64m1 ccNum ccDen 10
    let ccLo := S128 / ccUpN
    let pfLo := ((S_nat - iv.xHi - 1) * S64) / (S_nat - iv.xHi)
    let (nearThr, nearCells) := aux.nearSums.getD iv.nearIdx (0, 0)
    let (p1ThrRaw, p1Cells) := aux.p1Sums.getD iv.p1Idx (0, 0)
    let useTabs := decide (iv.nearIdx < aux.nearSums.length) && decide (iv.p1Idx < aux.p1Sums.length) &&
      decide (nearThr = p1ThrRaw)
    let p1ThrUp := if useTabs then rUp64 p1ThrRaw else 0
    let p1HingeUp := if useTabs then divUp64 (rUp64 nearCells + (restPEN * S64 + restPED - 1) / restPED) oneSubTailELo64 + SbinEUp else meanPMulUp
    let p1ProbUp := if useTabs then divUp64 (rUp64 p1Cells + (restProbEN * S64 + restProbED - 1) / restProbED) oneSubTailELo64 + binEUp else S64
    let uHiUp := (iv.xHi * S64 + S_nat - 1) / S_nat
    let uHi_p1Thr := (iv.xHi * p1ThrUp + S_nat - 1) / S_nat
    let covAQUp := ((N * S64 + 2 ^ b - 1) / 2 ^ b) + ((iv.xHi + (Mscan - 1) * lmaxHi) * S64 + S_nat - 1) / S_nat
    let l1QUp := covAQUp + mulUp64 uHiUp c1Up64
    let dcapUp := (bHiUp + 1560) / 1561
    let rCapUp := rUp64 iv.rCap
    let sCapUp := mulUp64 rCapUp bHiUp
    let wpfLo := (wMinLo * pfLo) / S64
    let lhs34 := covAQUp + mulUp64 uHiUp (c1Up64 + 3 * S64) + sCapUp + 2 * dcapUp
    let okPre :=
      decide (2 ≤ iv.xLo) && decide (0 < iv.bHi) && decide (0 ≤ iv.rCap) && decide (iv.rCap ≤ 1) &&
      decide (0 ≤ p1ThrRaw) && decide (3 * uHiUp ≤ S64) && decide (uHi_p1Thr ≤ S64) &&
      decide ((sCapUp + 3 * dcapUp) * 2 * S_nat * S128 ≤ (S_nat - 1) * pfLo * bHiLo * S64) &&
      decide ((sCapUp + 3 * dcapUp) * S128 ≤ pfLo * ccLo * bHiLo) &&
      decide (lhs34 * S64 ≤ wpfLo * bHiLo) &&
      decide (lhs34 * S64 ≤ wpfLo * (S64 - 3 * uHiUp)) &&
      decide ((l1QUp + uHi_p1Thr) * S64 ≤ wpfLo * bHiLo) &&
      decide ((l1QUp + uHi_p1Thr) * S64 ≤ wpfLo * (S64 - uHi_p1Thr))
    if !okPre then none
    else
      match fetchCandsCache3 pre aux.dcLen nR iv.candChoices ca1 with
      | none => none
      | some (mR, W, ca2) =>
          if !(decide (mR < nR) && decide (aux.rGrid.getD mR 0 ≤ iv.rCap)) then none
          else
            let dotVal := dotAbelGo ((iv.xHi - 1) * 1561) S_nat iv.jDel (w30ToList W) pre.rGridPairs
            let dlbPosLo := ((iv.xLo - 1) * S_nat * bHiLo * dotVal) / (iv.xLo * 2 * (iv.xHi - 1) * 1561 * S128 * S64)
            let dcapRatHiUp := Nat.min ((dcapUp * S_nat + 2 * iv.xLo - 1) / (2 * iv.xLo)) ((sCapUp + 1) / 2)
            let penUp := if iv.useMulDelta then mulUp64 dcapRatHiUp (divUp64 tailDUp64 oneSubTailDLo64 + binDUp)
                         else mulUp64 dcapRatHiUp (tailDUp64 + binDUp)
            let dlbBaseLo := if iv.useMulDelta then divLo64 dlbPosLo oneSubTailDUp64 else dlbPosLo
            if !(decide (penUp ≤ dlbBaseLo)) then none
            else
              let dlbLo := dlbBaseLo - penUp
              let uHi_p1Hinge := (iv.xHi * p1HingeUp + S_nat - 1) / S_nat
              let hRatUp := (uHi_p1Hinge + mulUp64 (l1QUp + uHi_p1Thr) p1ProbUp + 1) / 2
              let cADivUUp := (covAQUp + 1) / 2 + (mulUp64 uHiUp c1Up64 + 5) / 6
              let covCellsLinUp := (cADivUUp * iv.xHi * pre.covSumPMN + S_nat * S128 - 1) / (S_nat * S128) +
                (iv.xHi * iv.xHi * pre.covSumPM2VN + 6 * S_nat * S_nat * S64 - 1) / (6 * S_nat * S_nat * S64)
              let covRatLinUp := (divUp64 (covCellsLinUp + (restProbEN * S64 + restProbED - 1) / restProbED) oneSubTailELo64 + binEUp + 1) / 2
              let nearDropUp := (4294967296 * (sCapUp + 3 * dcapUp) + 2 * S_nat - 1) / (2 * S_nat)
              let rhs := targetLo + dlbLo
              let baseOther := lossUp + hRatUp + gNewUp + price2Up + nearDropUp
              if decide (baseOther + excRatLinUp + covRatLinUp ≤ rhs) then some ca2
              else
                let cAN := (cADivUUp * iv.xHi + S_nat - 1) / S_nat
                let cBN := (iv.xHi * iv.xHi * S64 + 6 * S_nat * S_nat - 1) / (6 * S_nat * S_nat)
                let ccTight := (covCellsPureNat cAN cBN pre.covTriples + S128 - 1) / S128
                let covRatTightUp := (divUp64 (ccTight + (restProbEN * S64 + restProbED - 1) / restProbED) oneSubTailELo64 + binEUp + 1) / 2
                if decide (baseOther + excRatLinUp + covRatTightUp ≤ rhs) then some ca2
                else
                  let ecTightN := excCellsPureNat12 iv.xLo sbN sbD pre.cellPEN64 hPairs
                  let ecTight_div2uLo := (ecTightN * S_nat + S96 * 2 * iv.xLo - 1) / (S96 * 2 * iv.xLo)
                  let en6Tight := excN6ValTightN64 b p0 S_nat iv.xLo bsN bsD sbN sbD bLoUbUp binE_div2uLo exactN6
                  let excRatTightUp := divUp64 (mulUp64 bLoUbUp ecTight_div2uLo + excRest_div2uLo) oneSubTailELo64 + binE_div2uLo + en6Tight
                  if decide (baseOther + excRatTightUp + covRatTightUp ≤ rhs) then some ca2 else none

def checkIvFast3StepTail (D v H b k N : ℕ) (p0 : Precomp0)
    (envE envD : PoisEnvCert) (exactN6 : Option ExactN6Cert) (aux : UnifiedFastAux) (pre : IvPrecomp)
    (S_nat Mscan nR c1Up64 : ℕ)
    (oneSubTailELo64 oneSubTailDLo64 oneSubTailDUp64 tailDUp64 : ℕ)
    (restProbEN restProbED restPEN restPED : ℕ)
    (iv : IntervalCert) (lmaxHi binE_div2uLo SbinEUp binEUp binDUp : ℕ)
    (bsN bsD sbN sbD : ℕ) (hPairs : List (ℕ × ℕ))
    (bLoUbUp lossUp excRest_div2uLo excRatLinUp meanPMulUp bHiUp bHiLo gNewUp price2Up targetLo : ℕ)
    (ca1 : IvCache3) : Option IvCache3 :=
  if !iv.useBellman then
    if decide (lossUp + excRatLinUp + gNewUp ≤ targetLo) then some ca1
    else
      let ecTightN := excCellsPureNat12 iv.xLo sbN sbD pre.cellPEN64 hPairs
      let ecTight_div2uLo := (ecTightN * S_nat + S96 * 2 * iv.xLo - 1) / (S96 * 2 * iv.xLo)
      let en6Tight := excN6ValTightN64 b p0 S_nat iv.xLo bsN bsD sbN sbD bLoUbUp binE_div2uLo exactN6
      let excRatTightUp := divUp64 (mulUp64 bLoUbUp ecTight_div2uLo + excRest_div2uLo) oneSubTailELo64 + binE_div2uLo + en6Tight
      if decide (lossUp + excRatTightUp + gNewUp ≤ targetLo) then some ca1 else none
  else
    checkIvFast3Bellman D v H b k N p0 envE envD exactN6 aux pre
      S_nat Mscan nR c1Up64 oneSubTailELo64 oneSubTailDLo64 oneSubTailDUp64 tailDUp64
      restProbEN restProbED restPEN restPED
      iv lmaxHi binE_div2uLo SbinEUp binEUp binDUp bsN bsD sbN sbD hPairs
      bLoUbUp lossUp excRest_div2uLo excRatLinUp meanPMulUp bHiUp bHiLo gNewUp price2Up targetLo ca1

def checkIvFast3StepBounds (D v H b k N : ℕ) (p0 : Precomp0)
    (envE envD : PoisEnvCert) (exactN6 : Option ExactN6Cert) (aux : UnifiedFastAux) (pre : IvPrecomp)
    (S_nat Mscan nR c1Up64 : ℕ)
    (oneSubTailELo64 oneSubTailDLo64 oneSubTailDUp64 tailDUp64 : ℕ)
    (restProbEN restProbED restPEN restPED meanPTotEUp64 : ℕ)
    (iv : IntervalCert) (lmaxHi denHiN binE_div2uLo SbinEUp binEUp binDUp : ℕ)
    (bsN bsD sbN sbD : ℕ) (hPairs : List (ℕ × ℕ)) (sumPH hb6 hb7 : ℕ)
    (ca1 : IvCache3) : Option IvCache3 :=
  let bLoN := iv.bLo.num.toNat; let bLoD := iv.bLo.den
  let bHiN := iv.bHi.num.toNat; let bHiD := iv.bHi.den
  let expLoU := expLowNat S64 iv.xLo S_nat 16
  let bLoUbUp := ((S_nat - iv.xLo) * S128 + S_nat * expLoU - 1) / (S_nat * expLoU)
  let lossUp := if bLoD ≤ bLoN then 0 else ((bLoD - bLoN) * S_nat * S64 + bLoD * 2 * iv.xLo - 1) / (bLoD * 2 * iv.xLo)
  let er1 := (bLoUbUp * restProbEN * S_nat + restProbED * 2 * iv.xLo - 1) / (restProbED * 2 * iv.xLo)
  let er2 := (restPEN * S64 + 2 * restPED - 1) / (2 * restPED)
  let excRest_div2uLo := Nat.min er1 er2
  let excCellsLin_div2uLo := (S_nat * sumPH * sbD + 2 * 4294967296 * sbN - 1) / (2 * 4294967296 * sbN)
  let en6Lin := excN6ValLinN64 b S_nat iv.xLo sbN sbD bLoUbUp binE_div2uLo hb6 hb7 exactN6
  let excRatLinUp := divUp64 (mulUp64 bLoUbUp excCellsLin_div2uLo + excRest_div2uLo) oneSubTailELo64 + binE_div2uLo + en6Lin
  let meanPMulUp := divUp64 meanPTotEUp64 oneSubTailELo64 + SbinEUp
  let lwHi_S64 := ((2 * Mscan - 1) * S_nat * S64 + Mscan * denHiN - 1) / (Mscan * denHiN)
  let bHiUp := (bHiN * S64 + bHiD - 1) / bHiD
  let bHiLo := (bHiN * S64) / bHiD
  let gFacUp := if iv.useBellman then S64 + ((k + 1) * bHiUp + 1560) / 1561 else S64
  let gNewUp := (lwHi_S64 * meanPMulUp * gFacUp + 2 * S_nat * S128 - 1) / (2 * S_nat * S128)
  let price2Up := (iv.xHi * lwHi_S64 * meanPMulUp + 2 * S_nat * S_nat * S64 - 1) / (2 * S_nat * S_nat * S64)
  let targetLo := (1099511627775 * (iv.xHi + 1) * S64) / (1099511627776 * iv.xHi)
  checkIvFast3StepTail D v H b k N p0 envE envD exactN6 aux pre
    S_nat Mscan nR c1Up64 oneSubTailELo64 oneSubTailDLo64 oneSubTailDUp64 tailDUp64
    restProbEN restProbED restPEN restPED
    iv lmaxHi binE_div2uLo SbinEUp binEUp binDUp bsN bsD sbN sbD hPairs
    bLoUbUp lossUp excRest_div2uLo excRatLinUp meanPMulUp bHiUp bHiLo gNewUp price2Up targetLo ca1

def checkIvFast3StepAfterExc (D v H b k N : ℕ) (p0 : Precomp0)
    (envE envD : PoisEnvCert) (exactN6 : Option ExactN6Cert) (aux : UnifiedFastAux) (pre : IvPrecomp)
    (S : ℚ) (S_nat Mscan nR c1Up64 : ℕ)
    (oneSubTailELo64 oneSubTailDLo64 oneSubTailDUp64 tailDUp64 : ℕ)
    (restProbEN restProbED restPEN restPED meanPTotEUp64 : ℕ)
    (iv : IntervalCert) (lmaxHi denHiN binE_div2uLo SbinEUp binEUp binDUp : ℕ)
    (bStar : ℚ) (bsN bsD sbN sbD : ℕ) (hPairs : List (ℕ × ℕ)) (allLt : Bool) (sumPH hb6 hb7 : ℕ)
    (ca1 : IvCache3) : Option IvCache3 :=
  if !(allLt && decide (0 ≤ bStar) && decide (bStar < S) &&
       okExactN6Fast p0 bStar S exactN6) then none
  else
    let cNum := S_nat * bsN * sbD
    let cDen := sbN * bsD
    if !(decide (cDen ≤ cNum)) then none
    else
      let csN := cNum - cDen
      if !(decide (iv.xLo * csN < 16 * S_nat * cDen)) then none
      else
        let okCStar :=
          decide (csN ≤ cDen) ||
          (let eC := expUpN S64 S64m1 (iv.xLo * csN) (S_nat * cDen) 14
           decide ((S_nat - iv.xLo) * eC ≤ S_nat * S64))
        let bLoN := iv.bLo.num.toNat; let bLoD := iv.bLo.den
        let bHiN := iv.bHi.num.toNat; let bHiD := iv.bHi.den
        let okBLo :=
          decide (0 ≤ iv.bLo) &&
          (decide (bLoN * S_nat * S_nat ≤ bLoD * (S_nat - iv.xLo) * (S_nat - iv.xLo)) ||
           (decide (iv.xLo < 16 * (S_nat - 1)) &&
            decide (bLoN * expUpN S64 S64m1 iv.xLo (S_nat - 1) 14 * S_nat ≤ bLoD * (S_nat - iv.xLo) * S64)))
        let okBHi :=
          decide (0 ≤ iv.bHi) &&
          (decide (bHiN * S_nat * S_nat * S_nat ≤ bHiD * (S_nat - 1) * (S_nat - iv.xHi) * (S_nat - iv.xHi)) ||
           (decide (iv.xHi < 16 * (S_nat - 1)) &&
            decide (bHiN * expUpN S64 S64m1 iv.xHi (S_nat - 1) 14 * S_nat * S_nat ≤ bHiD * (S_nat - 1) * (S_nat - iv.xHi) * S64)))
        if !(okCStar && okBLo && okBHi && decide (2 * iv.xHi < 16 * (S_nat - iv.xHi - 1))) then none
        else
          checkIvFast3StepBounds D v H b k N p0 envE envD exactN6 aux pre
            S_nat Mscan nR c1Up64 oneSubTailELo64 oneSubTailDLo64 oneSubTailDUp64 tailDUp64
            restProbEN restProbED restPEN restPED meanPTotEUp64
            iv lmaxHi denHiN binE_div2uLo SbinEUp binEUp binDUp bsN bsD sbN sbD hPairs sumPH hb6 hb7 ca1

def checkIvFast3Step (D v H b k N : ℕ) (p0 : Precomp0)
    (envE envD : PoisEnvCert) (exactN6 : Option ExactN6Cert) (aux : UnifiedFastAux) (pre : IvPrecomp)
    (S : ℚ) (S_nat Mscan nR c1Up64 : ℕ)
    (oneSubTailELo64 oneSubTailDLo64 oneSubTailDUp64 tailDUp64 : ℕ)
    (restProbEN restProbED restPEN restPED meanPTotEUp64 : ℕ)
    (iv : IntervalCert) (ca : IvCache3) : Option IvCache3 :=
  let lmaxHi := lmaxB H b iv.xHi
  if !(decide (1 ≤ iv.xLo) && decide (iv.xLo ≤ iv.xHi) && decide (2 * iv.xHi < S_nat) &&
       decide (iv.xHi + 2 ^ 32 + (Mscan - 1) * lmaxHi + (2 * Mscan - 1) ≤ S_nat) &&
       decide (iv.excIdx < aux.excVals.length)) then none
  else
    let denHiN := S_nat - (iv.xHi + 2 ^ 32 + (Mscan - 1) * lmaxHi)
    let rTilt : ℕ := binTilt D iv.xHi
    let rTiltNum := (rTilt - 1) * iv.xHi * (2 * Mscan - 1)
    let rTiltDen := Mscan * denHiN
    if !(decide (0 < Mscan) && decide (rTiltNum < 4096 * rTiltDen)) then none
    else
      let expTiltN := expUpN12 rTiltNum rTiltDen
      let rPowE := rTilt ^ (envE.kMax + 1)
      let rPowD := rTilt ^ (envD.kMax + 1)
      let binE_div2uLo := (expTiltN * S_nat + rPowE * 2 * iv.xLo - 1) / (rPowE * 2 * iv.xLo)
      let SbinEUp := (expTiltN * S_nat + rPowE - 1) / rPowE
      let binEUp := (expTiltN + rPowE - 1) / rPowE
      let binDUp := (expTiltN + rPowD - 1) / rPowD
      let ca1 := fetchExcCache3 p0 envE exactN6 aux S iv.excIdx ca
      checkIvFast3StepAfterExc D v H b k N p0 envE envD exactN6 aux pre S S_nat Mscan nR c1Up64
        oneSubTailELo64 oneSubTailDLo64 oneSubTailDUp64 tailDUp64 restProbEN restProbED restPEN restPED meanPTotEUp64
        iv lmaxHi denHiN binE_div2uLo SbinEUp binEUp binDUp
        ca1.prevBStar ca1.prevBsN ca1.prevBsD ca1.prevSbN ca1.prevSbD ca1.prevHPairs ca1.prevAllLt
        ca1.prevSumPH ca1.prevHBar6N96 ca1.prevHBar7N96 ca1

def checkIntervalsFast3Go (D v H b k N : ℕ) (p0 : Precomp0)
    (envE envD : PoisEnvCert) (exactN6 : Option ExactN6Cert) (aux : UnifiedFastAux) (pre : IvPrecomp)
    (S : ℚ) (S_nat Mscan nR c1Up64 : ℕ)
    (oneSubTailELo64 oneSubTailDLo64 oneSubTailDUp64 tailDUp64 : ℕ)
    (restProbEN restProbED restPEN restPED meanPTotEUp64 : ℕ) :
    List IntervalCert → IvCache3 → Bool
  | [], _ => true
  | iv :: rest, ca =>
      match checkIvFast3Step D v H b k N p0 envE envD exactN6 aux pre S S_nat Mscan nR c1Up64
          oneSubTailELo64 oneSubTailDLo64 oneSubTailDUp64 tailDUp64 restProbEN restProbED restPEN restPED meanPTotEUp64 iv ca with
      | none => false
      | some ca' =>
          checkIntervalsFast3Go D v H b k N p0 envE envD exactN6 aux pre S S_nat Mscan nR c1Up64
            oneSubTailELo64 oneSubTailDLo64 oneSubTailDUp64 tailDUp64 restProbEN restProbED restPEN restPED meanPTotEUp64 rest ca'

def checkIntervalsFast3 (D v H b k N : ℕ) (p0 : Precomp0)
    (envE envD : PoisEnvCert) (exactN6 : Option ExactN6Cert) (aux : UnifiedFastAux) (pre : IvPrecomp)
    (ivs : List IntervalCert) : Bool :=
  let S_nat : ℕ := 2 ^ D
  let S : ℚ := (S_nat : ℚ)
  let Mscan := scanMb H b
  let nR := aux.rGrid.length
  let c1Up64 := ((2 * 2 ^ (H - b) - 1) * S64 + 2 ^ (H - b) - 1) / 2 ^ (H - b)
  let oneSubTailELo64 := rLo64 (1 - envE.tail)
  let oneSubTailDLo64 := rLo64 (1 - envD.tail)
  let oneSubTailDUp64 := rUp64 (1 - envD.tail)
  let tailDUp64 := rUp64 envD.tail
  let restProbEN := envE.restProb.num.toNat; let restProbED := envE.restProb.den
  let restPEN := envE.restP.num.toNat; let restPED := envE.restP.den
  let meanPTotEUp64 := rUp64 envE.meanPTot
  checkIntervalsFast3Go D v H b k N p0 envE envD exactN6 aux pre S S_nat Mscan nR c1Up64
    oneSubTailELo64 oneSubTailDLo64 oneSubTailDUp64 tailDUp64 restProbEN restProbED restPEN restPED meanPTotEUp64 ivs
    ⟨false, [], 0, zW30, false, 0, 0, 0, 1, 0, 1, [], false, 0, 0, 0⟩

private theorem bellman_pre6_sound {D : ℕ}
    {sCapUp dcapUp pfLo ccLo wpfLo bHiLo lhs34 l1QUp uHi_p1Thr uHiUp : ℕ}
    {sCap dcap pfLoExact ccLoExact wMinLoExact bHi lhs34Exact l1Q uHi p1Thr0 : ℚ}
    (hSDnat : 0 < 2 ^ D) (hpfLoNN : 0 ≤ pfLoExact) (hccNN : 0 ≤ ccLoExact) (hwMinNN : 0 ≤ wMinLoExact)
    (hsCapUp : sCap ≤ (sCapUp : ℚ) / (S64 : ℚ))
    (hdcapUp : dcap ≤ (dcapUp : ℚ) / (S64 : ℚ))
    (hpfLoLe : (pfLo : ℚ) / (S64 : ℚ) ≤ pfLoExact)
    (hCCLoLe : (ccLo : ℚ) / (S64 : ℚ) ≤ ccLoExact)
    (hwpfLoLe : (wpfLo : ℚ) / (S64 : ℚ) ≤ wMinLoExact * pfLoExact)
    (hbHiLo : (bHiLo : ℚ) / (S64 : ℚ) ≤ bHi)
    (hlhs34Up : lhs34Exact ≤ (lhs34 : ℚ) / (S64 : ℚ))
    (hl1QUp : l1Q ≤ (l1QUp : ℚ) / (S64 : ℚ))
    (huHiUp : uHi ≤ (uHiUp : ℚ) / (S64 : ℚ))
    (huHiP1ThrUp : uHi * p1Thr0 ≤ (uHi_p1Thr : ℚ) / (S64 : ℚ))
    (h3uHiLe : 3 * uHiUp ≤ S64) (huHiP1Le : uHi_p1Thr ≤ S64)
    (hBell1N : (sCapUp + 3 * dcapUp) * 2 * 2 ^ D * S128 ≤ (2 ^ D - 1) * pfLo * bHiLo * S64)
    (hBell2N : (sCapUp + 3 * dcapUp) * S128 ≤ pfLo * ccLo * bHiLo)
    (hBell3N : lhs34 * S64 ≤ wpfLo * bHiLo)
    (hBell4N : lhs34 * S64 ≤ wpfLo * (S64 - 3 * uHiUp))
    (hBell5N : (l1QUp + uHi_p1Thr) * S64 ≤ wpfLo * bHiLo)
    (hBell6N : (l1QUp + uHi_p1Thr) * S64 ≤ wpfLo * (S64 - uHi_p1Thr)) :
    let S : ℚ := (2 : ℚ) ^ D
    sCap + 3 * dcap ≤ (1 / 2 : ℚ) * (1 - 1 / S) * pfLoExact * bHi ∧
    sCap + 3 * dcap ≤ pfLoExact * ccLoExact * bHi ∧
    lhs34Exact ≤ wMinLoExact * pfLoExact * bHi ∧
    lhs34Exact + wMinLoExact * pfLoExact * (3 * uHi) ≤ wMinLoExact * pfLoExact ∧
    l1Q + uHi * p1Thr0 ≤ wMinLoExact * pfLoExact * bHi ∧
    l1Q + uHi * p1Thr0 + wMinLoExact * pfLoExact * (uHi * p1Thr0) ≤ wMinLoExact * pfLoExact := by
  dsimp only
  have hS64 : (0 : ℚ) < (S64 : ℚ) := by rw [S64_cast]; positivity
  have hS128 : (0 : ℚ) < (S128 : ℚ) := by rw [S128_cast]; positivity
  have hS128Eq : (S128 : ℚ) = (S64 : ℚ) * (S64 : ℚ) := by rw [S128_cast, S64_cast]; ring
  have hSpos : (0 : ℚ) < (2 : ℚ) ^ D := by positivity
  have hlhsSD : sCap + 3 * dcap ≤ ((sCapUp + 3 * dcapUp : ℕ) : ℚ) / (S64 : ℚ) := by
    push_cast; rw [add_div, mul_div_assoc]; linarith only [hsCapUp, hdcapUp]
  have hlhsL1 : l1Q + uHi * p1Thr0 ≤ ((l1QUp + uHi_p1Thr : ℕ) : ℚ) / (S64 : ℚ) := by
    push_cast; rw [add_div]; linarith only [hl1QUp, huHiP1ThrUp]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hQ : ((sCapUp + 3 * dcapUp : ℕ) : ℚ) / (S64 : ℚ) ≤
        ((2 ^ D - 1 : ℕ) : ℚ) / (2 : ℚ) ^ D * ((pfLo : ℚ) / (S64 : ℚ)) * ((bHiLo : ℚ) / (S64 : ℚ)) / 2 := by
      have h1 : (((sCapUp + 3 * dcapUp) * 2 * 2 ^ D * S128 : ℕ) : ℚ) ≤ (((2 ^ D - 1) * pfLo * bHiLo * S64 : ℕ) : ℚ) := by
        exact_mod_cast hBell1N
      rw [← sub_nonneg]
      have hdiff : ((2 ^ D - 1 : ℕ) : ℚ) / (2 : ℚ) ^ D * ((pfLo : ℚ) / (S64 : ℚ)) * ((bHiLo : ℚ) / (S64 : ℚ)) / 2 -
          ((sCapUp + 3 * dcapUp : ℕ) : ℚ) / (S64 : ℚ) =
          ((((2 ^ D - 1) * pfLo * bHiLo * S64 : ℕ) : ℚ) - (((sCapUp + 3 * dcapUp) * 2 * 2 ^ D * S128 : ℕ) : ℚ)) /
            (2 * (2 : ℚ) ^ D * (S64 : ℚ) * (S128 : ℚ)) := by
        push_cast; rw [hS128Eq]; field_simp
      rw [hdiff]; exact div_nonneg (by linarith only [h1]) (by positivity)
    have h1sub : ((2 ^ D - 1 : ℕ) : ℚ) / (2 : ℚ) ^ D = 1 - 1 / (2 : ℚ) ^ D := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ D)]; push_cast; field_simp
    rw [h1sub] at hQ
    have h1subNN : 0 ≤ 1 - 1 / (2 : ℚ) ^ D := by rw [← h1sub]; positivity
    have hrhs : (1 - 1 / (2 : ℚ) ^ D) * ((pfLo : ℚ) / (S64 : ℚ)) * ((bHiLo : ℚ) / (S64 : ℚ)) / 2 ≤
        (1 / 2 : ℚ) * (1 - 1 / (2 : ℚ) ^ D) * pfLoExact * bHi := by
      have h1 := mul_le_mul_of_nonneg_left hpfLoLe h1subNN
      have h2 := mul_le_mul h1 hbHiLo (by positivity) (mul_nonneg h1subNN hpfLoNN)
      linarith only [h2]
    linarith only [hlhsSD, hQ, hrhs]
  · have hQ : ((sCapUp + 3 * dcapUp : ℕ) : ℚ) / (S64 : ℚ) ≤
        ((pfLo : ℚ) / (S64 : ℚ)) * ((ccLo : ℚ) / (S64 : ℚ)) * ((bHiLo : ℚ) / (S64 : ℚ)) := by
      have h1 : (((sCapUp + 3 * dcapUp) * S128 : ℕ) : ℚ) ≤ ((pfLo * ccLo * bHiLo : ℕ) : ℚ) := by exact_mod_cast hBell2N
      rw [← sub_nonneg]
      have hdiff : ((pfLo : ℚ) / (S64 : ℚ)) * ((ccLo : ℚ) / (S64 : ℚ)) * ((bHiLo : ℚ) / (S64 : ℚ)) -
          ((sCapUp + 3 * dcapUp : ℕ) : ℚ) / (S64 : ℚ) =
          (((pfLo * ccLo * bHiLo : ℕ) : ℚ) - (((sCapUp + 3 * dcapUp) * S128 : ℕ) : ℚ)) / ((S64 : ℚ) * (S128 : ℚ)) := by
        push_cast; rw [hS128Eq]; field_simp
      rw [hdiff]; exact div_nonneg (by linarith only [h1]) (by positivity)
    have hrhs : ((pfLo : ℚ) / (S64 : ℚ)) * ((ccLo : ℚ) / (S64 : ℚ)) * ((bHiLo : ℚ) / (S64 : ℚ)) ≤
        pfLoExact * ccLoExact * bHi :=
      mul_le_mul (mul_le_mul hpfLoLe hCCLoLe (by positivity) hpfLoNN) hbHiLo (by positivity) (mul_nonneg hpfLoNN hccNN)
    linarith only [hlhsSD, hQ, hrhs]
  · have h1 : ((lhs34 * S64 : ℕ) : ℚ) ≤ ((wpfLo * bHiLo : ℕ) : ℚ) := by exact_mod_cast hBell3N
    have hQ : (lhs34 : ℚ) / (S64 : ℚ) ≤ ((wpfLo : ℚ) / (S64 : ℚ)) * ((bHiLo : ℚ) / (S64 : ℚ)) := by
      rw [← sub_nonneg]
      have hdiff : ((wpfLo : ℚ) / (S64 : ℚ)) * ((bHiLo : ℚ) / (S64 : ℚ)) - (lhs34 : ℚ) / (S64 : ℚ) =
          (((wpfLo * bHiLo : ℕ) : ℚ) - ((lhs34 * S64 : ℕ) : ℚ)) / ((S64 : ℚ) * (S64 : ℚ)) := by
        push_cast; field_simp
      rw [hdiff]; exact div_nonneg (by linarith only [h1]) (by positivity)
    have hrhs := mul_le_mul hwpfLoLe hbHiLo (by positivity) (mul_nonneg hwMinNN hpfLoNN)
    linarith only [hlhs34Up, hQ, hrhs]
  · have h1 : ((lhs34 * S64 : ℕ) : ℚ) ≤ ((wpfLo * (S64 - 3 * uHiUp) : ℕ) : ℚ) := by exact_mod_cast hBell4N
    have hQ : (lhs34 : ℚ) / (S64 : ℚ) ≤ ((wpfLo : ℚ) / (S64 : ℚ)) * (1 - 3 * ((uHiUp : ℚ) / (S64 : ℚ))) := by
      rw [← sub_nonneg]
      have hdiff : ((wpfLo : ℚ) / (S64 : ℚ)) * (1 - 3 * ((uHiUp : ℚ) / (S64 : ℚ))) - (lhs34 : ℚ) / (S64 : ℚ) =
          (((wpfLo * (S64 - 3 * uHiUp) : ℕ) : ℚ) - ((lhs34 * S64 : ℕ) : ℚ)) / ((S64 : ℚ) * (S64 : ℚ)) := by
        push_cast; rw [Nat.cast_sub h3uHiLe]; push_cast; field_simp
      rw [hdiff]; exact div_nonneg (by linarith only [h1]) (by positivity)
    have h1subNN : 0 ≤ 1 - 3 * ((uHiUp : ℚ) / (S64 : ℚ)) := by
      have : (3 * uHiUp : ℚ) ≤ (S64 : ℚ) := by exact_mod_cast h3uHiLe
      rw [sub_nonneg, show 3 * ((uHiUp : ℚ) / (S64 : ℚ)) = (3 * uHiUp : ℚ) / (S64 : ℚ) by ring, div_le_one hS64]; exact this
    have h1subLe : 1 - 3 * ((uHiUp : ℚ) / (S64 : ℚ)) ≤ 1 - 3 * uHi := by linarith only [huHiUp]
    have hrhs := mul_le_mul hwpfLoLe h1subLe h1subNN (mul_nonneg hwMinNN hpfLoNN)
    linarith only [hlhs34Up, hQ, hrhs]
  · have h1 : (((l1QUp + uHi_p1Thr) * S64 : ℕ) : ℚ) ≤ ((wpfLo * bHiLo : ℕ) : ℚ) := by exact_mod_cast hBell5N
    have hQ : ((l1QUp + uHi_p1Thr : ℕ) : ℚ) / (S64 : ℚ) ≤ ((wpfLo : ℚ) / (S64 : ℚ)) * ((bHiLo : ℚ) / (S64 : ℚ)) := by
      rw [← sub_nonneg]
      have hdiff : ((wpfLo : ℚ) / (S64 : ℚ)) * ((bHiLo : ℚ) / (S64 : ℚ)) - ((l1QUp + uHi_p1Thr : ℕ) : ℚ) / (S64 : ℚ) =
          (((wpfLo * bHiLo : ℕ) : ℚ) - (((l1QUp + uHi_p1Thr) * S64 : ℕ) : ℚ)) / ((S64 : ℚ) * (S64 : ℚ)) := by
        push_cast; field_simp
      rw [hdiff]; exact div_nonneg (by linarith only [h1]) (by positivity)
    have hrhs := mul_le_mul hwpfLoLe hbHiLo (by positivity) (mul_nonneg hwMinNN hpfLoNN)
    linarith only [hlhsL1, hQ, hrhs]
  · have h1 : (((l1QUp + uHi_p1Thr) * S64 : ℕ) : ℚ) ≤ ((wpfLo * (S64 - uHi_p1Thr) : ℕ) : ℚ) := by exact_mod_cast hBell6N
    have hQ : ((l1QUp + uHi_p1Thr : ℕ) : ℚ) / (S64 : ℚ) ≤ ((wpfLo : ℚ) / (S64 : ℚ)) * (1 - ((uHi_p1Thr : ℚ) / (S64 : ℚ))) := by
      rw [← sub_nonneg]
      have hdiff : ((wpfLo : ℚ) / (S64 : ℚ)) * (1 - ((uHi_p1Thr : ℚ) / (S64 : ℚ))) - ((l1QUp + uHi_p1Thr : ℕ) : ℚ) / (S64 : ℚ) =
          (((wpfLo * (S64 - uHi_p1Thr) : ℕ) : ℚ) - (((l1QUp + uHi_p1Thr) * S64 : ℕ) : ℚ)) / ((S64 : ℚ) * (S64 : ℚ)) := by
        push_cast; rw [Nat.cast_sub huHiP1Le]; field_simp
      rw [hdiff]; exact div_nonneg (by linarith only [h1]) (by positivity)
    have h1subNN : 0 ≤ 1 - ((uHi_p1Thr : ℚ) / (S64 : ℚ)) := by
      rw [sub_nonneg, div_le_one hS64]; exact_mod_cast huHiP1Le
    have h1subLe : 1 - ((uHi_p1Thr : ℚ) / (S64 : ℚ)) ≤ 1 - uHi * p1Thr0 := by linarith only [huHiP1ThrUp]
    have hrhs := mul_le_mul hwpfLoLe h1subLe h1subNN (mul_nonneg hwMinNN hpfLoNN)
    linarith only [hlhsL1, hQ, hrhs]

private theorem bellman_abel_sound {D : ℕ}
    {envD : PoisEnvCert} {deltaCands : List DeltaCandCert} {aux : UnifiedFastAux} {pre : IvPrecomp}
    {iv : IntervalCert} {mR dcapUp sCapUp bHiLo binDUp : ℕ} {W : W30} {binD0 : ℚ}
    (hrSorted : rGridSorted aux.rGrid = true)
    (hpDnn : envD.cellPLo.all (fun p => decide (0 ≤ p)) = true)
    (htailD : 0 < 1 - envD.tail) (h1tDPos : 0 < rLo64 (1 - envD.tail)) (htailDNN : 0 ≤ envD.tail)
    (hnR30 : aux.rGrid.length ≤ 30)
    (hdcN : checkDcTreeN aux.dcTree pre.dcTreeN = true)
    (hrGridEq : (aux.rGrid.map fun r => (r.num.toNat, r.den)) = pre.rGridPairs)
    (hdcLen : aux.dcLen = deltaCands.length)
    (hcellPD : envD.cellPLo.length = envD.cells.length)
    (hwf : aux.dcTree.checkWf = some deltaCands.length)
    (hdcZip : allZipFast (fun (c, rIdx, kVal) dc => decide (c = dc.cellIdx) && decide (rIdx < aux.rGrid.length) &&
        decide (aux.rGrid.getD rIdx 0 = dc.rEff) &&
        decide (kVal = if dc.pCut.val ≤ 1 then 1 - dc.pCut.val else 0)) aux.dcTree.toList deltaCands = true)
    (hxLo2 : 2 ≤ iv.xLo) (hxLoHi : iv.xLo ≤ iv.xHi)
    (hbHiPos : 0 < iv.bHi) (_hrCapNN : 0 ≤ iv.rCap)
    (hmRLt : mR < aux.rGrid.length) (hmRLeCap : aux.rGrid.getD mR 0 ≤ iv.rCap)
    (hBuildW : buildAbelW30Go pre.dcTreeN aux.dcLen aux.rGrid.length 0
      (envD.cellPLo.map fun p => (p.num.toNat * S64) / p.den) iv.candChoices 0 zW30 = some (mR, W))
    (hdcapUp : iv.bHi / 1561 ≤ (dcapUp : ℚ) / (S64 : ℚ))
    (hsCapUp : iv.rCap * iv.bHi ≤ (sCapUp : ℚ) / (S64 : ℚ))
    (hbHiLo : (bHiLo : ℚ) / (S64 : ℚ) ≤ iv.bHi)
    (hbinD0NN : 0 ≤ binD0) (hbinDUp : binD0 ≤ (binDUp : ℚ) / (S64 : ℚ))
    (hpenLe : (if iv.useMulDelta then
        mulUp64 (Nat.min ((dcapUp * 2 ^ D + 2 * iv.xLo - 1) / (2 * iv.xLo)) ((sCapUp + 1) / 2))
          (divUp64 (rUp64 envD.tail) (rLo64 (1 - envD.tail)) + binDUp)
      else
        mulUp64 (Nat.min ((dcapUp * 2 ^ D + 2 * iv.xLo - 1) / (2 * iv.xLo)) ((sCapUp + 1) / 2))
          (rUp64 envD.tail + binDUp)) ≤
      (if iv.useMulDelta then
        divLo64 (((iv.xLo - 1) * 2 ^ D * bHiLo * dotAbelGo ((iv.xHi - 1) * 1561) (2 ^ D) iv.jDel (w30ToList W) pre.rGridPairs) /
          (iv.xLo * 2 * (iv.xHi - 1) * 1561 * S128 * S64)) (rUp64 (1 - envD.tail))
      else
        ((iv.xLo - 1) * 2 ^ D * bHiLo * dotAbelGo ((iv.xHi - 1) * 1561) (2 ^ D) iv.jDel (w30ToList W) pre.rGridPairs) /
          (iv.xLo * 2 * (iv.xHi - 1) * 1561 * S128 * S64))) :
    let S : ℚ := (2 : ℚ) ^ D
    let uLo : ℚ := (iv.xLo : ℚ) / S
    let uHi1 : ℚ := ((iv.xHi - 1 : ℕ) : ℚ) / S
    let dcap : ℚ := iv.bHi / 1561
    let sCap : ℚ := iv.rCap * iv.bHi
    let dcapRatHi : ℚ := if dcap / (2 * uLo) ≤ sCap / 2 then dcap / (2 * uLo) else sCap / 2
    let dlbPoisOrig : ℚ := ((List.range envD.cells.length).map fun i =>
      envD.cellPLo.getD i 0 * (iv.bHi / 1561) *
        staircaseVal uHi1 iv.jDel deltaCands 0 (iv.candChoices.getD i [])).sum
    let dlbPosRat0 : ℚ := (((iv.xLo - 1 : ℕ) : ℚ) / (iv.xLo : ℚ)) * (dlbPoisOrig / (2 * uHi1))
    let dlbRat0 : ℚ :=
      if iv.useMulDelta then dlbPosRat0 / (1 - envD.tail) - dcapRatHi * (envD.tail / (1 - envD.tail) + binD0)
      else dlbPosRat0 - dcapRatHi * (envD.tail + binD0)
    let dotVal := dotAbelGo ((iv.xHi - 1) * 1561) (2 ^ D) iv.jDel (w30ToList W) pre.rGridPairs
    let dlbPosLo := ((iv.xLo - 1) * 2 ^ D * bHiLo * dotVal) / (iv.xLo * 2 * (iv.xHi - 1) * 1561 * S128 * S64)
    let dcapRatHiUp := Nat.min ((dcapUp * 2 ^ D + 2 * iv.xLo - 1) / (2 * iv.xLo)) ((sCapUp + 1) / 2)
    let penUp := if iv.useMulDelta then mulUp64 dcapRatHiUp (divUp64 (rUp64 envD.tail) (rLo64 (1 - envD.tail)) + binDUp)
                 else mulUp64 dcapRatHiUp (rUp64 envD.tail + binDUp)
    let dlbBaseLo := if iv.useMulDelta then divLo64 dlbPosLo (rUp64 (1 - envD.tail)) else dlbPosLo
    (decide (iv.candChoices.length = envD.cells.length) &&
     ((List.range envD.cells.length).all fun i =>
       (iv.candChoices.getD i []).all fun j =>
         let dc := deltaCands.getD j ⟨0, 0, defChernoff⟩
         decide (j < deltaCands.length) && decide (dc.cellIdx = i) && decide (dc.rEff ≤ iv.rCap))) = true ∧
    (((dlbBaseLo - penUp : ℕ) : ℚ) / (S64 : ℚ) ≤ dlbRat0) ∧
    0 ≤ dlbRat0 := by
  dsimp only
  have hS64 : (0 : ℚ) < (S64 : ℚ) := by rw [S64_cast]; positivity
  have hS64pos : 0 < S64 := by rw [S64_eq]; positivity
  have hS128 : (0 : ℚ) < (S128 : ℚ) := by rw [S128_cast]; positivity
  have hS128pos : 0 < S128 := by rw [S128_eq]; positivity
  have hSDnat : 0 < 2 ^ D := by positivity
  set S : ℚ := (2 : ℚ) ^ D
  have hSpos : (0 : ℚ) < S := by positivity
  have hxLoPos : 0 < iv.xLo := by omega
  set uLo : ℚ := (iv.xLo : ℚ) / S
  have huLoPos : 0 < uLo := div_pos (by exact_mod_cast hxLoPos) hSpos
  have h1tDLe : (rLo64 (1 - envD.tail) : ℚ) / (S64 : ℚ) ≤ 1 - envD.tail := rLo64_le (le_of_lt htailD)
  have h1tDPosQ : (0 : ℚ) < (rLo64 (1 - envD.tail) : ℚ) / (S64 : ℚ) := div_pos (by exact_mod_cast h1tDPos) hS64
  have ⟨hrNN, hrMono⟩ := rGridSorted_spec hrSorted
  set uHi1 : ℚ := ((iv.xHi - 1 : ℕ) : ℚ) / S
  set F : ℕ → ℚ := fun r => 1 - 1 / expLow (uHi1 * (1561 * aux.rGrid.getD r 0)) iv.jDel 64
  set expTree := BinTree.ofList (aux.rGrid.map fun r => 1 - 1 / expLow (uHi1 * (1561 * r)) iv.jDel 64)
  set efNs := pre.rGridPairs.map fun (rN, rD) =>
    let e := expLowNat S64 ((iv.xHi - 1) * 1561 * rN) (2 ^ D * rD) iv.jDel
    if e ≤ S64 then 0 else ((e - S64) * S64) / e
  have hEfNsLen : efNs.length = aux.rGrid.length := by simp [efNs, ← hrGridEq]
  have hENeqExp : ∀ r < aux.rGrid.length,
      let rg := aux.rGrid.getD r 0
      (expLowNat S64 ((iv.xHi - 1) * 1561 * rg.num.toNat) (2 ^ D * rg.den) iv.jDel : ℚ) / (S64 : ℚ) =
        expLow (uHi1 * (1561 * rg)) iv.jDel 64 := by
    intro r hr; dsimp only
    have hr0 := hrNN r hr
    set rg := aux.rGrid.getD r 0
    have hargNN : 0 ≤ uHi1 * (1561 * rg) := mul_nonneg (by unfold uHi1; positivity) (mul_nonneg (by norm_num) hr0)
    have h1 := expLow_eq_expLowNat 64 hargNN iv.jDel
    rw [← S64_eq, ← S64_cast] at h1
    have hdivEq : (((iv.xHi - 1) * 1561 * rg.num.toNat : ℕ) : ℚ) / ((2 ^ D * rg.den : ℕ) : ℚ) =
        ((uHi1 * (1561 * rg)).num.toNat : ℚ) / ((uHi1 * (1561 * rg)).den : ℚ) := by
      rw [rat_nonneg_eq_div hargNN]
      conv_rhs => unfold uHi1 S; rw [← rat_nonneg_eq_div hr0]
      push_cast; ring
    have h2 := expLowNat_eq_of_div_eq S64 (p₂ := (uHi1 * (1561 * rg)).num.toNat) (q₂ := (uHi1 * (1561 * rg)).den)
      (Nat.mul_pos hSDnat rg.den_pos) (uHi1 * (1561 * rg)).den_pos hdivEq iv.jDel
    rw [h2]; exact h1.symm
  have hFexp : ∀ r < aux.rGrid.length, expTree.getD r 0 = F r := by
    intro r hr; unfold expTree F; rw [BinTree.ofList_getD, list_getD_map_lt _ aux.rGrid r 0 0 hr]
  have hFnn : ∀ r < aux.rGrid.length, 0 ≤ F r := by
    intro r hr; unfold F; rw [← hENeqExp r hr]
    set e := expLowNat S64 ((iv.xHi - 1) * 1561 * (aux.rGrid.getD r 0).num.toNat) (2 ^ D * (aux.rGrid.getD r 0).den) iv.jDel
    have hge : S64 ≤ e := scale_le_expLowNat ..
    have hgeQ : (S64 : ℚ) ≤ (e : ℚ) := by exact_mod_cast hge
    have hinv : 1 / ((e : ℚ) / (S64 : ℚ)) ≤ 1 := by
      rw [div_le_one (div_pos (by linarith only [hgeQ, hS64]) hS64), le_div_iff₀ hS64, one_mul]; exact hgeQ
    linarith only [hinv]
  have hEleF : ∀ r < aux.rGrid.length, (efNs.getD r 0 : ℚ) / (S64 : ℚ) ≤ F r := by
    intro r hr; unfold F; rw [← hENeqExp r hr]
    set rg := aux.rGrid.getD r 0
    set e := expLowNat S64 ((iv.xHi - 1) * 1561 * rg.num.toNat) (2 ^ D * rg.den) iv.jDel
    have hget : efNs.getD r 0 = if e ≤ S64 then 0 else ((e - S64) * S64) / e := by
      unfold efNs; rw [← hrGridEq, List.map_map, list_getD_map_lt _ aux.rGrid r 0 0 hr]; rfl
    rw [hget]
    have hge : S64 ≤ e := scale_le_expLowNat ..
    have hePos : 0 < e := Nat.lt_of_lt_of_le hS64pos hge
    have hePosQ : (0 : ℚ) < (e : ℚ) := by exact_mod_cast hePos
    by_cases heqS : e ≤ S64
    · simp only [heqS, ↓reduceIte, Nat.cast_zero, zero_div]
      have : e = S64 := le_antisymm heqS hge
      rw [this, div_self (ne_of_gt hS64)]; norm_num
    · simp only [heqS, ↓reduceIte]
      have h1 := div_le_div_of_nonneg_right (nat_div_le_div ((e - S64) * S64) e hePos) (le_of_lt hS64)
      have heq : (((e - S64) * S64 : ℕ) : ℚ) / (e : ℚ) / (S64 : ℚ) = 1 - 1 / ((e : ℚ) / (S64 : ℚ)) := by
        push_cast; rw [Nat.cast_sub hge]; field_simp
      rwa [heq] at h1
  have hFmono : ∀ r₁ r₂, r₁ ≤ r₂ → r₂ < aux.rGrid.length → F r₁ ≤ F r₂ := by
    intro r₁ r₂ hle hr2; unfold F
    rw [← hENeqExp r₁ (by omega), ← hENeqExp r₂ hr2]
    set rg1 := aux.rGrid.getD r₁ 0; set rg2 := aux.rGrid.getD r₂ 0
    have hrg1NN := hrNN r₁ (by omega); have hrg2NN := hrNN r₂ hr2
    have hrgLe : rg1 ≤ rg2 := hrMono r₁ r₂ hle hr2
    have hcross : ((iv.xHi - 1) * 1561 * rg1.num.toNat) * (2 ^ D * rg2.den) ≤
        ((iv.xHi - 1) * 1561 * rg2.num.toNat) * (2 ^ D * rg1.den) := by
      have h1 : (rg1.num.toNat : ℚ) / (rg1.den : ℚ) ≤ (rg2.num.toNat : ℚ) / (rg2.den : ℚ) := by
        rwa [rat_nonneg_eq_div hrg1NN, rat_nonneg_eq_div hrg2NN]
      rw [div_le_div_iff₀ (by exact_mod_cast rg1.den_pos) (by exact_mod_cast rg2.den_pos)] at h1
      have hnat : rg1.num.toNat * rg2.den ≤ rg2.num.toNat * rg1.den := by exact_mod_cast h1
      calc ((iv.xHi - 1) * 1561 * rg1.num.toNat) * (2 ^ D * rg2.den)
          = ((iv.xHi - 1) * 1561 * 2 ^ D) * (rg1.num.toNat * rg2.den) := by ring
        _ ≤ ((iv.xHi - 1) * 1561 * 2 ^ D) * (rg2.num.toNat * rg1.den) := Nat.mul_le_mul_left _ hnat
        _ = ((iv.xHi - 1) * 1561 * rg2.num.toNat) * (2 ^ D * rg1.den) := by ring
    have hm := expLowNat_mono (scale := S64) (J := iv.jDel) (Nat.mul_pos hSDnat rg1.den_pos) (Nat.mul_pos hSDnat rg2.den_pos) hcross
    set e1 := expLowNat S64 ((iv.xHi - 1) * 1561 * rg1.num.toNat) (2 ^ D * rg1.den) iv.jDel
    set e2 := expLowNat S64 ((iv.xHi - 1) * 1561 * rg2.num.toNat) (2 ^ D * rg2.den) iv.jDel
    have he1Pos : (0 : ℚ) < (e1 : ℚ) / (S64 : ℚ) := by
      have hge : (S64 : ℚ) ≤ (e1 : ℚ) := by exact_mod_cast scale_le_expLowNat S64 ((iv.xHi - 1) * 1561 * rg1.num.toNat) (2 ^ D * rg1.den) iv.jDel
      exact div_pos (by linarith only [hge, hS64]) hS64
    have hmQ : (e1 : ℚ) / (S64 : ℚ) ≤ (e2 : ℚ) / (S64 : ℚ) := div_le_div_of_nonneg_right (by exact_mod_cast hm) (le_of_lt hS64)
    have hinv := one_div_le_one_div_of_le he1Pos hmQ
    linarith only [hinv]
  have ⟨hChLen, _, hAllChs, hDotLe⟩ :=
    buildAbelW30Go_spec hnR30 hdcN hEfNsLen hFexp hFnn hEleF hFmono 0 envD.cellPLo iv.candChoices
      0 zW30 W mR hpDnn hBuildW
  rw [w30ToList_zW30, dotNat_replicate_zero, Nat.cast_zero, zero_div, zero_add] at hDotLe
  have hAllIdxMem : ∀ i < envD.cells.length,
      ∀ j ∈ iv.candChoices.getD i [],
        j < deltaCands.length ∧
        (deltaCands.getD j ⟨0, 0, defChernoff⟩).cellIdx = i ∧
        (deltaCands.getD j ⟨0, 0, defChernoff⟩).rEff ≤ iv.rCap := by
    intro i hi j hj
    have ⟨hjLt, hcEq, hrLt, hrLeMR⟩ := hAllChs i (by omega) j hj
    rw [Nat.zero_add] at hcEq; rw [hdcLen] at hjLt
    have htree : aux.dcTree.getD j (0, 0, 0) = aux.dcTree.toList.getD j (0, 0, 0) :=
      BinTree.getD_eq_toList_getD hwf j (0, 0, 0)
    rw [htree] at hcEq hrLt hrLeMR
    have hlen : aux.dcTree.toList.length = deltaCands.length := BinTree.checkWf_length hwf
    have hget := allZipFast_getD' (0, 0, 0) ⟨0, 0, defChernoff⟩ hdcZip j (by omega)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hget
    rcases hget with ⟨⟨⟨hcidEq, _⟩, hrEff⟩, _⟩
    refine ⟨hjLt, by rw [← hcidEq, hcEq], ?_⟩
    rw [← hrEff]; exact le_trans (hrMono _ mR hrLeMR hmRLt) hmRLeCap
  have hokCandsOrig :
      (decide (iv.candChoices.length = envD.cells.length) &&
       ((List.range envD.cells.length).all fun i =>
         (iv.candChoices.getD i []).all fun j =>
           let dc := deltaCands.getD j ⟨0, 0, defChernoff⟩
           decide (j < deltaCands.length) && decide (dc.cellIdx = i) && decide (dc.rEff ≤ iv.rCap))) = true := by
    simp only [show iv.candChoices.length = envD.cells.length by omega, decide_true, Bool.true_and,
      List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    intro i hi j hj; have ⟨h1, h2, h3⟩ := hAllIdxMem i hi j hj; exact ⟨⟨h1, h2⟩, h3⟩
  set dotVal := dotAbelGo ((iv.xHi - 1) * 1561) (2 ^ D) iv.jDel (w30ToList W) pre.rGridPairs
  have hdotEq : dotVal = dotNat (w30ToList W) efNs := dotAbelGo_eq_dotNat ..
  set dlbPoisOrig : ℚ := ((List.range envD.cells.length).map fun i =>
    envD.cellPLo.getD i 0 * (iv.bHi / 1561) *
      staircaseVal uHi1 iv.jDel deltaCands 0 (iv.candChoices.getD i [])).sum
  have hDlbPoisLe : (iv.bHi / 1561) * ((dotVal : ℚ) / ((S128 : ℚ) * (S64 : ℚ))) ≤ dlbPoisOrig := by
    rw [hdotEq]
    have hsumEq : dlbPoisOrig =
        (iv.bHi / 1561) * sumZipFast (fun p chs => p * staircaseValFast aux.dcTree expTree 0 chs) envD.cellPLo iv.candChoices := by
      rw [← sumZipFast_eq_range' _ 0 [] envD.cellPLo iv.candChoices envD.cells.length hcellPD (by omega)]
      rw [list_mul_sum_rat, List.map_map]; unfold dlbPoisOrig
      congr 1; apply List.map_congr_left; intro i hi; rw [List.mem_range] at hi
      simp only [Function.comp_def]
      rw [staircaseValFast_eq' hwf hdcZip 0 _ (fun j hj => (hAllIdxMem i hi j hj).1)]; ring
    rw [hsumEq]
    exact mul_le_mul_of_nonneg_left hDotLe (div_nonneg (le_of_lt hbHiPos) (by norm_num))
  set dlbPosRat0 : ℚ := (((iv.xLo - 1 : ℕ) : ℚ) / (iv.xLo : ℚ)) * (dlbPoisOrig / (2 * uHi1))
  set dlbPosLo := ((iv.xLo - 1) * 2 ^ D * bHiLo * dotVal) / (iv.xLo * 2 * (iv.xHi - 1) * 1561 * S128 * S64)
  have hDlbPosLoLe : (dlbPosLo : ℚ) / (S64 : ℚ) ≤ dlbPosRat0 := by
    have hxHi1 : 0 < iv.xHi - 1 := by omega
    have huHi1Pos : 0 < uHi1 := div_pos (by exact_mod_cast hxHi1) hSpos
    have hdenPos : 0 < iv.xLo * 2 * (iv.xHi - 1) * 1561 * S128 * S64 :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hxLoPos (by omega)) hxHi1) (by omega)) hS128pos) hS64pos
    have h1 := div_le_div_of_nonneg_right (nat_div_le_div ((iv.xLo - 1) * 2 ^ D * bHiLo * dotVal) _ hdenPos) (le_of_lt hS64)
    have heq : (((iv.xLo - 1) * 2 ^ D * bHiLo * dotVal : ℕ) : ℚ) / ((iv.xLo * 2 * (iv.xHi - 1) * 1561 * S128 * S64 : ℕ) : ℚ) / (S64 : ℚ) =
        (((iv.xLo - 1 : ℕ) : ℚ) / (iv.xLo : ℚ)) * ((((bHiLo : ℚ) / (S64 : ℚ)) / 1561) * ((dotVal : ℚ) / ((S128 : ℚ) * (S64 : ℚ))) / (2 * uHi1)) := by
      have hxHi1Q : (0 : ℚ) < ((iv.xHi - 1 : ℕ) : ℚ) := by exact_mod_cast hxHi1
      have hxLoQ : (0 : ℚ) < (iv.xLo : ℚ) := by exact_mod_cast hxLoPos
      unfold uHi1 S; push_cast; field_simp
    rw [heq] at h1
    have h2 : (((bHiLo : ℚ) / (S64 : ℚ)) / 1561) * ((dotVal : ℚ) / ((S128 : ℚ) * (S64 : ℚ))) ≤ dlbPoisOrig :=
      le_trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hbHiLo (by norm_num)) (by positivity)) hDlbPoisLe
    have h3 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h2 (by linarith only [huHi1Pos] : (0 : ℚ) ≤ 2 * uHi1)) (by positivity : 0 ≤ (((iv.xLo - 1 : ℕ) : ℚ) / (iv.xLo : ℚ)))
    exact le_trans h1 h3
  set dcap : ℚ := iv.bHi / 1561
  set sCap : ℚ := iv.rCap * iv.bHi
  set dcapRatHi : ℚ := if dcap / (2 * uLo) ≤ sCap / 2 then dcap / (2 * uLo) else sCap / 2
  set dcapRatHiUp := Nat.min ((dcapUp * 2 ^ D + 2 * iv.xLo - 1) / (2 * iv.xLo)) ((sCapUp + 1) / 2)
  have hdcapRatUpLe : dcapRatHi ≤ (dcapRatHiUp : ℚ) / (S64 : ℚ) := by
    have ha : dcap / (2 * uLo) ≤ (((dcapUp * 2 ^ D + 2 * iv.xLo - 1) / (2 * iv.xLo) : ℕ) : ℚ) / (S64 : ℚ) := by
      have h1 : dcap / (2 * uLo) ≤ ((dcapUp : ℚ) / (S64 : ℚ)) / (2 * uLo) := div_le_div_of_nonneg_right hdcapUp (by linarith only [huLoPos])
      have h2 := div_le_div_of_nonneg_right (div_le_cdiv_nat (dcapUp * 2 ^ D) (2 * iv.xLo) (by omega)) (le_of_lt hS64)
      have heq : ((dcapUp * 2 ^ D : ℕ) : ℚ) / ((2 * iv.xLo : ℕ) : ℚ) / (S64 : ℚ) = ((dcapUp : ℚ) / (S64 : ℚ)) / (2 * uLo) := by
        unfold uLo S; push_cast; field_simp
      rw [heq] at h2; exact le_trans h1 h2
    have hb : sCap / 2 ≤ (((sCapUp + 1) / 2 : ℕ) : ℚ) / (S64 : ℚ) := by
      have h1 : sCap / 2 ≤ ((sCapUp : ℚ) / (S64 : ℚ)) / 2 := div_le_div_of_nonneg_right hsCapUp (by norm_num)
      have h2 := div_le_div_of_nonneg_right (div_le_cdiv_nat sCapUp 2 (by omega)) (le_of_lt hS64)
      rw [show sCapUp + 2 - 1 = sCapUp + 1 by omega] at h2
      have heq : (sCapUp : ℚ) / ((2 : ℕ) : ℚ) / (S64 : ℚ) = ((sCapUp : ℚ) / (S64 : ℚ)) / 2 := by push_cast; ring
      rw [heq] at h2; exact le_trans h1 h2
    unfold dcapRatHiUp
    by_cases hmn : (dcapUp * 2 ^ D + 2 * iv.xLo - 1) / (2 * iv.xLo) ≤ (sCapUp + 1) / 2
    · simp only [Nat.min_def, hmn, ↓reduceIte]
      exact le_trans (by unfold dcapRatHi; split_ifs <;> linarith) ha
    · simp only [Nat.min_def, hmn, ↓reduceIte]
      exact le_trans (by unfold dcapRatHi; split_ifs <;> linarith) hb
  set penUp := if iv.useMulDelta then mulUp64 dcapRatHiUp (divUp64 (rUp64 envD.tail) (rLo64 (1 - envD.tail)) + binDUp)
               else mulUp64 dcapRatHiUp (rUp64 envD.tail + binDUp)
  set dlbBaseLo := if iv.useMulDelta then divLo64 dlbPosLo (rUp64 (1 - envD.tail)) else dlbPosLo
  set dlbLo := dlbBaseLo - penUp
  set dlbRat0 : ℚ :=
    if iv.useMulDelta then dlbPosRat0 / (1 - envD.tail) - dcapRatHi * (envD.tail / (1 - envD.tail) + binD0)
    else dlbPosRat0 - dcapRatHi * (envD.tail + binD0)
  have hDlbLoLe : (dlbLo : ℚ) / (S64 : ℚ) ≤ dlbRat0 := by
    have hsub : (dlbLo : ℚ) / (S64 : ℚ) = (dlbBaseLo : ℚ) / (S64 : ℚ) - (penUp : ℚ) / (S64 : ℚ) := by
      unfold dlbLo; rw [Nat.cast_sub hpenLe, sub_div]
    rw [hsub]; unfold dlbBaseLo penUp dlbRat0
    cases iv.useMulDelta with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hpen : dcapRatHi * (envD.tail + binD0) ≤ (mulUp64 dcapRatHiUp (rUp64 envD.tail + binDUp) : ℚ) / (S64 : ℚ) := by
          have hfac : envD.tail + binD0 ≤ ((rUp64 envD.tail + binDUp : ℕ) : ℚ) / (S64 : ℚ) := by
            conv_rhs => rw [Nat.cast_add, add_div]
            linarith only [rUp64_ge htailDNN, hbinDUp]
          exact le_trans (mul_le_mul hdcapRatUpLe hfac (add_nonneg htailDNN hbinD0NN) (div_nonneg (Nat.cast_nonneg _) (le_of_lt hS64)))
            (mulUp64_ge dcapRatHiUp (rUp64 envD.tail + binDUp))
        linarith only [hDlbPosLoLe, hpen]
    | true =>
        simp only [↓reduceIte]
        have h1tDUpGe : 1 - envD.tail ≤ (rUp64 (1 - envD.tail) : ℚ) / (S64 : ℚ) := rUp64_ge (le_of_lt htailD)
        have h1tDUpPos : 0 < rUp64 (1 - envD.tail) := by
          have h1 : (0 : ℚ) < (rUp64 (1 - envD.tail) : ℚ) / (S64 : ℚ) := lt_of_lt_of_le htailD h1tDUpGe
          rw [lt_div_iff₀ hS64, zero_mul] at h1; exact_mod_cast h1
        have hbase : (divLo64 dlbPosLo (rUp64 (1 - envD.tail)) : ℚ) / (S64 : ℚ) ≤ dlbPosRat0 / (1 - envD.tail) := by
          have h1 := divLo64_le dlbPosLo h1tDUpPos
          have h2 : ((dlbPosLo : ℚ) / (S64 : ℚ)) / ((rUp64 (1 - envD.tail) : ℚ) / (S64 : ℚ)) ≤ ((dlbPosLo : ℚ) / (S64 : ℚ)) / (1 - envD.tail) :=
            div_le_div_of_nonneg_left (div_nonneg (Nat.cast_nonneg _) (le_of_lt hS64)) htailD h1tDUpGe
          have h3 := div_le_div_of_nonneg_right hDlbPosLoLe (le_of_lt htailD)
          exact le_trans (le_trans h1 h2) h3
        have hpen : dcapRatHi * (envD.tail / (1 - envD.tail) + binD0) ≤
            (mulUp64 dcapRatHiUp (divUp64 (rUp64 envD.tail) (rLo64 (1 - envD.tail)) + binDUp) : ℚ) / (S64 : ℚ) := by
          have htd : envD.tail / (1 - envD.tail) ≤ (divUp64 (rUp64 envD.tail) (rLo64 (1 - envD.tail)) : ℚ) / (S64 : ℚ) :=
            le_trans (div_le_div_of_nonneg_right (rUp64_ge htailDNN) (le_of_lt htailD))
              (le_trans (div_le_div_of_nonneg_left (div_nonneg (Nat.cast_nonneg _) (le_of_lt hS64)) h1tDPosQ h1tDLe) (divUp64_ge (rUp64 envD.tail) h1tDPos))
          have hfac : envD.tail / (1 - envD.tail) + binD0 ≤
              ((divUp64 (rUp64 envD.tail) (rLo64 (1 - envD.tail)) + binDUp : ℕ) : ℚ) / (S64 : ℚ) := by
            conv_rhs => rw [Nat.cast_add, add_div]
            linarith only [htd, hbinDUp]
          exact le_trans (mul_le_mul hdcapRatUpLe hfac (add_nonneg (div_nonneg htailDNN (le_of_lt htailD)) hbinD0NN) (div_nonneg (Nat.cast_nonneg _) (le_of_lt hS64)))
            (mulUp64_ge dcapRatHiUp (divUp64 (rUp64 envD.tail) (rLo64 (1 - envD.tail)) + binDUp))
        linarith only [hbase, hpen]
  exact ⟨hokCandsOrig, hDlbLoLe, le_trans (div_nonneg (Nat.cast_nonneg _) (le_of_lt hS64)) hDlbLoLe⟩

private theorem bellman_cov_sound {D H b k a N : ℕ}
    {envE : PoisEnvCert} {aux : UnifiedFastAux} {pre : IvPrecomp} {iv : IntervalCert}
    {covAQUp uHiUp c1Up64 : ℕ}
    (hcovNN : aux.covInfo.all (fun (p, m, v) => decide (0 ≤ p) && decide (0 ≤ m) && decide (0 ≤ m * m + v)) = true)
    (hsumCov : sumCovTriples (mkCovTriples aux.covInfo) = (pre.covSumPMN, pre.covSumPM2VN))
    (hcovTrEq : mkCovTriples aux.covInfo = pre.covTriples)
    (hcovInfo : checkCovInfo D H b k a envE envE.cellP envE.cells aux.covInfo = true) :
    let S : ℚ := (2 : ℚ) ^ D
    let uHi : ℚ := (iv.xHi : ℚ) / S
    let Mscan := scanMb H b
    let lmaxHi := lmaxB H b iv.xHi
    let c1Q : ℚ := (2 : ℚ) - (1 : ℚ) / (2 : ℚ) ^ (H - b)
    let covAQ : ℚ := (N : ℚ) / (2 : ℚ) ^ b + ((iv.xHi + (Mscan - 1) * lmaxHi : ℕ) : ℚ) / S
    let cADivUUp := (covAQUp + 1) / 2 + (mulUp64 uHiUp c1Up64 + 5) / 6
    let covCellsOrig := ((List.range envE.cells.length).map fun i =>
      let p := envE.cellP.getD i 0
      let c := envE.cells.getD i defUCell
      let m := cellMeanHi D H b k a 0 envE c
      let v := cellVarHi D H b k a 0 envE c
      let lin := (covAQ / 2 + uHi * c1Q / 6) * (uHi * m) + (uHi * uHi / 6) * (m * m + v)
      p * (if lin ≤ 1 then lin else 1)).sum
    let covCellsLinUp := (cADivUUp * iv.xHi * pre.covSumPMN + 2 ^ D * S128 - 1) / (2 ^ D * S128) +
      (iv.xHi * iv.xHi * pre.covSumPM2VN + 6 * 2 ^ D * 2 ^ D * S64 - 1) / (6 * 2 ^ D * 2 ^ D * S64)
    let cAN := (cADivUUp * iv.xHi + 2 ^ D - 1) / 2 ^ D
    let cBN := (iv.xHi * iv.xHi * S64 + 6 * 2 ^ D * 2 ^ D - 1) / (6 * 2 ^ D * 2 ^ D)
    let ccTight := (covCellsPureNat cAN cBN pre.covTriples + S128 - 1) / S128
    covAQ ≤ (covAQUp : ℚ) / (S64 : ℚ) →
    uHi ≤ (uHiUp : ℚ) / (S64 : ℚ) →
    c1Q ≤ (c1Up64 : ℚ) / (S64 : ℚ) →
    covCellsOrig ≤ (covCellsLinUp : ℚ) / (S64 : ℚ) ∧
    covCellsOrig ≤ (ccTight : ℚ) / (S64 : ℚ) := by
  intro S uHi Mscan lmaxHi c1Q covAQ cADivUUp covCellsOrig covCellsLinUp cAN cBN ccTight hcovAQUp huHiUp hc1Up
  have hS64 : (0 : ℚ) < (S64 : ℚ) := by rw [S64_cast]; positivity
  have hS64pos : 0 < S64 := by rw [S64_eq]; positivity
  have hS128 : (0 : ℚ) < (S128 : ℚ) := by rw [S128_cast]; positivity
  have hS128pos : 0 < S128 := by rw [S128_eq]; positivity
  have hS128Eq : (S128 : ℚ) = (S64 : ℚ) * (S64 : ℚ) := by rw [S128_cast, S64_cast]; ring
  have hSDnat : 0 < 2 ^ D := by positivity
  have hSpos : (0 : ℚ) < S := by positivity
  have huHiNN : 0 ≤ uHi := div_nonneg (Nat.cast_nonneg _) (le_of_lt hSpos)
  have hc1NN : 0 ≤ c1Q := by
    unfold c1Q
    have hle : (1 : ℚ) / (2 : ℚ) ^ (H - b) ≤ 1 := by rw [div_le_one (by positivity)]; exact_mod_cast Nat.one_le_two_pow (n := H - b)
    linarith only [hle]
  set cADivU : ℚ := covAQ / 2 + uHi * c1Q / 6
  have hcADivUUpLe : cADivU ≤ (cADivUUp : ℚ) / (S64 : ℚ) := by
    have h1 : covAQ / 2 ≤ (((covAQUp + 1) / 2 : ℕ) : ℚ) / (S64 : ℚ) := by
      have ha := div_le_div_of_nonneg_right hcovAQUp (by norm_num : (0 : ℚ) ≤ 2)
      have hb := div_le_div_of_nonneg_right (div_le_cdiv_nat covAQUp 2 (by omega)) (le_of_lt hS64)
      rw [show covAQUp + 2 - 1 = covAQUp + 1 by omega] at hb
      have heq : (covAQUp : ℚ) / ((2 : ℕ) : ℚ) / (S64 : ℚ) = ((covAQUp : ℚ) / (S64 : ℚ)) / 2 := by push_cast; ring
      rw [heq] at hb; exact le_trans ha hb
    have h2 : uHi * c1Q / 6 ≤ (((mulUp64 uHiUp c1Up64 + 5) / 6 : ℕ) : ℚ) / (S64 : ℚ) := by
      have hm := le_trans (mul_le_mul huHiUp hc1Up hc1NN (div_nonneg (Nat.cast_nonneg _) (le_of_lt hS64))) (mulUp64_ge uHiUp c1Up64)
      have ha := div_le_div_of_nonneg_right hm (by norm_num : (0 : ℚ) ≤ 6)
      have hb := div_le_div_of_nonneg_right (div_le_cdiv_nat (mulUp64 uHiUp c1Up64) 6 (by omega)) (le_of_lt hS64)
      rw [show mulUp64 uHiUp c1Up64 + 6 - 1 = mulUp64 uHiUp c1Up64 + 5 by omega] at hb
      have heq : (mulUp64 uHiUp c1Up64 : ℚ) / ((6 : ℕ) : ℚ) / (S64 : ℚ) = ((mulUp64 uHiUp c1Up64 : ℚ) / (S64 : ℚ)) / 6 := by push_cast; ring
      rw [heq] at hb; exact le_trans ha hb
    unfold cADivU cADivUUp; conv_rhs => rw [Nat.cast_add, add_div]
    exact add_le_add h1 h2
  set cA : ℚ := cADivU * uHi
  set cB : ℚ := uHi * uHi / 6
  have hcANN : 0 ≤ cA := by
    unfold cA cADivU covAQ
    have ha : 0 ≤ uHi * c1Q / 6 := div_nonneg (mul_nonneg huHiNN hc1NN) (by norm_num)
    have hb : 0 ≤ ((N : ℚ) / (2 : ℚ) ^ b + ((iv.xHi + (Mscan - 1) * lmaxHi : ℕ) : ℚ) / S) / 2 :=
      div_nonneg (add_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity)) (div_nonneg (Nat.cast_nonneg _) (le_of_lt hSpos))) (by norm_num)
    exact mul_nonneg (by linarith only [ha, hb]) huHiNN
  have hcBNN : 0 ≤ cB := div_nonneg (mul_nonneg huHiNN huHiNN) (by norm_num)
  have hCovInfoEq : covCellsOrig = (aux.covInfo.map fun (p, m, v) =>
      let lin := cA * m + cB * (m * m + v)
      p * (if lin ≤ 1 then lin else 1)).sum := by
    have h1 := checkCovInfo_sum_eq' (fun p m v =>
      let lin := (covAQ / 2 + uHi * c1Q / 6) * (uHi * m) + (uHi * uHi / 6) * (m * m + v)
      p * (if lin ≤ 1 then lin else 1)) envE.cellP envE.cells aux.covInfo hcovInfo
    unfold covCellsOrig
    rw [h1]; congr 1; apply List.map_congr_left; intro ⟨p, m, v⟩ _
    have : (covAQ / 2 + uHi * c1Q / 6) * (uHi * m) + (uHi * uHi / 6) * (m * m + v) =
        cA * m + cB * (m * m + v) := by unfold cA cB cADivU; ring
    dsimp only; rw [this]
  have hCovCellsLinLe : covCellsOrig ≤ (covCellsLinUp : ℚ) / (S64 : ℚ) := by
    have hlin := covCells_le_lin hcANN hcBNN aux.covInfo hcovNN
    rw [hCovInfoEq, hsumCov] at *
    have h1 : cA * ((pre.covSumPMN : ℚ) / (S128 : ℚ)) ≤
        (((cADivUUp * iv.xHi * pre.covSumPMN + 2 ^ D * S128 - 1) / (2 ^ D * S128) : ℕ) : ℚ) / (S64 : ℚ) := by
      have hm : cA ≤ ((cADivUUp : ℚ) / (S64 : ℚ)) * uHi := mul_le_mul_of_nonneg_right hcADivUUpLe huHiNN
      have hm2 := mul_le_mul_of_nonneg_right hm (div_nonneg (Nat.cast_nonneg pre.covSumPMN) (le_of_lt hS128))
      have hcd := div_le_div_of_nonneg_right (div_le_cdiv_nat (cADivUUp * iv.xHi * pre.covSumPMN) (2 ^ D * S128) (Nat.mul_pos hSDnat hS128pos)) (le_of_lt hS64)
      have heq : ((cADivUUp : ℚ) / (S64 : ℚ)) * uHi * ((pre.covSumPMN : ℚ) / (S128 : ℚ)) =
          ((cADivUUp * iv.xHi * pre.covSumPMN : ℕ) : ℚ) / ((2 ^ D * S128 : ℕ) : ℚ) / (S64 : ℚ) := by
        unfold uHi S; push_cast; ring
      rw [heq] at hm2; exact le_trans hm2 hcd
    have h2 : cB * ((pre.covSumPM2VN : ℚ) / (S128 : ℚ)) ≤
        (((iv.xHi * iv.xHi * pre.covSumPM2VN + 6 * 2 ^ D * 2 ^ D * S64 - 1) / (6 * 2 ^ D * 2 ^ D * S64) : ℕ) : ℚ) / (S64 : ℚ) := by
      have hcd := div_le_div_of_nonneg_right (div_le_cdiv_nat (iv.xHi * iv.xHi * pre.covSumPM2VN) (6 * 2 ^ D * 2 ^ D * S64) (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hSDnat) hSDnat) hS64pos)) (le_of_lt hS64)
      have heq : cB * ((pre.covSumPM2VN : ℚ) / (S128 : ℚ)) =
          ((iv.xHi * iv.xHi * pre.covSumPM2VN : ℕ) : ℚ) / ((6 * 2 ^ D * 2 ^ D * S64 : ℕ) : ℚ) / (S64 : ℚ) := by
        unfold cB uHi S; push_cast; rw [hS128Eq]; ring
      rw [heq]; exact hcd
    dsimp only at hlin; rw [mul_div_assoc, mul_div_assoc] at hlin
    unfold covCellsLinUp; conv_rhs => rw [Nat.cast_add, add_div]
    linarith only [hlin, h1, h2]
  have hcANge : (cA.num.toNat * S64 + cA.den - 1) / cA.den ≤ cAN := by
    have hcALe : cA ≤ (cAN : ℚ) / (S64 : ℚ) := by
      have hm : cA ≤ ((cADivUUp : ℚ) / (S64 : ℚ)) * uHi := mul_le_mul_of_nonneg_right hcADivUUpLe huHiNN
      have hcd := div_le_div_of_nonneg_right (div_le_cdiv_nat (cADivUUp * iv.xHi) (2 ^ D) hSDnat) (le_of_lt hS64)
      have heq : ((cADivUUp : ℚ) / (S64 : ℚ)) * uHi = ((cADivUUp * iv.xHi : ℕ) : ℚ) / ((2 ^ D : ℕ) : ℚ) / (S64 : ℚ) := by
        unfold uHi S; push_cast; ring
      rw [heq] at hm; unfold cAN; exact le_trans hm hcd
    rw [← rat_nonneg_eq_div hcANN, div_le_div_iff₀ (by exact_mod_cast cA.den_pos) hS64] at hcALe
    have hnat : cA.num.toNat * S64 ≤ cAN * cA.den := by exact_mod_cast hcALe
    have h1 : cA.num.toNat * S64 + cA.den - 1 < (cAN + 1) * cA.den := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.add_pos_right _ cA.den_pos) Nat.one_pos) (Nat.add_le_add_right hnat cA.den)
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul cA.den_pos).mpr h1)
  have hcBNge : (cB.num.toNat * S64 + cB.den - 1) / cB.den ≤ cBN := by
    have hcBLe : cB ≤ (cBN : ℚ) / (S64 : ℚ) := by
      have hcd := div_le_div_of_nonneg_right (div_le_cdiv_nat (iv.xHi * iv.xHi * S64) (6 * 2 ^ D * 2 ^ D) (Nat.mul_pos (Nat.mul_pos (by omega) hSDnat) hSDnat)) (le_of_lt hS64)
      have heq : ((iv.xHi * iv.xHi * S64 : ℕ) : ℚ) / ((6 * 2 ^ D * 2 ^ D : ℕ) : ℚ) / (S64 : ℚ) = cB := by
        unfold cB uHi S; push_cast; field_simp
      rw [heq] at hcd; exact hcd
    rw [← rat_nonneg_eq_div hcBNN, div_le_div_iff₀ (by exact_mod_cast cB.den_pos) hS64] at hcBLe
    have hnat : cB.num.toNat * S64 ≤ cBN * cB.den := by exact_mod_cast hcBLe
    have h1 : cB.num.toNat * S64 + cB.den - 1 < (cBN + 1) * cB.den := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.add_pos_right _ cB.den_pos) Nat.one_pos) (Nat.add_le_add_right hnat cB.den)
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul cB.den_pos).mpr h1)
  have hcovPureMono : ∀ a1 a2 b1 b2 l, a1 ≤ a2 → b1 ≤ b2 → covCellsPureNat a1 b1 l ≤ covCellsPureNat a2 b2 l := by
    intro a1 a2 b1 b2 l ha hb
    induction l with
    | nil => exact le_rfl
    | cons t rest ih =>
        rcases t with ⟨pN, mN, mvN⟩
        simp only [covCellsPureNat]
        apply Nat.add_le_add _ ih
        apply Nat.mul_le_mul_left
        have h1 := Nat.mul_le_mul_right mN ha
        have h2 := Nat.mul_le_mul_right mvN hb
        exact min_le_min_right S128 (by omega : a1 * mN + b1 * mvN ≤ a2 * mN + b2 * mvN)
  have hCovCellsTightLe : covCellsOrig ≤ (ccTight : ℚ) / (S64 : ℚ) := by
    have h1 := covCells_le_pureNat hcANN hcBNN aux.covInfo hcovNN
    rw [← hCovInfoEq, hcovTrEq] at h1
    have h2 := hcovPureMono _ _ _ _ pre.covTriples hcANge hcBNge
    have h3 : (covCellsPureNat ((cA.num.toNat * S64 + cA.den - 1) / cA.den) ((cB.num.toNat * S64 + cB.den - 1) / cB.den) pre.covTriples : ℚ) / ((S128 : ℚ) * (S64 : ℚ)) ≤
        (covCellsPureNat cAN cBN pre.covTriples : ℚ) / ((S128 : ℚ) * (S64 : ℚ)) :=
      div_le_div_of_nonneg_right (by exact_mod_cast h2) (mul_nonneg (le_of_lt hS128) (le_of_lt hS64))
    have hcd := div_le_div_of_nonneg_right (div_le_cdiv_nat (covCellsPureNat cAN cBN pre.covTriples) S128 hS128pos) (le_of_lt hS64)
    have heq : (covCellsPureNat cAN cBN pre.covTriples : ℚ) / (S128 : ℚ) / (S64 : ℚ) =
        (covCellsPureNat cAN cBN pre.covTriples : ℚ) / ((S128 : ℚ) * (S64 : ℚ)) := by ring
    rw [heq] at hcd; unfold ccTight; exact le_trans (le_trans h1 h3) hcd
  exact ⟨hCovCellsLinLe, hCovCellsTightLe⟩

private theorem bellman_excTight_sound {D H b k a : ℕ}
    {envE : PoisEnvCert} {exactN6 : Option ExactN6Cert}
    {excTabs : List HingeTableCert} {aux : UnifiedFastAux} {pre : IvPrecomp} {iv : IntervalCert}
    {binE_div2uLo bLoUbUp excRest_div2uLo : ℕ} {bLoUb binE0 excRest : ℚ}
    (hH : D - H ≤ a * k) (hk4 : 4 ≤ k)
    (htailE : 0 < 1 - envE.tail) (h1tEPos : 0 < rLo64 (1 - envE.tail))
    (hn6nn : ExactN6NN2 exactN6)
    (hcellPE64 : (envE.cellP.map fun p => (p.num.toNat * S64 + p.den - 1) / p.den) = pre.cellPEN64)
    (hcellPE : envE.cellP.length = envE.cells.length)
    (hcellPnn : envE.cellP.all (fun p => decide (0 ≤ p)) = true)
    (hexcZip : allZipFast (fun (thr, hs) tab => decide (thr = tab.thr) && decide (hs.length = envE.cells.length) &&
        allZipFast (fun h ch => decide (h = ch.val)) hs tab.certs) aux.excVals excTabs = true)
    (hxLoPos : 0 < iv.xLo) (hexcIdx : iv.excIdx < aux.excVals.length)
    (hbStarNN : 0 ≤ (aux.excVals.getD iv.excIdx (0, [])).1)
    (hbStarLt : (aux.excVals.getD iv.excIdx (0, [])).1 < (2 : ℚ) ^ D)
    (hallLt : ((aux.excVals.getD iv.excIdx (0, [])).2.all fun h =>
        decide (0 ≤ h) && decide (h < (2 : ℚ) ^ D - (aux.excVals.getD iv.excIdx (0, [])).1)) = true)
    (hokN6 : okExactN6 D H k a (aux.excVals.getD iv.excIdx (0, [])).1 ((2 : ℚ) ^ D) exactN6 = true)
    (hbLoUbNN : 0 ≤ bLoUb) (hbLoUbUp : bLoUb ≤ (bLoUbUp : ℚ) / (S64 : ℚ))
    (hbinE_div : binE0 / (2 * ((iv.xLo : ℚ) / (2 : ℚ) ^ D)) ≤ (binE_div2uLo : ℚ) / (S64 : ℚ))
    (hexcRestUp : excRest / (2 * ((iv.xLo : ℚ) / (2 : ℚ) ^ D)) ≤ (excRest_div2uLo : ℚ) / (S64 : ℚ)) :
    let S : ℚ := (2 : ℚ) ^ D
    let uLo : ℚ := (iv.xLo : ℚ) / S
    let hbStar := (aux.excVals.getD iv.excIdx (0, [])).1
    let hs0 := (aux.excVals.getD iv.excIdx (0, [])).2
    let excCellsOrig := ((List.range envE.cells.length).map fun i =>
      let p := envE.cellP.getD i 0
      let h := ((excTabs.getD iv.excIdx ⟨0, []⟩).certs.getD i defChernoff).val
      let a0 := h / (S - (excTabs.getD iv.excIdx ⟨0, []⟩).thr)
      let lin := (iv.xLo : ℚ) * a0
      let expB := if lin / (1 - a0) < 16 then 1 - 1 / expUp (lin / (1 - a0)) 12 64 else 1
      p * (if lin ≤ expB then lin else expB)).sum
    let ecTightN := excCellsPureNat12 iv.xLo (S - hbStar).num.toNat (S - hbStar).den pre.cellPEN64 (hs0.map fun h => (h.num.toNat, h.den))
    let ecTight_div2uLo := (ecTightN * 2 ^ D + S96 * 2 * iv.xLo - 1) / (S96 * 2 * iv.xLo)
    let en6Tight := excN6ValTightN64 b (mkPrecomp0 D H k a) (2 ^ D) iv.xLo hbStar.num.toNat hbStar.den
      (S - hbStar).num.toNat (S - hbStar).den bLoUbUp binE_div2uLo exactN6
    ((bLoUb * excCellsOrig + excRest) / (1 - envE.tail) + binE0) / (2 * uLo) +
        excN6Val D H b k a iv.xLo hbStar bLoUb uLo binE0 exactN6 ≤
      ((divUp64 (mulUp64 bLoUbUp ecTight_div2uLo + excRest_div2uLo) (rLo64 (1 - envE.tail)) + binE_div2uLo + en6Tight : ℕ) : ℚ) / (S64 : ℚ) := by
  dsimp only
  have hS64 : (0 : ℚ) < (S64 : ℚ) := by rw [S64_cast]; positivity
  have hS96pos : 0 < S96 := by rw [S96_eq]; positivity
  have hSpos : (0 : ℚ) < (2 : ℚ) ^ D := by positivity
  set S : ℚ := (2 : ℚ) ^ D
  set uLo : ℚ := (iv.xLo : ℚ) / S
  have huLoPos : 0 < uLo := div_pos (by exact_mod_cast hxLoPos) hSpos
  have h1tELe : (rLo64 (1 - envE.tail) : ℚ) / (S64 : ℚ) ≤ 1 - envE.tail := rLo64_le (le_of_lt htailE)
  have h1tEPosQ : (0 : ℚ) < (rLo64 (1 - envE.tail) : ℚ) / (S64 : ℚ) := div_pos (by exact_mod_cast h1tEPos) hS64
  set hbStar := (aux.excVals.getD iv.excIdx (0, [])).1
  set hs0 := (aux.excVals.getD iv.excIdx (0, [])).2
  set excCellsOrig := ((List.range envE.cells.length).map fun i =>
    let p := envE.cellP.getD i 0
    let h := ((excTabs.getD iv.excIdx ⟨0, []⟩).certs.getD i defChernoff).val
    let a0 := h / (S - (excTabs.getD iv.excIdx ⟨0, []⟩).thr)
    let lin := (iv.xLo : ℚ) * a0
    let expB := if lin / (1 - a0) < 16 then 1 - 1 / expUp (lin / (1 - a0)) 12 64 else 1
    p * (if lin ≤ expB then lin else expB)).sum
  have hsbPos : 0 < S - hbStar := sub_pos.mpr hbStarLt
  have hexcTab := allZipFast_getD' (0, []) ⟨0, []⟩ hexcZip iv.excIdx hexcIdx
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hexcTab
  rcases hexcTab with ⟨⟨hthrEq, hhsLen⟩, hcertsZip⟩
  have hexcZipEq : excCellsOrig = sumZipFast (fun p h =>
      let a0 := h / (S - hbStar)
      let lin := (iv.xLo : ℚ) * a0
      let expB := if lin / (1 - a0) < 16 then 1 - 1 / expUp (lin / (1 - a0)) 12 64 else 1
      p * (if lin ≤ expB then lin else expB)) envE.cellP hs0 := by
    rw [← sumZipFast_eq_range' _ 0 0 envE.cellP hs0 envE.cells.length hcellPE hhsLen]
    unfold excCellsOrig; congr 1; apply List.map_congr_left; intro i hi; rw [List.mem_range] at hi
    have hch := allZipFast_getD' 0 defChernoff hcertsZip i (by omega)
    rw [decide_eq_true_eq] at hch
    dsimp only; rw [← hthrEq, ← hch]
  have hExcPure := excCells_le_pureNat (xLo := iv.xLo) hsbPos envE.cellP hs0 hcellPnn hallLt
  have h12 := excCellsPureNat_le_12 iv.xLo (S - hbStar).num.toNat (S - hbStar).den
    (envE.cellP.map fun p => (p.num.toNat * S64 + p.den - 1) / p.den) (hs0.map fun h => (h.num.toNat, h.den))
  rw [hcellPE64] at hExcPure h12
  set ecTightN := excCellsPureNat12 iv.xLo (S - hbStar).num.toNat (S - hbStar).den pre.cellPEN64 (hs0.map fun h => (h.num.toNat, h.den))
  have hecLe : excCellsOrig ≤ (ecTightN : ℚ) / ((S64 : ℚ) * (S96 : ℚ)) := by
    rw [hexcZipEq]
    exact le_trans hExcPure (div_le_div_of_nonneg_right (by exact_mod_cast h12) (by rw [S96_cast]; positivity))
  set ecTight_div2uLo := (ecTightN * 2 ^ D + S96 * 2 * iv.xLo - 1) / (S96 * 2 * iv.xLo)
  have hecDiv : excCellsOrig / (2 * uLo) ≤ (ecTight_div2uLo : ℚ) / (S64 : ℚ) := by
    have h1 := div_le_div_of_nonneg_right hecLe (by linarith only [huLoPos] : (0 : ℚ) ≤ 2 * uLo)
    have hcd := div_le_div_of_nonneg_right (div_le_cdiv_nat (ecTightN * 2 ^ D) (S96 * 2 * iv.xLo) (Nat.mul_pos (Nat.mul_pos hS96pos (by omega)) hxLoPos)) (le_of_lt hS64)
    have halg : ∀ (a c : ℚ), c ≠ 0 → a / ((S64 : ℚ) * (S96 : ℚ)) / (2 * ((iv.xLo : ℚ) / c)) =
        (a * c) / ((S96 : ℚ) * 2 * (iv.xLo : ℚ)) / (S64 : ℚ) := fun _ _ hc => by field_simp
    have heq : (ecTightN : ℚ) / ((S64 : ℚ) * (S96 : ℚ)) / (2 * uLo) =
        ((ecTightN * 2 ^ D : ℕ) : ℚ) / ((S96 * 2 * iv.xLo : ℕ) : ℚ) / (S64 : ℚ) := by
      unfold uLo; rw [halg _ S (ne_of_gt hSpos)]; unfold S; push_cast; rfl
    rw [heq] at h1; unfold ecTight_div2uLo; exact le_trans h1 hcd
  have hecOrigNN : 0 ≤ excCellsOrig := by
    rw [hexcZipEq]
    have hgo : ∀ ps hs, ps.all (fun p => decide (0 ≤ p)) = true →
        hs.all (fun h => decide (0 ≤ h) && decide (h < S - hbStar)) = true →
        0 ≤ sumZipFast (fun p h =>
          let a0 := h / (S - hbStar)
          let lin := (iv.xLo : ℚ) * a0
          let expB := if lin / (1 - a0) < 16 then 1 - 1 / expUp (lin / (1 - a0)) 12 64 else 1
          p * (if lin ≤ expB then lin else expB)) ps hs := by
      intro ps hs hps hhs
      induction ps generalizing hs with
      | nil => simp [sumZipFast]
      | cons p ps' ih =>
          cases hs with
          | nil => simp [sumZipFast]
          | cons h hs' =>
              simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hps hhs
              simp only [sumZipFast]
              have ht := (excTerm_le_pureNat (xLo := iv.xLo) hsbPos hhs.1.1 hhs.1.2).1
              exact add_nonneg (mul_nonneg hps.1 ht) (ih hs' hps.2 hhs.2)
    exact hgo envE.cellP hs0 hcellPnn hallLt
  have hterm1 : bLoUb * (excCellsOrig / (2 * uLo)) + excRest / (2 * uLo) ≤
      ((mulUp64 bLoUbUp ecTight_div2uLo + excRest_div2uLo : ℕ) : ℚ) / (S64 : ℚ) := by
    have hm := le_trans (mul_le_mul hbLoUbUp hecDiv (div_nonneg hecOrigNN (by linarith only [huLoPos])) (div_nonneg (Nat.cast_nonneg _) (le_of_lt hS64)))
      (mulUp64_ge bLoUbUp ecTight_div2uLo)
    conv_rhs => rw [Nat.cast_add, add_div]
    linarith only [hm, hexcRestUp]
  have hdivE : (bLoUb * excCellsOrig + excRest) / (1 - envE.tail) / (2 * uLo) ≤
      (divUp64 (mulUp64 bLoUbUp ecTight_div2uLo + excRest_div2uLo) (rLo64 (1 - envE.tail)) : ℚ) / (S64 : ℚ) := by
    have heq : (bLoUb * excCellsOrig + excRest) / (1 - envE.tail) / (2 * uLo) =
        (bLoUb * (excCellsOrig / (2 * uLo)) + excRest / (2 * uLo)) / (1 - envE.tail) := by ring
    rw [heq]
    exact le_trans (div_le_div_of_nonneg_right hterm1 (le_of_lt htailE))
      (le_trans (div_le_div_of_nonneg_left (div_nonneg (Nat.cast_nonneg _) (le_of_lt hS64)) h1tEPosQ h1tELe)
        (divUp64_ge (mulUp64 bLoUbUp ecTight_div2uLo + excRest_div2uLo) h1tEPos))
  have hen6 := excN6Val_le_tightN64 (b := b) hH hk4 hxLoPos hbStarNN hsbPos hbLoUbNN hbLoUbUp hbinE_div hn6nn hokN6
  have hsplit : ((bLoUb * excCellsOrig + excRest) / (1 - envE.tail) + binE0) / (2 * uLo) =
      (bLoUb * excCellsOrig + excRest) / (1 - envE.tail) / (2 * uLo) + binE0 / (2 * uLo) := by ring
  rw [hsplit]
  have hsum : ∀ (a1 a2 a3 : ℕ), ((a1 + a2 + a3 : ℕ) : ℚ) / (S64 : ℚ) = (a1 : ℚ) / (S64 : ℚ) + (a2 : ℚ) / (S64 : ℚ) + (a3 : ℚ) / (S64 : ℚ) := by
    intro a1 a2 a3; push_cast; ring
  rw [hsum]; linarith only [hdivE, hbinE_div, hen6]

private theorem bellman_p1_sound {D : ℕ}
    {envE : PoisEnvCert} {nearTabs p1Tabs : List HingeTableCert} {aux : UnifiedFastAux} {iv : IntervalCert}
    {SbinEUp binEUp meanPMulUp : ℕ} {binE0 : ℚ}
    (htailE : 0 < 1 - envE.tail) (h1tEPos : 0 < rLo64 (1 - envE.tail))
    (hrestProbNN : 0 ≤ envE.restProb) (hrestPNN : 0 ≤ envE.restP)
    (hnearNN : aux.nearSums.all (fun (_, s) => decide (0 ≤ s)) = true)
    (hp1NN : aux.p1Sums.all (fun (_, s) => decide (0 ≤ s)) = true)
    (hcellPE : envE.cellP.length = envE.cells.length)
    (hnearZip : allZipFast (fun (thr, s) tab => decide (thr = tab.thr) && decide (tab.certs.length = envE.cells.length) &&
        decide (s = sumZipFast (fun p ch => p * ch.val) envE.cellP tab.certs)) aux.nearSums nearTabs = true)
    (hp1Zip : allZipFast (fun (thr, s) tab => decide (thr = tab.thr) && decide (tab.certs.length = envE.cells.length) &&
        decide (s = sumZipFast (fun p ch => p * ch.val) envE.cellP tab.certs)) aux.p1Sums p1Tabs = true)
    (hp1ThrRawNN : 0 ≤ (aux.p1Sums.getD iv.p1Idx (0, 0)).1)
    (hbinE0NN : 0 ≤ binE0)
    (hSbinE : (2 : ℚ) ^ D * binE0 ≤ (SbinEUp : ℚ) / (S64 : ℚ))
    (hbinEUp : binE0 ≤ (binEUp : ℚ) / (S64 : ℚ))
    (hmeanPUp : envE.meanPTot / (1 - envE.tail) + (2 : ℚ) ^ D * binE0 ≤ (meanPMulUp : ℚ) / (S64 : ℚ)) :
    let S : ℚ := (2 : ℚ) ^ D
    let uHi : ℚ := (iv.xHi : ℚ) / S
    let useTabs0 := decide (iv.nearIdx < nearTabs.length) && decide (iv.p1Idx < p1Tabs.length) &&
      decide ((nearTabs.getD iv.nearIdx ⟨0, []⟩).thr = (p1Tabs.getD iv.p1Idx ⟨0, []⟩).thr)
    let useTabsF := decide (iv.nearIdx < aux.nearSums.length) && decide (iv.p1Idx < aux.p1Sums.length) &&
      decide ((aux.nearSums.getD iv.nearIdx (0, 0)).1 = (aux.p1Sums.getD iv.p1Idx (0, 0)).1)
    let p1Thr0 := if useTabs0 then (p1Tabs.getD iv.p1Idx ⟨0, []⟩).thr else 0
    let p1ThrUp := if useTabsF then rUp64 (aux.p1Sums.getD iv.p1Idx (0, 0)).1 else 0
    let uHi_p1Thr := (iv.xHi * p1ThrUp + 2 ^ D - 1) / 2 ^ D
    let p1Hinge0 := if useTabs0 then
        (((List.range envE.cells.length).map fun i => envE.cellP.getD i 0 * ((nearTabs.getD iv.nearIdx ⟨0, []⟩).certs.getD i defChernoff).val).sum +
          envE.restP) / (1 - envE.tail) + S * binE0
      else envE.meanPTot / (1 - envE.tail) + S * binE0
    let p1HingeUp := if useTabsF
      then divUp64 (rUp64 (aux.nearSums.getD iv.nearIdx (0, 0)).2 + (envE.restP.num.toNat * S64 + envE.restP.den - 1) / envE.restP.den) (rLo64 (1 - envE.tail)) + SbinEUp
      else meanPMulUp
    let p1Prob0 := if useTabs0 then
        (((List.range envE.cells.length).map fun i => envE.cellP.getD i 0 * ((p1Tabs.getD iv.p1Idx ⟨0, []⟩).certs.getD i defChernoff).val).sum +
          envE.restProb) / (1 - envE.tail) + binE0
      else 1
    let p1ProbUp := if useTabsF
      then divUp64 (rUp64 (aux.p1Sums.getD iv.p1Idx (0, 0)).2 + (envE.restProb.num.toNat * S64 + envE.restProb.den - 1) / envE.restProb.den) (rLo64 (1 - envE.tail)) + binEUp
      else S64
    uHi * p1Thr0 ≤ (uHi_p1Thr : ℚ) / (S64 : ℚ) ∧
    p1Hinge0 ≤ (p1HingeUp : ℚ) / (S64 : ℚ) ∧
    p1Prob0 ≤ (p1ProbUp : ℚ) / (S64 : ℚ) ∧
    0 ≤ p1Prob0 := by
  dsimp only
  have hS64 : (0 : ℚ) < (S64 : ℚ) := by rw [S64_cast]; positivity
  have hSDnat : 0 < 2 ^ D := by positivity
  set S : ℚ := (2 : ℚ) ^ D
  have hSpos : (0 : ℚ) < S := by positivity
  set uHi : ℚ := (iv.xHi : ℚ) / S
  have huHiNN : 0 ≤ uHi := div_nonneg (Nat.cast_nonneg _) (le_of_lt hSpos)
  have hNearLen : aux.nearSums.length = nearTabs.length := allZipFast_len' hnearZip
  have hP1Len : aux.p1Sums.length = p1Tabs.length := allZipFast_len' hp1Zip
  have h1tELe : (rLo64 (1 - envE.tail) : ℚ) / (S64 : ℚ) ≤ 1 - envE.tail := rLo64_le (le_of_lt htailE)
  have h1tEPosQ : (0 : ℚ) < (rLo64 (1 - envE.tail) : ℚ) / (S64 : ℚ) := div_pos (by exact_mod_cast h1tEPos) hS64
  have hrestPUp : envE.restP ≤ (((envE.restP.num.toNat * S64 + envE.restP.den - 1) / envE.restP.den : ℕ) : ℚ) / (S64 : ℚ) :=
    qToN64Up_ge_self hrestPNN
  have hrestProbUp : envE.restProb ≤ (((envE.restProb.num.toNat * S64 + envE.restProb.den - 1) / envE.restProb.den : ℕ) : ℚ) / (S64 : ℚ) :=
    qToN64Up_ge_self hrestProbNN
  have hUseTabsEq :
      (decide (iv.nearIdx < aux.nearSums.length) && decide (iv.p1Idx < aux.p1Sums.length) &&
        decide ((aux.nearSums.getD iv.nearIdx (0, 0)).1 = (aux.p1Sums.getD iv.p1Idx (0, 0)).1)) =
      (decide (iv.nearIdx < nearTabs.length) && decide (iv.p1Idx < p1Tabs.length) &&
        decide ((nearTabs.getD iv.nearIdx ⟨0, []⟩).thr = (p1Tabs.getD iv.p1Idx ⟨0, []⟩).thr)) := by
    rw [hNearLen, hP1Len]
    by_cases hn : iv.nearIdx < nearTabs.length
    · by_cases hp : iv.p1Idx < p1Tabs.length
      · have hne := allZipFast_getD' (0, 0) ⟨0, []⟩ hnearZip iv.nearIdx (by omega)
        have hpe := allZipFast_getD' (0, 0) ⟨0, []⟩ hp1Zip iv.p1Idx (by omega)
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hne hpe
        rw [hne.1.1, hpe.1.1]
      · simp [hn, hp]
    · simp [hn]
  set useTabs0 := decide (iv.nearIdx < nearTabs.length) && decide (iv.p1Idx < p1Tabs.length) &&
    decide ((nearTabs.getD iv.nearIdx ⟨0, []⟩).thr = (p1Tabs.getD iv.p1Idx ⟨0, []⟩).thr)
  set p1Thr0 := if useTabs0 then (p1Tabs.getD iv.p1Idx ⟨0, []⟩).thr else 0
  set p1ThrUp := if (decide (iv.nearIdx < aux.nearSums.length) && decide (iv.p1Idx < aux.p1Sums.length) &&
      decide ((aux.nearSums.getD iv.nearIdx (0, 0)).1 = (aux.p1Sums.getD iv.p1Idx (0, 0)).1))
    then rUp64 (aux.p1Sums.getD iv.p1Idx (0, 0)).1 else 0
  have hp1ThrUpLe : p1Thr0 ≤ (p1ThrUp : ℚ) / (S64 : ℚ) := by
    unfold p1Thr0 p1ThrUp; rw [hUseTabsEq]
    split_ifs with hu
    · simp only [useTabs0, Bool.and_eq_true, decide_eq_true_eq] at hu
      have hpe := allZipFast_getD' (0, 0) ⟨0, []⟩ hp1Zip iv.p1Idx (by omega)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpe
      rw [← hpe.1.1]; exact rUp64_ge hp1ThrRawNN
    · simp
  have huHiP1ThrUp : uHi * p1Thr0 ≤ (((iv.xHi * p1ThrUp + 2 ^ D - 1) / 2 ^ D : ℕ) : ℚ) / (S64 : ℚ) := by
    have h1 : uHi * p1Thr0 ≤ uHi * ((p1ThrUp : ℚ) / (S64 : ℚ)) := mul_le_mul_of_nonneg_left hp1ThrUpLe huHiNN
    have h2 := div_le_div_of_nonneg_right (div_le_cdiv_nat (iv.xHi * p1ThrUp) (2 ^ D) hSDnat) (le_of_lt hS64)
    have heq : ((iv.xHi * p1ThrUp : ℕ) : ℚ) / ((2 ^ D : ℕ) : ℚ) / (S64 : ℚ) = uHi * ((p1ThrUp : ℚ) / (S64 : ℚ)) := by
      unfold uHi S; push_cast; ring
    rw [heq] at h2; exact le_trans h1 h2
  have hp1HingeUpLe : (if useTabs0 then
        (((List.range envE.cells.length).map fun i => envE.cellP.getD i 0 * ((nearTabs.getD iv.nearIdx ⟨0, []⟩).certs.getD i defChernoff).val).sum +
          envE.restP) / (1 - envE.tail) + S * binE0
      else envE.meanPTot / (1 - envE.tail) + S * binE0) ≤
      ((if (decide (iv.nearIdx < aux.nearSums.length) && decide (iv.p1Idx < aux.p1Sums.length) &&
          decide ((aux.nearSums.getD iv.nearIdx (0, 0)).1 = (aux.p1Sums.getD iv.p1Idx (0, 0)).1))
        then divUp64 (rUp64 (aux.nearSums.getD iv.nearIdx (0, 0)).2 + (envE.restP.num.toNat * S64 + envE.restP.den - 1) / envE.restP.den) (rLo64 (1 - envE.tail)) + SbinEUp
        else meanPMulUp : ℕ) : ℚ) / (S64 : ℚ) := by
    rw [hUseTabsEq]
    split_ifs with hu
    · simp only [useTabs0, Bool.and_eq_true, decide_eq_true_eq] at hu
      have hne := allZipFast_getD' (0, 0) ⟨0, []⟩ hnearZip iv.nearIdx (by omega)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hne
      rw [sumZipFast_eq_range' (fun p (ch : ChernoffCert) => p * ch.val) 0 defChernoff
        envE.cellP (nearTabs.getD iv.nearIdx ⟨0, []⟩).certs envE.cells.length hcellPE hne.1.2, ← hne.2]
      have hnsNN : 0 ≤ (aux.nearSums.getD iv.nearIdx (0, 0)).2 := by
        rw [List.all_eq_true] at hnearNN
        have hmem : aux.nearSums.getD iv.nearIdx (0, 0) ∈ aux.nearSums := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
          exact List.getElem_mem _
        exact decide_eq_true_eq.mp (hnearNN _ hmem)
      have hnumLe : (aux.nearSums.getD iv.nearIdx (0, 0)).2 + envE.restP ≤
          ((rUp64 (aux.nearSums.getD iv.nearIdx (0, 0)).2 + (envE.restP.num.toNat * S64 + envE.restP.den - 1) / envE.restP.den : ℕ) : ℚ) / (S64 : ℚ) := by
        conv_rhs => rw [Nat.cast_add, add_div]
        exact add_le_add (rUp64_ge hnsNN) hrestPUp
      have hdiv1 : ((aux.nearSums.getD iv.nearIdx (0, 0)).2 + envE.restP) / (1 - envE.tail) ≤
          (((rUp64 (aux.nearSums.getD iv.nearIdx (0, 0)).2 + (envE.restP.num.toNat * S64 + envE.restP.den - 1) / envE.restP.den : ℕ) : ℚ) / (S64 : ℚ)) /
            ((rLo64 (1 - envE.tail) : ℚ) / (S64 : ℚ)) :=
        le_trans (div_le_div_of_nonneg_right hnumLe (le_of_lt htailE))
          (div_le_div_of_nonneg_left (div_nonneg (Nat.cast_nonneg _) (le_of_lt hS64)) h1tEPosQ h1tELe)
      have hdiv2 := divUp64_ge (rUp64 (aux.nearSums.getD iv.nearIdx (0, 0)).2 + (envE.restP.num.toNat * S64 + envE.restP.den - 1) / envE.restP.den) h1tEPos
      conv_rhs => rw [Nat.cast_add, add_div]
      exact add_le_add (le_trans hdiv1 hdiv2) hSbinE
    · exact hmeanPUp
  have hp1ProbUpLe : (if useTabs0 then
        (((List.range envE.cells.length).map fun i => envE.cellP.getD i 0 * ((p1Tabs.getD iv.p1Idx ⟨0, []⟩).certs.getD i defChernoff).val).sum +
          envE.restProb) / (1 - envE.tail) + binE0
      else 1) ≤
      ((if (decide (iv.nearIdx < aux.nearSums.length) && decide (iv.p1Idx < aux.p1Sums.length) &&
          decide ((aux.nearSums.getD iv.nearIdx (0, 0)).1 = (aux.p1Sums.getD iv.p1Idx (0, 0)).1))
        then divUp64 (rUp64 (aux.p1Sums.getD iv.p1Idx (0, 0)).2 + (envE.restProb.num.toNat * S64 + envE.restProb.den - 1) / envE.restProb.den) (rLo64 (1 - envE.tail)) + binEUp
        else S64 : ℕ) : ℚ) / (S64 : ℚ) := by
    rw [hUseTabsEq]
    split_ifs with hu
    · simp only [useTabs0, Bool.and_eq_true, decide_eq_true_eq] at hu
      have hpe := allZipFast_getD' (0, 0) ⟨0, []⟩ hp1Zip iv.p1Idx (by omega)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpe
      rw [sumZipFast_eq_range' (fun p (ch : ChernoffCert) => p * ch.val) 0 defChernoff
        envE.cellP (p1Tabs.getD iv.p1Idx ⟨0, []⟩).certs envE.cells.length hcellPE hpe.1.2, ← hpe.2]
      have hpsNN : 0 ≤ (aux.p1Sums.getD iv.p1Idx (0, 0)).2 := by
        rw [List.all_eq_true] at hp1NN
        have hmem : aux.p1Sums.getD iv.p1Idx (0, 0) ∈ aux.p1Sums := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
          exact List.getElem_mem _
        exact decide_eq_true_eq.mp (hp1NN _ hmem)
      have hnumLe : (aux.p1Sums.getD iv.p1Idx (0, 0)).2 + envE.restProb ≤
          ((rUp64 (aux.p1Sums.getD iv.p1Idx (0, 0)).2 + (envE.restProb.num.toNat * S64 + envE.restProb.den - 1) / envE.restProb.den : ℕ) : ℚ) / (S64 : ℚ) := by
        conv_rhs => rw [Nat.cast_add, add_div]
        exact add_le_add (rUp64_ge hpsNN) hrestProbUp
      have hdiv1 : ((aux.p1Sums.getD iv.p1Idx (0, 0)).2 + envE.restProb) / (1 - envE.tail) ≤
          (((rUp64 (aux.p1Sums.getD iv.p1Idx (0, 0)).2 + (envE.restProb.num.toNat * S64 + envE.restProb.den - 1) / envE.restProb.den : ℕ) : ℚ) / (S64 : ℚ)) /
            ((rLo64 (1 - envE.tail) : ℚ) / (S64 : ℚ)) :=
        le_trans (div_le_div_of_nonneg_right hnumLe (le_of_lt htailE))
          (div_le_div_of_nonneg_left (div_nonneg (Nat.cast_nonneg _) (le_of_lt hS64)) h1tEPosQ h1tELe)
      have hdiv2 := divUp64_ge (rUp64 (aux.p1Sums.getD iv.p1Idx (0, 0)).2 + (envE.restProb.num.toNat * S64 + envE.restProb.den - 1) / envE.restProb.den) h1tEPos
      conv_rhs => rw [Nat.cast_add, add_div]
      exact add_le_add (le_trans hdiv1 hdiv2) hbinEUp
    · rw [div_self (ne_of_gt hS64)]
  have hp1ProbNN0 : 0 ≤ (if useTabs0 then
        (((List.range envE.cells.length).map fun i => envE.cellP.getD i 0 * ((p1Tabs.getD iv.p1Idx ⟨0, []⟩).certs.getD i defChernoff).val).sum +
          envE.restProb) / (1 - envE.tail) + binE0
      else 1) := by
    split_ifs with hu
    · simp only [useTabs0, Bool.and_eq_true, decide_eq_true_eq] at hu
      have hpe := allZipFast_getD' (0, 0) ⟨0, []⟩ hp1Zip iv.p1Idx (by omega)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpe
      rw [sumZipFast_eq_range' (fun p (ch : ChernoffCert) => p * ch.val) 0 defChernoff
        envE.cellP (p1Tabs.getD iv.p1Idx ⟨0, []⟩).certs envE.cells.length hcellPE hpe.1.2, ← hpe.2]
      have hpsNN : 0 ≤ (aux.p1Sums.getD iv.p1Idx (0, 0)).2 := by
        rw [List.all_eq_true] at hp1NN
        have hmem : aux.p1Sums.getD iv.p1Idx (0, 0) ∈ aux.p1Sums := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
          exact List.getElem_mem _
        exact decide_eq_true_eq.mp (hp1NN _ hmem)
      exact add_nonneg (div_nonneg (add_nonneg hpsNN hrestProbNN) (le_of_lt htailE)) hbinE0NN
    · norm_num
  exact ⟨huHiP1ThrUp, hp1HingeUpLe, hp1ProbUpLe, hp1ProbNN0⟩

private theorem bellman_wmin_sound {D v xHi : ℕ}
    (h2xHi : 2 * xHi < 2 ^ D) (h2xHi16 : 2 * xHi < 16 * (2 ^ D - xHi - 1))
    (hvLtS : v + 1 < 2 ^ D) (hCCLtN : xHi * (v + 1) < 16 * (2 ^ D - (v + 1))) :
    let S : ℚ := (2 : ℚ) ^ D
    let wMinArg : ℚ := (2 * (xHi : ℚ)) / (S - (xHi : ℚ) - 1)
    let wMinLo := S128 / expUpN S64 S64m1 (2 * xHi) (2 ^ D - xHi - 1) 10
    let ccArg : ℚ := ((xHi : ℚ) * ((v + 1 : ℕ) : ℚ)) / (S - ((v + 1 : ℕ) : ℚ))
    let ccLo := S128 / expUpN S64 S64m1 (xHi * (v + 1)) (2 ^ D - (v + 1)) 10
    let pfLo := ((2 ^ D - xHi - 1) * S64) / (2 ^ D - xHi)
    let pfLoExact : ℚ := 1 - 1 / (S - (xHi : ℚ))
    (wMinLo : ℚ) / (S64 : ℚ) ≤ 1 / expUp wMinArg 10 64 ∧
    ccArg < 16 ∧
    (ccLo : ℚ) / (S64 : ℚ) ≤ 1 / expUp ccArg 10 64 ∧
    (pfLo : ℚ) / (S64 : ℚ) ≤ pfLoExact ∧
    0 ≤ pfLoExact ∧
    (((wMinLo * pfLo) / S64 : ℕ) : ℚ) / (S64 : ℚ) ≤ (1 / expUp wMinArg 10 64) * pfLoExact := by
  dsimp only
  have hS64 : (0 : ℚ) < (S64 : ℚ) := by rw [S64_cast]; positivity
  have hS64pos : 0 < S64 := by rw [S64_eq]; positivity
  have hS128Eq : (S128 : ℚ) = (S64 : ℚ) * (S64 : ℚ) := by rw [S128_cast, S64_cast]; ring
  set S : ℚ := (2 : ℚ) ^ D
  have hccDenPos : 0 < 2 ^ D - (v + 1) := by omega
  have hwDenPos : 0 < 2 ^ D - xHi - 1 := by omega
  set wMinArg : ℚ := (2 * (xHi : ℚ)) / (S - (xHi : ℚ) - 1)
  have hwArgEq : wMinArg = ((2 * xHi : ℕ) : ℚ) / ((2 ^ D - xHi - 1 : ℕ) : ℚ) := by
    unfold wMinArg S; rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ D - xHi), Nat.cast_sub (by omega : xHi ≤ 2 ^ D)]; push_cast; ring
  have hwMinUpLe : expUp wMinArg 10 64 ≤ (expUpN S64 S64m1 (2 * xHi) (2 ^ D - xHi - 1) 10 : ℚ) / (S64 : ℚ) := by
    have h := expUp_le_expUpN 64 hwDenPos (le_of_eq hwArgEq) (by omega : 2 * xHi < (2 ^ D - xHi - 1) * 2 ^ 10)
    rwa [← S64m1_eq, ← S64_eq, ← S64_cast] at h
  set wMinUpN := expUpN S64 S64m1 (2 * xHi) (2 ^ D - xHi - 1) 10
  have hwMinGe1 : (1 : ℚ) ≤ expUp wMinArg 10 64 :=
    expUp_ge_one wMinArg 10 64 (by rw [hwArgEq]; positivity)
      (by rw [hwArgEq, div_lt_iff₀ (by exact_mod_cast hwDenPos)]
          have hlt : 2 * xHi < (2 ^ D - xHi - 1) * 2 ^ 10 := by omega
          have hq : ((2 * xHi : ℕ) : ℚ) < (((2 ^ D - xHi - 1) * 2 ^ 10 : ℕ) : ℚ) := by exact_mod_cast hlt
          push_cast at hq ⊢; linarith only [hq])
  have hwMinUpPos : 0 < wMinUpN := by
    have h1 : (1 : ℚ) ≤ (wMinUpN : ℚ) / (S64 : ℚ) := le_trans hwMinGe1 hwMinUpLe
    rw [le_div_iff₀ hS64, one_mul] at h1
    have : (0 : ℚ) < (wMinUpN : ℚ) := by linarith only [h1, hS64]
    exact_mod_cast this
  set wMinLo := S128 / wMinUpN
  have hwMinLoLe : (wMinLo : ℚ) / (S64 : ℚ) ≤ 1 / expUp wMinArg 10 64 := by
    have h1 := div_le_div_of_nonneg_right (nat_div_le_div S128 wMinUpN hwMinUpPos) (le_of_lt hS64)
    have h2 := one_div_le_one_div_of_le (by linarith only [hwMinGe1] : (0 : ℚ) < expUp wMinArg 10 64) hwMinUpLe
    have heq : (S128 : ℚ) / (wMinUpN : ℚ) / (S64 : ℚ) = 1 / ((wMinUpN : ℚ) / (S64 : ℚ)) := by
      have hwQ : (0 : ℚ) < (wMinUpN : ℚ) := by exact_mod_cast hwMinUpPos
      rw [hS128Eq]; field_simp
    linarith only [h1, h2, heq]
  set ccArg : ℚ := ((xHi : ℚ) * ((v + 1 : ℕ) : ℚ)) / (S - ((v + 1 : ℕ) : ℚ))
  have hccArgEq : ccArg = ((xHi * (v + 1) : ℕ) : ℚ) / ((2 ^ D - (v + 1) : ℕ) : ℚ) := by
    unfold ccArg S; rw [Nat.cast_sub (le_of_lt hvLtS)]; push_cast; ring
  have hCCLt : ccArg < 16 := by
    rw [hccArgEq, div_lt_iff₀ (by exact_mod_cast hccDenPos)]; exact_mod_cast hCCLtN
  have hCCUpLe : expUp ccArg 10 64 ≤ (expUpN S64 S64m1 (xHi * (v + 1)) (2 ^ D - (v + 1)) 10 : ℚ) / (S64 : ℚ) := by
    have h := expUp_le_expUpN 64 hccDenPos (le_of_eq hccArgEq) (by omega : xHi * (v + 1) < (2 ^ D - (v + 1)) * 2 ^ 10)
    rwa [← S64m1_eq, ← S64_eq, ← S64_cast] at h
  set ccUpN := expUpN S64 S64m1 (xHi * (v + 1)) (2 ^ D - (v + 1)) 10
  have hCCGe1 : (1 : ℚ) ≤ expUp ccArg 10 64 :=
    expUp_ge_one ccArg 10 64 (by rw [hccArgEq]; positivity) (lt_trans hCCLt (by norm_num))
  have hccUpPos : 0 < ccUpN := by
    have h1 : (1 : ℚ) ≤ (ccUpN : ℚ) / (S64 : ℚ) := le_trans hCCGe1 hCCUpLe
    rw [le_div_iff₀ hS64, one_mul] at h1
    have : (0 : ℚ) < (ccUpN : ℚ) := by linarith only [h1, hS64]
    exact_mod_cast this
  set ccLo := S128 / ccUpN
  have hCCLoLe : (ccLo : ℚ) / (S64 : ℚ) ≤ 1 / expUp ccArg 10 64 := by
    have h1 := div_le_div_of_nonneg_right (nat_div_le_div S128 ccUpN hccUpPos) (le_of_lt hS64)
    have h2 := one_div_le_one_div_of_le (by linarith only [hCCGe1] : (0 : ℚ) < expUp ccArg 10 64) hCCUpLe
    have heq : (S128 : ℚ) / (ccUpN : ℚ) / (S64 : ℚ) = 1 / ((ccUpN : ℚ) / (S64 : ℚ)) := by
      have hcQ : (0 : ℚ) < (ccUpN : ℚ) := by exact_mod_cast hccUpPos
      rw [hS128Eq]; field_simp
    linarith only [h1, h2, heq]
  set pfLo := ((2 ^ D - xHi - 1) * S64) / (2 ^ D - xHi)
  set pfLoExact : ℚ := 1 - 1 / (S - (xHi : ℚ))
  have hpfLoLe : (pfLo : ℚ) / (S64 : ℚ) ≤ pfLoExact := by
    have hdenP : 0 < 2 ^ D - xHi := by omega
    have h1 := div_le_div_of_nonneg_right (nat_div_le_div ((2 ^ D - xHi - 1) * S64) (2 ^ D - xHi) hdenP) (le_of_lt hS64)
    have heq : (((2 ^ D - xHi - 1) * S64 : ℕ) : ℚ) / ((2 ^ D - xHi : ℕ) : ℚ) / (S64 : ℚ) = pfLoExact := by
      unfold pfLoExact S
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 ^ D - xHi), Nat.cast_sub (by omega : xHi ≤ 2 ^ D)]
      have hgt : (0 : ℚ) < (2 : ℚ) ^ D - (xHi : ℚ) := by
        have : (xHi : ℚ) < (2 : ℚ) ^ D := by exact_mod_cast (by omega : xHi < 2 ^ D)
        linarith only [this]
      push_cast; field_simp
    rwa [heq] at h1
  have hpfLoExactNN : 0 ≤ pfLoExact := le_trans (div_nonneg (Nat.cast_nonneg _) (le_of_lt hS64)) hpfLoLe
  have hwpfLoLe : (((wMinLo * pfLo) / S64 : ℕ) : ℚ) / (S64 : ℚ) ≤ (1 / expUp wMinArg 10 64) * pfLoExact := by
    have h1 := div_le_div_of_nonneg_right (nat_div_le_div (wMinLo * pfLo) S64 hS64pos) (le_of_lt hS64)
    have heq : ((wMinLo * pfLo : ℕ) : ℚ) / (S64 : ℚ) / (S64 : ℚ) = ((wMinLo : ℚ) / (S64 : ℚ)) * ((pfLo : ℚ) / (S64 : ℚ)) := by
      push_cast; ring
    rw [heq] at h1
    exact le_trans h1 (mul_le_mul hwMinLoLe hpfLoLe (div_nonneg (Nat.cast_nonneg _) (le_of_lt hS64)) (by linarith only [hwMinGe1, hwMinLoLe, div_nonneg (Nat.cast_nonneg wMinLo) (le_of_lt hS64)]))
  exact ⟨hwMinLoLe, hCCLt, hCCLoLe, hpfLoLe, hpfLoExactNN, hwpfLoLe⟩

private theorem checkIvFast3Bellman_sound {D v H b k a N : ℕ}
    {envE envD : PoisEnvCert} {exactN6 : Option ExactN6Cert}
    {excTabs nearTabs p1Tabs : List HingeTableCert}
    {deltaCands : List DeltaCandCert} {aux : UnifiedFastAux} {pre : IvPrecomp}
    {iv : IntervalCert} {ca1 ca2 : IvCache3}
    (hH : D - H ≤ a * k) (hk4 : 4 ≤ k)
    (hrSorted : rGridSorted aux.rGrid = true)
    (hpDnn : envD.cellPLo.all (fun p => decide (0 ≤ p)) = true)
    (hcovNN : aux.covInfo.all (fun (p, m, v) => decide (0 ≤ p) && decide (0 ≤ m) && decide (0 ≤ m * m + v)) = true)
    (htailE : 0 < 1 - envE.tail) (htailD : 0 < 1 - envD.tail)
    (h1tEPos : 0 < rLo64 (1 - envE.tail)) (h1tDPos : 0 < rLo64 (1 - envD.tail))
    (hrestProbNN : 0 ≤ envE.restProb) (hrestPNN : 0 ≤ envE.restP) (_hmeanPNN : 0 ≤ envE.meanPTot)
    (htailDNN : 0 ≤ envD.tail)
    (hnearNN : aux.nearSums.all (fun (_, s) => decide (0 ≤ s)) = true)
    (hp1NN : aux.p1Sums.all (fun (_, s) => decide (0 ≤ s)) = true)
    (hn6nn : ExactN6NN2 exactN6)
    (hnR30 : aux.rGrid.length ≤ 30)
    (hdcN : checkDcTreeN aux.dcTree pre.dcTreeN = true)
    (hsumCov : sumCovTriples (mkCovTriples aux.covInfo) = (pre.covSumPMN, pre.covSumPM2VN))
    (hcovTrEq : mkCovTriples aux.covInfo = pre.covTriples)
    (hcellPE64 : (envE.cellP.map fun p => (p.num.toNat * S64 + p.den - 1) / p.den) = pre.cellPEN64)
    (hcellPD64 : (envD.cellPLo.map fun p => (p.num.toNat * S64) / p.den) = pre.cellPLoN64)
    (hrGridEq : (aux.rGrid.map fun r => (r.num.toNat, r.den)) = pre.rGridPairs)
    (hdcLen : aux.dcLen = deltaCands.length)
    (hcellPE : envE.cellP.length = envE.cells.length)
    (hcellPnn : envE.cellP.all (fun p => decide (0 ≤ p)) = true)
    (hcellPD : envD.cellPLo.length = envD.cells.length)
    (hexcZip : allZipFast (fun (thr, hs) tab => decide (thr = tab.thr) && decide (hs.length = envE.cells.length) &&
        allZipFast (fun h ch => decide (h = ch.val)) hs tab.certs) aux.excVals excTabs = true)
    (hnearZip : allZipFast (fun (thr, s) tab => decide (thr = tab.thr) && decide (tab.certs.length = envE.cells.length) &&
        decide (s = sumZipFast (fun p ch => p * ch.val) envE.cellP tab.certs)) aux.nearSums nearTabs = true)
    (hp1Zip : allZipFast (fun (thr, s) tab => decide (thr = tab.thr) && decide (tab.certs.length = envE.cells.length) &&
        decide (s = sumZipFast (fun p ch => p * ch.val) envE.cellP tab.certs)) aux.p1Sums p1Tabs = true)
    (hcovInfo : checkCovInfo D H b k a envE envE.cellP envE.cells aux.covInfo = true)
    (hwf : aux.dcTree.checkWf = some deltaCands.length)
    (hdcZip : allZipFast (fun (c, rIdx, kVal) dc => decide (c = dc.cellIdx) && decide (rIdx < aux.rGrid.length) &&
        decide (aux.rGrid.getD rIdx 0 = dc.rEff) &&
        decide (kVal = if dc.pCut.val ≤ 1 then 1 - dc.pCut.val else 0)) aux.dcTree.toList deltaCands = true)
    (hBell : iv.useBellman = true)
    (hxLo1 : 1 ≤ iv.xLo) (hxLoHi : iv.xLo ≤ iv.xHi) (h2xHi : 2 * iv.xHi < 2 ^ D)
    (hexcIdx : iv.excIdx < aux.excVals.length)
    (hbStarNN : 0 ≤ (aux.excVals.getD iv.excIdx (0, [])).1)
    (hbStarLt : (aux.excVals.getD iv.excIdx (0, [])).1 < (2 : ℚ) ^ D)
    (hallLt : ((aux.excVals.getD iv.excIdx (0, [])).2.all fun h =>
        decide (0 ≤ h) && decide (h < (2 : ℚ) ^ D - (aux.excVals.getD iv.excIdx (0, [])).1)) = true)
    (hokN6 : okExactN6 D H k a (aux.excVals.getD iv.excIdx (0, [])).1 ((2 : ℚ) ^ D) exactN6 = true)
    (h2xHi16 : 2 * iv.xHi < 16 * (2 ^ D - iv.xHi - 1))
    {binE_div2uLo SbinEUp binEUp binDUp bLoUbUp lossUp excRest_div2uLo excRatLinUp meanPMulUp bHiUp bHiLo gNewUp price2Up targetLo : ℕ} :
    let S : ℚ := (2 : ℚ) ^ D
    let uLo : ℚ := (iv.xLo : ℚ) / S
    let uHi : ℚ := (iv.xHi : ℚ) / S
    let Mscan := scanMb H b
    let lmaxHi := lmaxB H b iv.xHi
    let denHi : ℚ := S - ((iv.xHi + 2 ^ 32 + (Mscan - 1) * lmaxHi : ℕ) : ℚ)
    let lwHi : ℚ := (2 * (Mscan : ℚ) - 1) / ((Mscan : ℚ) * denHi)
    let xlw := (iv.xHi : ℚ) * lwHi
    let rTilt := binTilt D iv.xHi
    let binE0 := expUp (((rTilt - 1 : ℕ) : ℚ) * xlw) 12 64 / (rTilt : ℚ) ^ (envE.kMax + 1)
    let binD0 := expUp (((rTilt - 1 : ℕ) : ℚ) * xlw) 12 64 / (rTilt : ℚ) ^ (envD.kMax + 1)
    let bLoUb := (1 - uLo) / expLow uLo 16 64
    let hbStar := (aux.excVals.getD iv.excIdx (0, [])).1
    let hs0 := (aux.excVals.getD iv.excIdx (0, [])).2
    let excRest := if bLoUb * envE.restProb ≤ uLo * envE.restP then bLoUb * envE.restProb else uLo * envE.restP
    let excCellsOrig := ((List.range envE.cells.length).map fun i =>
      let p := envE.cellP.getD i 0
      let h := ((excTabs.getD iv.excIdx ⟨0, []⟩).certs.getD i defChernoff).val
      let a0 := h / (S - (excTabs.getD iv.excIdx ⟨0, []⟩).thr)
      let lin := (iv.xLo : ℚ) * a0
      let expB := if lin / (1 - a0) < 16 then 1 - 1 / expUp (lin / (1 - a0)) 12 64 else 1
      p * (if lin ≤ expB then lin else expB)).sum
    0 ≤ binE0 →
    0 ≤ binD0 →
    binE0 / (2 * uLo) ≤ (binE_div2uLo : ℚ) / (S64 : ℚ) →
    S * binE0 ≤ (SbinEUp : ℚ) / (S64 : ℚ) →
    binE0 ≤ (binEUp : ℚ) / (S64 : ℚ) →
    binD0 ≤ (binDUp : ℚ) / (S64 : ℚ) →
    0 ≤ bLoUb →
    bLoUb ≤ (bLoUbUp : ℚ) / (S64 : ℚ) →
    (1 - iv.bLo) / (2 * uLo) ≤ (lossUp : ℚ) / (S64 : ℚ) →
    excRest / (2 * uLo) ≤ (excRest_div2uLo : ℚ) / (S64 : ℚ) →
    ((bLoUb * excCellsOrig + excRest) / (1 - envE.tail) + binE0) / (2 * uLo) +
        excN6Val D H b k a iv.xLo hbStar bLoUb uLo binE0 exactN6 ≤ (excRatLinUp : ℚ) / (S64 : ℚ) →
    envE.meanPTot / (1 - envE.tail) + S * binE0 ≤ (meanPMulUp : ℚ) / (S64 : ℚ) →
    iv.bHi ≤ (bHiUp : ℚ) / (S64 : ℚ) →
    (bHiLo : ℚ) / (S64 : ℚ) ≤ iv.bHi →
    (lwHi / 2) * ((envE.meanPTot / (1 - envE.tail) + S * binE0) * (1 + ((k + 1 : ℕ) : ℚ) * (iv.bHi / 1561))) ≤ (gNewUp : ℚ) / (S64 : ℚ) →
    (uHi * lwHi / 2) * (envE.meanPTot / (1 - envE.tail) + S * binE0) ≤ (price2Up : ℚ) / (S64 : ℚ) →
    (targetLo : ℚ) / (S64 : ℚ) ≤ (1 - 1 / (2 : ℚ) ^ 40) * (1 + 1 / (iv.xHi : ℚ)) →
    (decide (1 ≤ iv.xLo) && decide (iv.xLo ≤ iv.xHi) && decide (2 * iv.xHi < 2 ^ D) &&
     decide (iv.xHi + 2 ^ 32 + (Mscan - 1) * lmaxHi + (2 * Mscan - 1) ≤ 2 ^ D) &&
     decide (((rTilt - 1 : ℕ) : ℚ) * xlw < 4096) &&
     decide ((2 * (iv.xHi : ℚ)) / (S - (iv.xHi : ℚ) - 1) < 16) &&
     decide (iv.excIdx < excTabs.length) &&
     decide (0 ≤ hbStar) && decide (hbStar < S) &&
     decide (0 ≤ hbStar / (1 - hbStar / S) - 1) &&
     decide (uLo * (hbStar / (1 - hbStar / S) - 1) < 16) &&
     (decide (hbStar / (1 - hbStar / S) - 1 ≤ 1) ||
       decide ((1 - uLo) * expUp (uLo * (hbStar / (1 - hbStar / S) - 1)) 14 64 ≤ 1)) &&
     decide (0 ≤ iv.bLo) &&
     (decide (iv.bLo ≤ (1 - uLo) * (1 - uLo)) ||
       (decide ((iv.xLo : ℚ) / (S - 1) < 16) && decide (iv.bLo * expUp ((iv.xLo : ℚ) / (S - 1)) 14 64 ≤ 1 - uLo))) &&
     decide (0 ≤ iv.bHi) &&
     (decide (iv.bHi ≤ (1 - 1 / S) * (1 - uHi) * (1 - uHi)) ||
       (decide ((iv.xHi : ℚ) / (S - 1) < 16) && decide (iv.bHi * expUp ((iv.xHi : ℚ) / (S - 1)) 14 64 ≤ (1 - 1 / S) * (1 - uHi)))) &&
     ((List.range envE.cells.length).all fun i =>
       decide (((excTabs.getD iv.excIdx ⟨0, []⟩).certs.getD i defChernoff).val < S - hbStar)) &&
     okExactN6 D H k a hbStar S exactN6) = true →
    IvCache3Valid D H k a envE envD exactN6 aux pre ca1 →
    checkIvFast3Bellman D v H b k N (mkPrecomp0 D H k a) envE envD exactN6 aux pre
      (2 ^ D) Mscan aux.rGrid.length (((2 * 2 ^ (H - b) - 1) * S64 + 2 ^ (H - b) - 1) / 2 ^ (H - b))
      (rLo64 (1 - envE.tail)) (rLo64 (1 - envD.tail)) (rUp64 (1 - envD.tail)) (rUp64 envD.tail)
      envE.restProb.num.toNat envE.restProb.den envE.restP.num.toNat envE.restP.den
      iv lmaxHi binE_div2uLo SbinEUp binEUp binDUp
      hbStar.num.toNat hbStar.den (S - hbStar).num.toNat (S - hbStar).den
      (hs0.map fun h => (h.num.toNat, h.den))
      bLoUbUp lossUp excRest_div2uLo excRatLinUp meanPMulUp bHiUp bHiLo gNewUp price2Up targetLo ca1 = some ca2 →
    checkInterval D v H b k a N envE envD exactN6 excTabs nearTabs p1Tabs deltaCands iv = true ∧
    IvCache3Valid D H k a envE envD exactN6 aux pre ca2 := by
  intro S uLo uHi Mscan lmaxHi denHi lwHi xlw rTilt binE0 binD0 bLoUb hbStar hs0 excRest excCellsOrig
    hbinE0NN hbinD0NN hbinE_div hSbinE hbinEUp hbinDUp hbLoUbNN hbLoUbUp hlossUp hexcRestUp hexcRatLinUp hmeanPUp
    hbHiUp hbHiLo hgNewUp hprice2Up htargetLo hOkCommonOrig hca1 hok
  have hS64 : (0 : ℚ) < (S64 : ℚ) := by rw [S64_cast]; positivity
  have hS64pos : 0 < S64 := by rw [S64_eq]; positivity
  have hS96 : (0 : ℚ) < (S96 : ℚ) := by rw [S96_cast]; positivity
  have hS128 : (0 : ℚ) < (S128 : ℚ) := by rw [S128_cast]; positivity
  have hS128Eq : (S128 : ℚ) = (S64 : ℚ) * (S64 : ℚ) := by rw [S128_cast, S64_cast]; ring
  have hSpos : (0 : ℚ) < S := by positivity
  have hSDnat : 0 < 2 ^ D := by positivity
  have hxLoPos : 0 < iv.xLo := by omega
  have hxHiPos : 0 < iv.xHi := by omega
  have huLoPos : 0 < uLo := div_pos (by exact_mod_cast hxLoPos) hSpos
  have huHiNN : 0 ≤ uHi := by positivity
  have hNearLen : aux.nearSums.length = nearTabs.length := allZipFast_len' hnearZip
  have hP1Len : aux.p1Sums.length = p1Tabs.length := allZipFast_len' hp1Zip
  have hExcLen : aux.excVals.length = excTabs.length := allZipFast_len' hexcZip
  unfold checkIvFast3Bellman at hok; dsimp only at hok
  have ⟨hCCOk, hok⟩ := ite_not_none_eq_some hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hCCOk
  rcases hCCOk with ⟨hvLtS, hCCLtN⟩
  set wMinArg : ℚ := (2 * (iv.xHi : ℚ)) / (S - (iv.xHi : ℚ) - 1)
  set wMinLo := S128 / expUpN S64 S64m1 (2 * iv.xHi) (2 ^ D - iv.xHi - 1) 10
  set ccArg : ℚ := ((iv.xHi : ℚ) * ((v + 1 : ℕ) : ℚ)) / (S - ((v + 1 : ℕ) : ℚ))
  set ccLo := S128 / expUpN S64 S64m1 (iv.xHi * (v + 1)) (2 ^ D - (v + 1)) 10
  set pfLo := ((2 ^ D - iv.xHi - 1) * S64) / (2 ^ D - iv.xHi)
  set pfLoExact : ℚ := 1 - 1 / (S - (iv.xHi : ℚ))
  set wpfLo := (wMinLo * pfLo) / S64
  have ⟨hwMinLoLe, hCCLt, hCCLoLe, hpfLoLe, hpfLoExactNN, hwpfLoLe⟩ :=
    bellman_wmin_sound h2xHi h2xHi16 hvLtS hCCLtN
  have ⟨hokPre, hok⟩ := ite_not_none_eq_some hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hokPre
  rcases hokPre with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hxLo2, hbHiPos⟩, hrCapNN⟩, hrCapLe1⟩, hp1ThrRawNN⟩, h3uHiLe⟩, huHiP1Le⟩, hBell1N⟩, hBell2N⟩, hBell3N⟩, hBell4N⟩, hBell5N⟩, hBell6N⟩
  cases hAb : fetchCandsCache3 pre aux.dcLen aux.rGrid.length iv.candChoices ca1 with
  | none => simp [hAb] at hok
  | some ab =>
    rcases ab with ⟨mR, W, ca2'⟩
    simp only [hAb] at hok
    have ⟨hBuildW, hca2'⟩ := fetchCandsCache3_spec hcellPD64 hca1 hAb
    have ⟨hokR, hok⟩ := ite_not_none_eq_some hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hokR
    rcases hokR with ⟨hmRLt, hmRLeCap⟩
    have ⟨hpenLe, hok⟩ := ite_not_none_eq_some hok
    rw [decide_eq_true_eq] at hpenLe
    -- Lift S64 bounds on `uHi`, `c1Q`, `covAQ`, `l1Q`, `dcap`, `sCap`, `wpfLo`, `p1Thr`, `p1Hinge`, `p1Prob`
    set c1Up64 := ((2 * 2 ^ (H - b) - 1) * S64 + 2 ^ (H - b) - 1) / 2 ^ (H - b)
    set c1Q : ℚ := (2 : ℚ) - (1 : ℚ) / (2 : ℚ) ^ (H - b)
    have hc1Up : c1Q ≤ (c1Up64 : ℚ) / (S64 : ℚ) := by
      have h2p : 0 < 2 ^ (H - b) := by positivity
      have h1 := div_le_div_of_nonneg_right (div_le_cdiv_nat ((2 * 2 ^ (H - b) - 1) * S64) (2 ^ (H - b)) h2p) (le_of_lt hS64)
      have heq : (((2 * 2 ^ (H - b) - 1) * S64 : ℕ) : ℚ) / ((2 ^ (H - b) : ℕ) : ℚ) / (S64 : ℚ) = c1Q := by
        unfold c1Q
        have hge1 : 1 ≤ 2 * 2 ^ (H - b) := by have := Nat.one_le_two_pow (n := H - b); omega
        rw [Nat.cast_mul, Nat.cast_sub hge1]; push_cast; field_simp
      rwa [heq] at h1
    set uHiUp := (iv.xHi * S64 + 2 ^ D - 1) / 2 ^ D
    have huHiUp : uHi ≤ (uHiUp : ℚ) / (S64 : ℚ) := by
      have h1 := div_le_div_of_nonneg_right (div_le_cdiv_nat (iv.xHi * S64) (2 ^ D) hSDnat) (le_of_lt hS64)
      have heq : ((iv.xHi * S64 : ℕ) : ℚ) / ((2 ^ D : ℕ) : ℚ) / (S64 : ℚ) = uHi := by unfold uHi S; push_cast; field_simp
      rwa [heq] at h1
    set covAQ : ℚ := (N : ℚ) / (2 : ℚ) ^ b + ((iv.xHi + (Mscan - 1) * lmaxHi : ℕ) : ℚ) / S
    set covAQUp := ((N * S64 + 2 ^ b - 1) / 2 ^ b) + ((iv.xHi + (Mscan - 1) * lmaxHi) * S64 + 2 ^ D - 1) / 2 ^ D
    have hcovAQUp : covAQ ≤ (covAQUp : ℚ) / (S64 : ℚ) := by
      have h1 := div_le_div_of_nonneg_right (div_le_cdiv_nat (N * S64) (2 ^ b) (by positivity)) (le_of_lt hS64)
      have h2 := div_le_div_of_nonneg_right (div_le_cdiv_nat ((iv.xHi + (Mscan - 1) * lmaxHi) * S64) (2 ^ D) hSDnat) (le_of_lt hS64)
      have he1 : ((N * S64 : ℕ) : ℚ) / ((2 ^ b : ℕ) : ℚ) / (S64 : ℚ) = (N : ℚ) / (2 : ℚ) ^ b := by push_cast; field_simp
      have he2 : (((iv.xHi + (Mscan - 1) * lmaxHi) * S64 : ℕ) : ℚ) / ((2 ^ D : ℕ) : ℚ) / (S64 : ℚ) =
          ((iv.xHi + (Mscan - 1) * lmaxHi : ℕ) : ℚ) / S := by unfold S; push_cast; field_simp
      rw [he1] at h1; rw [he2] at h2
      unfold covAQ covAQUp; conv_rhs => rw [Nat.cast_add, add_div]
      exact add_le_add h1 h2
    set l1Q : ℚ := covAQ + uHi * c1Q
    set l1QUp := covAQUp + mulUp64 uHiUp c1Up64
    have hl1QUp : l1Q ≤ (l1QUp : ℚ) / (S64 : ℚ) := by
      have hc1NN : 0 ≤ c1Q := by
        unfold c1Q
        have hle : (1 : ℚ) / (2 : ℚ) ^ (H - b) ≤ 1 := by rw [div_le_one (by positivity)]; exact_mod_cast Nat.one_le_two_pow (n := H - b)
        linarith only [hle]
      have hm := le_trans (mul_le_mul huHiUp hc1Up hc1NN (by positivity)) (mulUp64_ge uHiUp c1Up64)
      unfold l1Q l1QUp; push_cast; rw [add_div]; linarith only [hcovAQUp, hm]
    set dcap : ℚ := iv.bHi / 1561
    set dcapUp := (bHiUp + 1560) / 1561
    have hdcapUp : dcap ≤ (dcapUp : ℚ) / (S64 : ℚ) := by
      have h1 : iv.bHi / 1561 ≤ ((bHiUp : ℚ) / (S64 : ℚ)) / 1561 := div_le_div_of_nonneg_right hbHiUp (by norm_num)
      have h2 := div_le_div_of_nonneg_right (div_le_cdiv_nat bHiUp 1561 (by omega)) (le_of_lt hS64)
      have h1560 : bHiUp + 1561 - 1 = bHiUp + 1560 := by omega
      rw [h1560] at h2
      have heq : ((bHiUp : ℚ) / (S64 : ℚ)) / 1561 = (bHiUp : ℚ) / ((1561 : ℕ) : ℚ) / (S64 : ℚ) := by push_cast; ring
      rw [heq] at h1
      unfold dcap dcapUp; exact le_trans h1 h2
    set sCap : ℚ := iv.rCap * iv.bHi
    set sCapUp := mulUp64 (rUp64 iv.rCap) bHiUp
    have hsCapUp : sCap ≤ (sCapUp : ℚ) / (S64 : ℚ) :=
      le_trans (mul_le_mul (rUp64_ge hrCapNN) hbHiUp (le_of_lt hbHiPos) (div_nonneg (Nat.cast_nonneg _) (le_of_lt hS64))) (mulUp64_ge (rUp64 iv.rCap) bHiUp)
    -- Match `useTabs`, `p1Thr`, `p1Hinge`, `p1Prob` via `bellman_p1_sound`
    have h1tELe : (rLo64 (1 - envE.tail) : ℚ) / (S64 : ℚ) ≤ 1 - envE.tail := rLo64_le (le_of_lt htailE)
    have h1tEPosQ : (0 : ℚ) < (rLo64 (1 - envE.tail) : ℚ) / (S64 : ℚ) := div_pos (by exact_mod_cast h1tEPos) hS64
    have hrestProbUp : envE.restProb ≤ (((envE.restProb.num.toNat * S64 + envE.restProb.den - 1) / envE.restProb.den : ℕ) : ℚ) / (S64 : ℚ) :=
      qToN64Up_ge_self hrestProbNN
    set useTabs0 := decide (iv.nearIdx < nearTabs.length) && decide (iv.p1Idx < p1Tabs.length) &&
      decide ((nearTabs.getD iv.nearIdx ⟨0, []⟩).thr = (p1Tabs.getD iv.p1Idx ⟨0, []⟩).thr)
    set p1Thr0 := if useTabs0 then (p1Tabs.getD iv.p1Idx ⟨0, []⟩).thr else 0
    set p1ThrUp := if (decide (iv.nearIdx < aux.nearSums.length) && decide (iv.p1Idx < aux.p1Sums.length) &&
        decide ((aux.nearSums.getD iv.nearIdx (0, 0)).1 = (aux.p1Sums.getD iv.p1Idx (0, 0)).1))
      then rUp64 (aux.p1Sums.getD iv.p1Idx (0, 0)).1 else 0
    set uHi_p1Thr := (iv.xHi * p1ThrUp + 2 ^ D - 1) / 2 ^ D
    set p1Hinge0 := if useTabs0 then
        (((List.range envE.cells.length).map fun i => envE.cellP.getD i 0 * ((nearTabs.getD iv.nearIdx ⟨0, []⟩).certs.getD i defChernoff).val).sum +
          envE.restP) / (1 - envE.tail) + S * binE0
      else envE.meanPTot / (1 - envE.tail) + S * binE0
    set p1HingeUp := if (decide (iv.nearIdx < aux.nearSums.length) && decide (iv.p1Idx < aux.p1Sums.length) &&
        decide ((aux.nearSums.getD iv.nearIdx (0, 0)).1 = (aux.p1Sums.getD iv.p1Idx (0, 0)).1))
      then divUp64 (rUp64 (aux.nearSums.getD iv.nearIdx (0, 0)).2 + (envE.restP.num.toNat * S64 + envE.restP.den - 1) / envE.restP.den) (rLo64 (1 - envE.tail)) + SbinEUp
      else meanPMulUp
    set p1Prob0 := if useTabs0 then
        (((List.range envE.cells.length).map fun i => envE.cellP.getD i 0 * ((p1Tabs.getD iv.p1Idx ⟨0, []⟩).certs.getD i defChernoff).val).sum +
          envE.restProb) / (1 - envE.tail) + binE0
      else 1
    set p1ProbUp := if (decide (iv.nearIdx < aux.nearSums.length) && decide (iv.p1Idx < aux.p1Sums.length) &&
        decide ((aux.nearSums.getD iv.nearIdx (0, 0)).1 = (aux.p1Sums.getD iv.p1Idx (0, 0)).1))
      then divUp64 (rUp64 (aux.p1Sums.getD iv.p1Idx (0, 0)).2 + (envE.restProb.num.toNat * S64 + envE.restProb.den - 1) / envE.restProb.den) (rLo64 (1 - envE.tail)) + binEUp
      else S64
    have ⟨huHiP1ThrUp, hp1HingeUpLe, hp1ProbUpLe, hp1ProbNN0⟩ :=
      bellman_p1_sound htailE h1tEPos hrestProbNN hrestPNN hnearNN hp1NN hcellPE hnearZip hp1Zip
        hp1ThrRawNN hbinE0NN hSbinE hbinEUp hmeanPUp
    -- Lift the 6 Bellman preconditions via `bellman_pre6_sound`
    set lhs34 := covAQUp + mulUp64 uHiUp (c1Up64 + 3 * S64) + sCapUp + 2 * dcapUp
    have hlhs34Up : covAQ + uHi * (c1Q + 3) + sCap + 2 * dcap ≤ (lhs34 : ℚ) / (S64 : ℚ) := by
      have hc1p3 : c1Q + 3 ≤ ((c1Up64 + 3 * S64 : ℕ) : ℚ) / (S64 : ℚ) := by
        push_cast; rw [add_div, mul_div_cancel_right₀ _ (ne_of_gt hS64)]; linarith only [hc1Up]
      have hc1p3NN : 0 ≤ c1Q + 3 := by
        unfold c1Q
        have hle : (1 : ℚ) / (2 : ℚ) ^ (H - b) ≤ 1 := by rw [div_le_one (by positivity)]; exact_mod_cast Nat.one_le_two_pow (n := H - b)
        linarith only [hle]
      have hmul := le_trans (mul_le_mul huHiUp hc1p3 hc1p3NN (div_nonneg (Nat.cast_nonneg _) (le_of_lt hS64))) (mulUp64_ge uHiUp (c1Up64 + 3 * S64))
      unfold lhs34
      have hsum : ∀ (a1 a2 a3 a4 : ℕ), ((a1 + a2 + a3 + 2 * a4 : ℕ) : ℚ) / (S64 : ℚ) =
          (a1 : ℚ) / (S64 : ℚ) + (a2 : ℚ) / (S64 : ℚ) + (a3 : ℚ) / (S64 : ℚ) + 2 * ((a4 : ℚ) / (S64 : ℚ)) := by
        intro a1 a2 a3 a4; push_cast; ring
      rw [hsum]; linarith only [hcovAQUp, hmul, hsCapUp, hdcapUp]
    have huHiP1Le' : uHi_p1Thr ≤ S64 := by
      simpa only [uHi_p1Thr, p1ThrUp, Bool.and_eq_true, decide_eq_true_eq] using huHiP1Le
    have hBell5N' : (l1QUp + uHi_p1Thr) * S64 ≤ wpfLo * bHiLo := by
      simpa only [uHi_p1Thr, p1ThrUp, Bool.and_eq_true, decide_eq_true_eq] using hBell5N
    have hBell6N' : (l1QUp + uHi_p1Thr) * S64 ≤ wpfLo * (S64 - uHi_p1Thr) := by
      simpa only [uHi_p1Thr, p1ThrUp, Bool.and_eq_true, decide_eq_true_eq] using hBell6N
    have ⟨hBell1Orig, hBell2Orig, hBell3Orig, hBell4Orig, hBell5Orig, hBell6Orig⟩ :=
      bellman_pre6_sound hSDnat hpfLoExactNN
        (le_trans (div_nonneg (Nat.cast_nonneg _) (le_of_lt hS64)) hCCLoLe)
        (le_trans (div_nonneg (Nat.cast_nonneg _) (le_of_lt hS64)) hwMinLoLe)
        hsCapUp hdcapUp hpfLoLe hCCLoLe hwpfLoLe hbHiLo hlhs34Up hl1QUp huHiUp huHiP1ThrUp
        h3uHiLe huHiP1Le' hBell1N hBell2N hBell3N hBell4N hBell5N' hBell6N'
    -- Lift `dotAbelGo`, `okCands`, and `dlbRat` via `bellman_abel_sound`
    set uHi1 : ℚ := ((iv.xHi - 1 : ℕ) : ℚ) / S
    set dotVal := dotAbelGo ((iv.xHi - 1) * 1561) (2 ^ D) iv.jDel (w30ToList W) pre.rGridPairs
    set dlbPoisOrig : ℚ := ((List.range envD.cells.length).map fun i =>
      envD.cellPLo.getD i 0 * (iv.bHi / 1561) *
        staircaseVal uHi1 iv.jDel deltaCands 0 (iv.candChoices.getD i [])).sum
    set dlbPosRat0 : ℚ := (((iv.xLo - 1 : ℕ) : ℚ) / (iv.xLo : ℚ)) * (dlbPoisOrig / (2 * uHi1))
    set dlbPosLo := ((iv.xLo - 1) * 2 ^ D * bHiLo * dotVal) / (iv.xLo * 2 * (iv.xHi - 1) * 1561 * S128 * S64)
    set dcapRatHi : ℚ := if dcap / (2 * uLo) ≤ sCap / 2 then dcap / (2 * uLo) else sCap / 2
    set dcapRatHiUp := Nat.min ((dcapUp * 2 ^ D + 2 * iv.xLo - 1) / (2 * iv.xLo)) ((sCapUp + 1) / 2)
    set penUp := if iv.useMulDelta then mulUp64 dcapRatHiUp (divUp64 (rUp64 envD.tail) (rLo64 (1 - envD.tail)) + binDUp)
                 else mulUp64 dcapRatHiUp (rUp64 envD.tail + binDUp)
    set dlbBaseLo := if iv.useMulDelta then divLo64 dlbPosLo (rUp64 (1 - envD.tail)) else dlbPosLo
    set dlbLo := dlbBaseLo - penUp
    set dlbRat0 : ℚ :=
      if iv.useMulDelta then dlbPosRat0 / (1 - envD.tail) - dcapRatHi * (envD.tail / (1 - envD.tail) + binD0)
      else dlbPosRat0 - dcapRatHi * (envD.tail + binD0)
    have ⟨hokCandsOrig, hDlbLoLe, hDlbRat0NN⟩ :=
      bellman_abel_sound hrSorted hpDnn htailD h1tDPos htailDNN hnR30 hdcN hrGridEq hdcLen hcellPD
        hwf hdcZip hxLo2 hxLoHi hbHiPos hrCapNN hmRLt hmRLeCap hBuildW hdcapUp hsCapUp hbHiLo
        hbinD0NN hbinDUp hpenLe
    -- Lift `hRat`, `covRat`, `nearDrop`, `excRatTight`
    set uHi_p1Hinge := (iv.xHi * p1HingeUp + 2 ^ D - 1) / 2 ^ D
    have huHiP1HingeUp : uHi * p1Hinge0 ≤ (uHi_p1Hinge : ℚ) / (S64 : ℚ) := by
      have h1 : uHi * p1Hinge0 ≤ uHi * ((p1HingeUp : ℚ) / (S64 : ℚ)) := mul_le_mul_of_nonneg_left hp1HingeUpLe huHiNN
      have h2 := div_le_div_of_nonneg_right (div_le_cdiv_nat (iv.xHi * p1HingeUp) (2 ^ D) hSDnat) (le_of_lt hS64)
      have heq : ((iv.xHi * p1HingeUp : ℕ) : ℚ) / ((2 ^ D : ℕ) : ℚ) / (S64 : ℚ) = uHi * ((p1HingeUp : ℚ) / (S64 : ℚ)) := by
        unfold uHi S; push_cast; ring
      rw [heq] at h2; exact le_trans h1 h2
    set hRatUp := (uHi_p1Hinge + mulUp64 (l1QUp + uHi_p1Thr) p1ProbUp + 1) / 2
    have hHRatUpLe : (uHi * p1Hinge0 + (l1Q + uHi * p1Thr0) * p1Prob0) / 2 ≤ (hRatUp : ℚ) / (S64 : ℚ) := by
      have hmul : (l1Q + uHi * p1Thr0) * p1Prob0 ≤ (mulUp64 (l1QUp + uHi_p1Thr) p1ProbUp : ℚ) / (S64 : ℚ) := by
        have h1 : l1Q + uHi * p1Thr0 ≤ ((l1QUp + uHi_p1Thr : ℕ) : ℚ) / (S64 : ℚ) := by
          conv_rhs => rw [Nat.cast_add, add_div]
          exact add_le_add hl1QUp huHiP1ThrUp
        exact le_trans (mul_le_mul h1 hp1ProbUpLe hp1ProbNN0 (div_nonneg (Nat.cast_nonneg _) (le_of_lt hS64))) (mulUp64_ge (l1QUp + uHi_p1Thr) p1ProbUp)
      have hnum : uHi * p1Hinge0 + (l1Q + uHi * p1Thr0) * p1Prob0 ≤
          ((uHi_p1Hinge + mulUp64 (l1QUp + uHi_p1Thr) p1ProbUp : ℕ) : ℚ) / (S64 : ℚ) := by
        conv_rhs => rw [Nat.cast_add, add_div]
        exact add_le_add huHiP1HingeUp hmul
      have hdiv := div_le_div_of_nonneg_right hnum (by norm_num : (0 : ℚ) ≤ 2)
      have hcd := div_le_div_of_nonneg_right (div_le_cdiv_nat (uHi_p1Hinge + mulUp64 (l1QUp + uHi_p1Thr) p1ProbUp) 2 (by omega)) (le_of_lt hS64)
      have hadd2 : ∀ n : ℕ, n + 2 - 1 = n + 1 := fun _ => by omega
      rw [hadd2] at hcd
      have heq : ((uHi_p1Hinge + mulUp64 (l1QUp + uHi_p1Thr) p1ProbUp : ℕ) : ℚ) / ((2 : ℕ) : ℚ) / (S64 : ℚ) =
          ((uHi_p1Hinge + mulUp64 (l1QUp + uHi_p1Thr) p1ProbUp : ℕ) : ℚ) / (S64 : ℚ) / 2 := by push_cast; ring
      rw [heq] at hcd; unfold hRatUp; exact le_trans hdiv hcd
    set cADivUUp := (covAQUp + 1) / 2 + (mulUp64 uHiUp c1Up64 + 5) / 6
    set covCellsOrig := ((List.range envE.cells.length).map fun i =>
      let p := envE.cellP.getD i 0
      let c := envE.cells.getD i defUCell
      let m := cellMeanHi D H b k a 0 envE c
      let v := cellVarHi D H b k a 0 envE c
      let lin := (covAQ / 2 + uHi * c1Q / 6) * (uHi * m) + (uHi * uHi / 6) * (m * m + v)
      p * (if lin ≤ 1 then lin else 1)).sum
    set covCellsLinUp := (cADivUUp * iv.xHi * pre.covSumPMN + 2 ^ D * S128 - 1) / (2 ^ D * S128) +
      (iv.xHi * iv.xHi * pre.covSumPM2VN + 6 * 2 ^ D * 2 ^ D * S64 - 1) / (6 * 2 ^ D * 2 ^ D * S64)
    set cAN := (cADivUUp * iv.xHi + 2 ^ D - 1) / 2 ^ D
    set cBN := (iv.xHi * iv.xHi * S64 + 6 * 2 ^ D * 2 ^ D - 1) / (6 * 2 ^ D * 2 ^ D)
    set ccTight := (covCellsPureNat cAN cBN pre.covTriples + S128 - 1) / S128
    have ⟨hCovCellsLinLe, hCovCellsTightLe⟩ :=
      bellman_cov_sound hcovNN hsumCov hcovTrEq hcovInfo hcovAQUp huHiUp hc1Up
    have hCovRatLift : ∀ ccN : ℕ, covCellsOrig ≤ (ccN : ℚ) / (S64 : ℚ) →
        ((covCellsOrig + envE.restProb) / (1 - envE.tail) + binE0) / 2 ≤
        (((divUp64 (ccN + (envE.restProb.num.toNat * S64 + envE.restProb.den - 1) / envE.restProb.den) (rLo64 (1 - envE.tail)) + binEUp + 1) / 2 : ℕ) : ℚ) / (S64 : ℚ) := by
      intro ccN hcc
      have hnum : covCellsOrig + envE.restProb ≤ ((ccN + (envE.restProb.num.toNat * S64 + envE.restProb.den - 1) / envE.restProb.den : ℕ) : ℚ) / (S64 : ℚ) := by
        conv_rhs => rw [Nat.cast_add, add_div]
        exact add_le_add hcc hrestProbUp
      have hdiv1 : (covCellsOrig + envE.restProb) / (1 - envE.tail) ≤
          (divUp64 (ccN + (envE.restProb.num.toNat * S64 + envE.restProb.den - 1) / envE.restProb.den) (rLo64 (1 - envE.tail)) : ℚ) / (S64 : ℚ) :=
        le_trans (div_le_div_of_nonneg_right hnum (le_of_lt htailE))
          (le_trans (div_le_div_of_nonneg_left (div_nonneg (Nat.cast_nonneg _) (le_of_lt hS64)) h1tEPosQ h1tELe)
            (divUp64_ge (ccN + (envE.restProb.num.toNat * S64 + envE.restProb.den - 1) / envE.restProb.den) h1tEPos))
      have hsum : (covCellsOrig + envE.restProb) / (1 - envE.tail) + binE0 ≤
          ((divUp64 (ccN + (envE.restProb.num.toNat * S64 + envE.restProb.den - 1) / envE.restProb.den) (rLo64 (1 - envE.tail)) + binEUp : ℕ) : ℚ) / (S64 : ℚ) := by
        conv_rhs => rw [Nat.cast_add, add_div]
        exact add_le_add hdiv1 hbinEUp
      have h2 := div_le_div_of_nonneg_right hsum (by norm_num : (0 : ℚ) ≤ 2)
      have hcd := div_le_div_of_nonneg_right (div_le_cdiv_nat (divUp64 (ccN + (envE.restProb.num.toNat * S64 + envE.restProb.den - 1) / envE.restProb.den) (rLo64 (1 - envE.tail)) + binEUp) 2 (by omega)) (le_of_lt hS64)
      have hadd2 : ∀ n : ℕ, n + 2 - 1 = n + 1 := fun _ => by omega
      rw [hadd2] at hcd
      have heq : ((divUp64 (ccN + (envE.restProb.num.toNat * S64 + envE.restProb.den - 1) / envE.restProb.den) (rLo64 (1 - envE.tail)) + binEUp : ℕ) : ℚ) / ((2 : ℕ) : ℚ) / (S64 : ℚ) =
          ((divUp64 (ccN + (envE.restProb.num.toNat * S64 + envE.restProb.den - 1) / envE.restProb.den) (rLo64 (1 - envE.tail)) + binEUp : ℕ) : ℚ) / (S64 : ℚ) / 2 := by
        push_cast; ring
      rw [heq] at hcd; exact le_trans h2 hcd
    set nearDropUp := (4294967296 * (sCapUp + 3 * dcapUp) + 2 * 2 ^ D - 1) / (2 * 2 ^ D)
    have hNearDropUpLe : ((2 : ℚ) ^ 32 / S) * (sCap + 3 * dcap) / 2 ≤ (nearDropUp : ℚ) / (S64 : ℚ) := by
      have h1 : sCap + 3 * dcap ≤ ((sCapUp + 3 * dcapUp : ℕ) : ℚ) / (S64 : ℚ) := by push_cast; rw [add_div, mul_div_assoc]; linarith only [hsCapUp, hdcapUp]
      have h2 : ((2 : ℚ) ^ 32 / S) * (sCap + 3 * dcap) / 2 ≤ ((2 : ℚ) ^ 32 / S) * (((sCapUp + 3 * dcapUp : ℕ) : ℚ) / (S64 : ℚ)) / 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) (by norm_num)
      have hcd := div_le_div_of_nonneg_right (div_le_cdiv_nat (4294967296 * (sCapUp + 3 * dcapUp)) (2 * 2 ^ D) (Nat.mul_pos (by omega) hSDnat)) (le_of_lt hS64)
      have heq : ((2 : ℚ) ^ 32 / S) * (((sCapUp + 3 * dcapUp : ℕ) : ℚ) / (S64 : ℚ)) / 2 =
          ((4294967296 * (sCapUp + 3 * dcapUp) : ℕ) : ℚ) / ((2 * 2 ^ D : ℕ) : ℚ) / (S64 : ℚ) := by
        unfold S; push_cast; norm_num; ring
      rw [heq] at h2; unfold nearDropUp; exact le_trans h2 hcd
    have hExcRatTightLe := bellman_excTight_sound (b := b) hH hk4 htailE h1tEPos hn6nn hcellPE64 hcellPE hcellPnn
      hexcZip hxLoPos hexcIdx hbStarNN hbStarLt hallLt hokN6 hbLoUbNN hbLoUbUp hbinE_div hexcRestUp
    -- Resolve 3-tier `okTot`
    set rhs := targetLo + dlbLo
    set baseOther := lossUp + hRatUp + gNewUp + price2Up + nearDropUp
    have hBaseLe : (1 - iv.bLo) / (2 * uLo) + (uHi * p1Hinge0 + (l1Q + uHi * p1Thr0) * p1Prob0) / 2 +
        (lwHi / 2) * ((envE.meanPTot / (1 - envE.tail) + S * binE0) * (1 + ((k + 1 : ℕ) : ℚ) * (iv.bHi / 1561))) +
        (uHi * lwHi / 2) * (envE.meanPTot / (1 - envE.tail) + S * binE0) +
        ((2 : ℚ) ^ 32 / S) * (sCap + 3 * dcap) / 2 ≤ (baseOther : ℚ) / (S64 : ℚ) := by
      unfold baseOther
      have hsum : ∀ (a1 a2 a3 a4 a5 : ℕ), ((a1 + a2 + a3 + a4 + a5 : ℕ) : ℚ) / (S64 : ℚ) =
          (a1 : ℚ) / (S64 : ℚ) + (a2 : ℚ) / (S64 : ℚ) + (a3 : ℚ) / (S64 : ℚ) + (a4 : ℚ) / (S64 : ℚ) + (a5 : ℚ) / (S64 : ℚ) := by
        intro a1 a2 a3 a4 a5; push_cast; ring
      rw [hsum]
      exact add_le_add (add_le_add (add_le_add (add_le_add hlossUp hHRatUpLe) hgNewUp) hprice2Up) hNearDropUpLe
    have hRhsLe : (rhs : ℚ) / (S64 : ℚ) ≤ (1 - 1 / (2 : ℚ) ^ 40) * (1 + 1 / (iv.xHi : ℚ)) + dlbRat0 := by
      unfold rhs; conv_lhs => rw [Nat.cast_add, add_div]
      exact add_le_add htargetLo hDlbLoLe
    have hFinal :
        (1 - iv.bLo) / (2 * uLo) - dlbRat0 +
        (((bLoUb * excCellsOrig + excRest) / (1 - envE.tail) + binE0) / (2 * uLo) +
          excN6Val D H b k a iv.xLo hbStar bLoUb uLo binE0 exactN6) +
        ((covCellsOrig + envE.restProb) / (1 - envE.tail) + binE0) / 2 +
        (uHi * p1Hinge0 + (l1Q + uHi * p1Thr0) * p1Prob0) / 2 +
        (lwHi / 2) * ((envE.meanPTot / (1 - envE.tail) + S * binE0) * (1 + ((k + 1 : ℕ) : ℚ) * (iv.bHi / 1561))) +
        (uHi * lwHi / 2) * (envE.meanPTot / (1 - envE.tail) + S * binE0) +
        ((2 : ℚ) ^ 32 / S) * (sCap + 3 * dcap) / 2 ≤
        (1 - 1 / (2 : ℚ) ^ 40) * (1 + 1 / (iv.xHi : ℚ)) ∧ ca2' = ca2 := by
      have combine : ∀ (a1 a2 a3 a4 a5 e c d t : ℚ) (an en cn rn : ℕ),
          a1 + a2 + a3 + a4 + a5 ≤ (an : ℚ) / (S64 : ℚ) →
          e ≤ (en : ℚ) / (S64 : ℚ) →
          c ≤ (cn : ℚ) / (S64 : ℚ) →
          (rn : ℚ) / (S64 : ℚ) ≤ t + d →
          an + en + cn ≤ rn →
          a1 - d + e + c + a2 + a3 + a4 + a5 ≤ t := by
        intro a1 a2 a3 a4 a5 e c d t an en cn rn ha he hc hr hle
        have h1 : ((an + en + cn : ℕ) : ℚ) / (S64 : ℚ) ≤ (rn : ℚ) / (S64 : ℚ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hle) (le_of_lt hS64)
        push_cast at h1; rw [add_div, add_div] at h1; linarith only [ha, he, hc, hr, h1]
      by_cases ht1 : baseOther + excRatLinUp +
          (divUp64 (covCellsLinUp + (envE.restProb.num.toNat * S64 + envE.restProb.den - 1) / envE.restProb.den) (rLo64 (1 - envE.tail)) + binEUp + 1) / 2 ≤ rhs
      · simp only [ht1, decide_true, ↓reduceIte, Option.some.injEq] at hok
        exact ⟨combine _ _ _ _ _ _ _ _ _ _ _ _ _ hBaseLe hexcRatLinUp (hCovRatLift covCellsLinUp hCovCellsLinLe) hRhsLe ht1, hok⟩
      · simp only [ht1, decide_false, Bool.false_eq_true, ↓reduceIte] at hok
        by_cases ht2 : baseOther + excRatLinUp +
            (divUp64 (ccTight + (envE.restProb.num.toNat * S64 + envE.restProb.den - 1) / envE.restProb.den) (rLo64 (1 - envE.tail)) + binEUp + 1) / 2 ≤ rhs
        · simp only [ht2, decide_true, ↓reduceIte, Option.some.injEq] at hok
          exact ⟨combine _ _ _ _ _ _ _ _ _ _ _ _ _ hBaseLe hexcRatLinUp (hCovRatLift ccTight hCovCellsTightLe) hRhsLe ht2, hok⟩
        · simp only [ht2, decide_false, Bool.false_eq_true, ↓reduceIte] at hok
          have ⟨ht3, hcaEq⟩ := ite_some_eq_some hok
          rw [decide_eq_true_eq] at ht3
          dsimp only at hExcRatTightLe
          exact ⟨combine _ _ _ _ _ _ _ _ _ _ _ _ _ hBaseLe hExcRatTightLe (hCovRatLift ccTight hCovCellsTightLe) hRhsLe ht3, hcaEq⟩
    rcases hFinal with ⟨hTotOrig, rfl⟩
    refine ⟨?_, hca2'⟩
    unfold checkInterval; dsimp only; rw [hBell]
    rw [Bool.not_true, ite_eq_right (fun h => Bool.false_ne_true h)]
    have hthrEq0 : (excTabs.getD iv.excIdx ⟨0, []⟩).thr = hbStar := by
      have hexcTab := allZipFast_getD' (0, []) ⟨0, []⟩ hexcZip iv.excIdx hexcIdx
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hexcTab; exact hexcTab.1.1.symm
    rw [hthrEq0]; unfold excCellsOrig at hTotOrig; rw [hthrEq0] at hTotOrig
    refine Bool.and_eq_true _ _ |>.mpr ⟨
      Bool.and_eq_true _ _ |>.mpr ⟨
        Bool.and_eq_true _ _ |>.mpr ⟨
          Bool.and_eq_true _ _ |>.mpr ⟨
            Bool.and_eq_true _ _ |>.mpr ⟨
              Bool.and_eq_true _ _ |>.mpr ⟨
                Bool.and_eq_true _ _ |>.mpr ⟨
                  Bool.and_eq_true _ _ |>.mpr ⟨
                    Bool.and_eq_true _ _ |>.mpr ⟨
                      Bool.and_eq_true _ _ |>.mpr ⟨
                        Bool.and_eq_true _ _ |>.mpr ⟨
                          Bool.and_eq_true _ _ |>.mpr ⟨
                            Bool.and_eq_true _ _ |>.mpr ⟨
                              Bool.and_eq_true _ _ |>.mpr ⟨hOkCommonOrig, decide_eq_true hxLo2⟩,
                              decide_eq_true hbHiPos⟩,
                            decide_eq_true hrCapNN⟩,
                          decide_eq_true hrCapLe1⟩,
                        decide_eq_true hCCLt⟩,
                      decide_eq_true hBell1Orig⟩,
                    decide_eq_true hBell2Orig⟩,
                  decide_eq_true hBell3Orig⟩,
                decide_eq_true hBell4Orig⟩,
              decide_eq_true hBell5Orig⟩,
            decide_eq_true hBell6Orig⟩,
          hokCandsOrig⟩,
        decide_eq_true hDlbRat0NN⟩,
      decide_eq_true hTotOrig⟩

private theorem step_okCommon_sound {D H b k a : ℕ}
    {envE : PoisEnvCert} {exactN6 : Option ExactN6Cert}
    {excTabs : List HingeTableCert} {aux : UnifiedFastAux} {iv : IntervalCert}
    (hH : D - H ≤ a * k)
    (hexcZip : allZipFast (fun eh et => decide (eh.1 = et.thr) && decide (eh.2.length = envE.cells.length) &&
      allZipFast (fun h c => decide (h = c.val)) eh.2 et.certs) aux.excVals excTabs = true)
    (hxLo1 : 1 ≤ iv.xLo) (hxLoHi : iv.xLo ≤ iv.xHi) (h2xHi : 2 * iv.xHi < 2 ^ D)
    (hdenBound : iv.xHi + 2 ^ 32 + (scanMb H b - 1) * lmaxB H b iv.xHi + (2 * scanMb H b - 1) ≤ 2 ^ D)
    (hexcIdx : iv.excIdx < aux.excVals.length)
    (hMscanPos : 0 < scanMb H b)
    (hTiltLtN : (binTilt D iv.xHi - 1) * iv.xHi * (2 * scanMb H b - 1) <
      4096 * (scanMb H b * (2 ^ D - (iv.xHi + 2 ^ 32 + (scanMb H b - 1) * lmaxB H b iv.xHi))))
    (hallLt : (aux.excVals.getD iv.excIdx (0, [])).2.all
      (fun h => decide (0 ≤ h) && decide (h < (2 : ℚ) ^ D - (aux.excVals.getD iv.excIdx (0, [])).1)) = true)
    (hbStarNN : 0 ≤ (aux.excVals.getD iv.excIdx (0, [])).1)
    (hbStarLt : (aux.excVals.getD iv.excIdx (0, [])).1 < (2 : ℚ) ^ D)
    (hokN6Fast : okExactN6Fast (mkPrecomp0 D H k a) (aux.excVals.getD iv.excIdx (0, [])).1 ((2 : ℚ) ^ D) exactN6 = true)
    (hcDenLe : ((2 : ℚ) ^ D - (aux.excVals.getD iv.excIdx (0, [])).1).num.toNat * (aux.excVals.getD iv.excIdx (0, [])).1.den ≤
      2 ^ D * (aux.excVals.getD iv.excIdx (0, [])).1.num.toNat * ((2 : ℚ) ^ D - (aux.excVals.getD iv.excIdx (0, [])).1).den)
    (hcsLt16 : iv.xLo * (2 ^ D * (aux.excVals.getD iv.excIdx (0, [])).1.num.toNat * ((2 : ℚ) ^ D - (aux.excVals.getD iv.excIdx (0, [])).1).den -
        ((2 : ℚ) ^ D - (aux.excVals.getD iv.excIdx (0, [])).1).num.toNat * (aux.excVals.getD iv.excIdx (0, [])).1.den) <
      16 * 2 ^ D * (((2 : ℚ) ^ D - (aux.excVals.getD iv.excIdx (0, [])).1).num.toNat * (aux.excVals.getD iv.excIdx (0, [])).1.den))
    (hokCStar : (decide (2 ^ D * (aux.excVals.getD iv.excIdx (0, [])).1.num.toNat * ((2 : ℚ) ^ D - (aux.excVals.getD iv.excIdx (0, [])).1).den -
          ((2 : ℚ) ^ D - (aux.excVals.getD iv.excIdx (0, [])).1).num.toNat * (aux.excVals.getD iv.excIdx (0, [])).1.den ≤
        ((2 : ℚ) ^ D - (aux.excVals.getD iv.excIdx (0, [])).1).num.toNat * (aux.excVals.getD iv.excIdx (0, [])).1.den) ||
      decide ((2 ^ D - iv.xLo) * expUpN S64 S64m1
        (iv.xLo * (2 ^ D * (aux.excVals.getD iv.excIdx (0, [])).1.num.toNat * ((2 : ℚ) ^ D - (aux.excVals.getD iv.excIdx (0, [])).1).den -
          ((2 : ℚ) ^ D - (aux.excVals.getD iv.excIdx (0, [])).1).num.toNat * (aux.excVals.getD iv.excIdx (0, [])).1.den))
        (2 ^ D * (((2 : ℚ) ^ D - (aux.excVals.getD iv.excIdx (0, [])).1).num.toNat * (aux.excVals.getD iv.excIdx (0, [])).1.den)) 14 ≤ 2 ^ D * S64)) = true)
    (hokBLo : (decide (0 ≤ iv.bLo) && (decide (iv.bLo.num.toNat * 2 ^ D * 2 ^ D ≤ iv.bLo.den * (2 ^ D - iv.xLo) * (2 ^ D - iv.xLo)) ||
      (decide (iv.xLo < 16 * (2 ^ D - 1)) && decide (iv.bLo.num.toNat * expUpN S64 S64m1 iv.xLo (2 ^ D - 1) 14 * 2 ^ D ≤ iv.bLo.den * (2 ^ D - iv.xLo) * S64)))) = true)
    (hokBHi : (decide (0 ≤ iv.bHi) && (decide (iv.bHi.num.toNat * 2 ^ D * 2 ^ D * 2 ^ D ≤ iv.bHi.den * (2 ^ D - 1) * (2 ^ D - iv.xHi) * (2 ^ D - iv.xHi)) ||
      (decide (iv.xHi < 16 * (2 ^ D - 1)) && decide (iv.bHi.num.toNat * expUpN S64 S64m1 iv.xHi (2 ^ D - 1) 14 * 2 ^ D * 2 ^ D ≤ iv.bHi.den * (2 ^ D - 1) * (2 ^ D - iv.xHi) * S64)))) = true)
    (h2xHi16 : 2 * iv.xHi < 16 * (2 ^ D - iv.xHi - 1)) :
    let S : ℚ := (2 : ℚ) ^ D
    let uLo : ℚ := (iv.xLo : ℚ) / S
    let uHi : ℚ := (iv.xHi : ℚ) / S
    let Mscan := scanMb H b
    let lmaxHi := lmaxB H b iv.xHi
    let denHi : ℚ := S - ((iv.xHi + 2 ^ 32 + (Mscan - 1) * lmaxHi : ℕ) : ℚ)
    let lwHi : ℚ := (2 * (Mscan : ℚ) - 1) / ((Mscan : ℚ) * denHi)
    let xlw := (iv.xHi : ℚ) * lwHi
    let rTilt : ℕ := binTilt D iv.xHi
    let hbStar := (aux.excVals.getD iv.excIdx (0, [])).1
    let hs0 := (aux.excVals.getD iv.excIdx (0, [])).2
    hbStar = (excTabs.getD iv.excIdx ⟨0, []⟩).thr ∧
    hs0.length = envE.cells.length ∧
    allZipFast (fun h c => decide (h = c.val)) hs0 (excTabs.getD iv.excIdx ⟨0, []⟩).certs = true ∧
    okExactN6 D H k a hbStar S exactN6 = true ∧
    0 ≤ iv.bLo ∧ 0 ≤ iv.bHi ∧
    (decide (1 ≤ iv.xLo) && decide (iv.xLo ≤ iv.xHi) && decide (2 * iv.xHi < 2 ^ D) &&
     decide (iv.xHi + 2 ^ 32 + (Mscan - 1) * lmaxHi + (2 * Mscan - 1) ≤ 2 ^ D) &&
     decide (((rTilt - 1 : ℕ) : ℚ) * xlw < 4096) &&
     decide ((2 * (iv.xHi : ℚ)) / (S - (iv.xHi : ℚ) - 1) < 16) &&
     decide (iv.excIdx < excTabs.length) &&
     decide (0 ≤ hbStar) && decide (hbStar < S) &&
     decide (0 ≤ hbStar / (1 - hbStar / S) - 1) &&
     decide (uLo * (hbStar / (1 - hbStar / S) - 1) < 16) &&
     (decide (hbStar / (1 - hbStar / S) - 1 ≤ 1) ||
       decide ((1 - uLo) * expUp (uLo * (hbStar / (1 - hbStar / S) - 1)) 14 64 ≤ 1)) &&
     decide (0 ≤ iv.bLo) &&
     (decide (iv.bLo ≤ (1 - uLo) * (1 - uLo)) ||
       (decide ((iv.xLo : ℚ) / (S - 1) < 16) && decide (iv.bLo * expUp ((iv.xLo : ℚ) / (S - 1)) 14 64 ≤ 1 - uLo))) &&
     decide (0 ≤ iv.bHi) &&
     (decide (iv.bHi ≤ (1 - 1 / S) * (1 - uHi) * (1 - uHi)) ||
       (decide ((iv.xHi : ℚ) / (S - 1) < 16) && decide (iv.bHi * expUp ((iv.xHi : ℚ) / (S - 1)) 14 64 ≤ (1 - 1 / S) * (1 - uHi)))) &&
     ((List.range envE.cells.length).all fun i =>
       decide (((excTabs.getD iv.excIdx ⟨0, []⟩).certs.getD i defChernoff).val < S - hbStar)) &&
     okExactN6 D H k a hbStar S exactN6) = true := by
  dsimp only
  have hS64 : (0 : ℚ) < (S64 : ℚ) := by rw [S64_cast]; positivity
  set S : ℚ := (2 : ℚ) ^ D
  set uLo : ℚ := (iv.xLo : ℚ) / S
  set uHi : ℚ := (iv.xHi : ℚ) / S
  set Mscan := scanMb H b
  set lmaxHi := lmaxB H b iv.xHi
  set denHiN := 2 ^ D - (iv.xHi + 2 ^ 32 + (Mscan - 1) * lmaxHi)
  set denHi : ℚ := S - ((iv.xHi + 2 ^ 32 + (Mscan - 1) * lmaxHi : ℕ) : ℚ)
  set lwHi : ℚ := (2 * (Mscan : ℚ) - 1) / ((Mscan : ℚ) * denHi)
  set xlw := (iv.xHi : ℚ) * lwHi
  set rTilt : ℕ := binTilt D iv.xHi
  set hbStar := (aux.excVals.getD iv.excIdx (0, [])).1
  set hs0 := (aux.excVals.getD iv.excIdx (0, [])).2
  set sb0 := S - hbStar
  have hSpos : (0 : ℚ) < S := by positivity
  have hSDnat : 0 < 2 ^ D := by positivity
  have hExcLen : aux.excVals.length = excTabs.length := allZipFast_len' hexcZip
  have hdenHiPos : 0 < denHiN := by omega
  have hdenHiEq : (denHiN : ℚ) = denHi := by
    unfold denHiN denHi S; rw [Nat.cast_sub (by omega)]; push_cast; rfl
  have hrTiltDenPos : 0 < Mscan * denHiN := Nat.mul_pos hMscanPos hdenHiPos
  have hTiltArgEq : ((rTilt - 1 : ℕ) : ℚ) * xlw =
      (((rTilt - 1) * iv.xHi * (2 * Mscan - 1) : ℕ) : ℚ) / ((Mscan * denHiN : ℕ) : ℚ) := by
    unfold xlw lwHi; rw [← hdenHiEq]; push_cast; rw [Nat.cast_sub (by omega : 1 ≤ 2 * Mscan)]; push_cast; ring
  have hTiltLt : ((rTilt - 1 : ℕ) : ℚ) * xlw < 4096 := by
    rw [hTiltArgEq, div_lt_iff₀ (by exact_mod_cast hrTiltDenPos)]; exact_mod_cast hTiltLtN
  have hokN6 : okExactN6 D H k a hbStar S exactN6 = true := by rwa [← okExactN6Fast_eq hH]
  have hsbPos : 0 < sb0 := sub_pos.mpr hbStarLt
  have hsbNpos : 0 < sb0.num.toNat := by
    have h1 : (0 : ℚ) < (sb0.num.toNat : ℚ) / (sb0.den : ℚ) := by rwa [rat_nonneg_eq_div (le_of_lt hsbPos)]
    rw [lt_div_iff₀ (by exact_mod_cast sb0.den_pos), zero_mul] at h1; exact_mod_cast h1
  have hcDenPos : 0 < sb0.num.toNat * hbStar.den := Nat.mul_pos hsbNpos hbStar.den_pos
  have hcStarEq : hbStar / (1 - hbStar / S) - 1 =
      (((2 ^ D * hbStar.num.toNat * sb0.den - sb0.num.toNat * hbStar.den : ℕ) : ℚ) / ((sb0.num.toNat * hbStar.den : ℕ) : ℚ)) := by
    have h1 : 1 - hbStar / S = sb0 / S := by unfold sb0; field_simp
    conv_lhs => rw [h1, ← rat_nonneg_eq_div hbStarNN, ← rat_nonneg_eq_div (le_of_lt hsbPos)]
    rw [Nat.cast_sub hcDenLe]
    have hsbDQ : (0 : ℚ) < (sb0.den : ℚ) := by exact_mod_cast sb0.den_pos
    have hbsDQ : (0 : ℚ) < (hbStar.den : ℚ) := by exact_mod_cast hbStar.den_pos
    have hsbNQ : (0 : ℚ) < (sb0.num.toNat : ℚ) := by exact_mod_cast hsbNpos
    unfold S; push_cast; field_simp
  have hcStarNN : 0 ≤ hbStar / (1 - hbStar / S) - 1 := by rw [hcStarEq]; positivity
  have hcsArgEq : uLo * (hbStar / (1 - hbStar / S) - 1) =
      ((iv.xLo * (2 ^ D * hbStar.num.toNat * sb0.den - sb0.num.toNat * hbStar.den) : ℕ) : ℚ) / ((2 ^ D * (sb0.num.toNat * hbStar.den) : ℕ) : ℚ) := by
    rw [hcStarEq]; unfold uLo S; push_cast; ring
  have hcsArgLt16 : uLo * (hbStar / (1 - hbStar / S) - 1) < 16 := by
    rw [hcsArgEq, div_lt_iff₀ (by exact_mod_cast Nat.mul_pos hSDnat hcDenPos)]
    have h1 : ((iv.xLo * (2 ^ D * hbStar.num.toNat * sb0.den - sb0.num.toNat * hbStar.den) : ℕ) : ℚ) <
        ((16 * 2 ^ D * (sb0.num.toNat * hbStar.den) : ℕ) : ℚ) := by exact_mod_cast hcsLt16
    have heq : ((16 * 2 ^ D * (sb0.num.toNat * hbStar.den) : ℕ) : ℚ) =
        16 * ((2 ^ D * (sb0.num.toNat * hbStar.den) : ℕ) : ℚ) := by push_cast; ring
    linarith only [h1, heq]
  have hokCStarOrig : (decide (hbStar / (1 - hbStar / S) - 1 ≤ 1) ||
      decide ((1 - uLo) * expUp (uLo * (hbStar / (1 - hbStar / S) - 1)) 14 64 ≤ 1)) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hokCStar ⊢
    rcases hokCStar with h1 | h2
    · left; rw [hcStarEq, div_le_one (by exact_mod_cast hcDenPos)]; exact_mod_cast h1
    · right
      have hlt14 : iv.xLo * (2 ^ D * hbStar.num.toNat * sb0.den - sb0.num.toNat * hbStar.den) < 2 ^ D * (sb0.num.toNat * hbStar.den) * 2 ^ 14 := by
        have : 16 * 2 ^ D * (sb0.num.toNat * hbStar.den) ≤ 2 ^ D * (sb0.num.toNat * hbStar.den) * 2 ^ 14 := by
          have h16 : 16 ≤ 2 ^ 14 := by decide
          calc 16 * 2 ^ D * (sb0.num.toNat * hbStar.den) = 2 ^ D * (sb0.num.toNat * hbStar.den) * 16 := by ring
            _ ≤ 2 ^ D * (sb0.num.toNat * hbStar.den) * 2 ^ 14 := Nat.mul_le_mul_left _ h16
        exact Nat.lt_of_lt_of_le hcsLt16 this
      have hexp := expUp_le_expUpN 64 (Nat.mul_pos hSDnat hcDenPos) (le_of_eq hcsArgEq) hlt14
      rw [← S64m1_eq, ← S64_eq, ← S64_cast] at hexp
      have h1sub : 1 - uLo = ((2 ^ D - iv.xLo : ℕ) : ℚ) / S := by
        unfold uLo S; rw [Nat.cast_sub (by omega : iv.xLo ≤ 2 ^ D)]; push_cast; field_simp
      have h1subNN : 0 ≤ 1 - uLo := by rw [h1sub]; positivity
      have hmul := mul_le_mul_of_nonneg_left hexp h1subNN
      have hleQ : ((2 ^ D - iv.xLo : ℕ) : ℚ) / S * (((expUpN S64 S64m1 (iv.xLo * (2 ^ D * hbStar.num.toNat * sb0.den - sb0.num.toNat * hbStar.den)) (2 ^ D * (sb0.num.toNat * hbStar.den)) 14 : ℕ) : ℚ) / (S64 : ℚ)) ≤ 1 := by
        have hnat : (((2 ^ D - iv.xLo) * expUpN S64 S64m1 (iv.xLo * (2 ^ D * hbStar.num.toNat * sb0.den - sb0.num.toNat * hbStar.den)) (2 ^ D * (sb0.num.toNat * hbStar.den)) 14 : ℕ) : ℚ) ≤ ((2 ^ D * S64 : ℕ) : ℚ) := by
          exact_mod_cast h2
        rw [div_mul_div_comm, div_le_one (mul_pos hSpos hS64)]
        unfold S at *; push_cast at hnat ⊢; linarith only [hnat]
      rw [h1sub] at hmul ⊢; exact le_trans hmul hleQ
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hokBLo hokBHi
  rcases hokBLo with ⟨hbLoNN, hokBLo2⟩
  rcases hokBHi with ⟨hbHiNN, hokBHi2⟩
  have hokBLoOrig : (decide (iv.bLo ≤ (1 - uLo) * (1 - uLo)) ||
      (decide ((iv.xLo : ℚ) / (S - 1) < 16) && decide (iv.bLo * expUp ((iv.xLo : ℚ) / (S - 1)) 14 64 ≤ 1 - uLo))) = true := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    have h1sub : 1 - uLo = ((2 ^ D - iv.xLo : ℕ) : ℚ) / S := by
      unfold uLo S; rw [Nat.cast_sub (by omega : iv.xLo ≤ 2 ^ D)]; push_cast; field_simp
    rcases hokBLo2 with h1 | ⟨hlt, h2⟩
    · left
      rw [← rat_nonneg_eq_div hbLoNN, h1sub]
      have hnat : ((iv.bLo.num.toNat * 2 ^ D * 2 ^ D : ℕ) : ℚ) ≤ ((iv.bLo.den * (2 ^ D - iv.xLo) * (2 ^ D - iv.xLo) : ℕ) : ℚ) := by exact_mod_cast h1
      have hd : (0 : ℚ) < (iv.bLo.den : ℚ) := by exact_mod_cast iv.bLo.den_pos
      rw [div_mul_div_comm, div_le_div_iff₀ hd (mul_pos hSpos hSpos)]
      unfold S at *; push_cast at hnat ⊢; linarith only [hnat]
    · right
      have hSm1pos : 0 < 2 ^ D - 1 := by omega
      have hargEq : (iv.xLo : ℚ) / (S - 1) = (iv.xLo : ℚ) / ((2 ^ D - 1 : ℕ) : ℚ) := by
        unfold S; rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ D)]; push_cast; rfl
      have hltQ : (iv.xLo : ℚ) / (S - 1) < 16 := by
        rw [hargEq, div_lt_iff₀ (by exact_mod_cast hSm1pos)]; exact_mod_cast hlt
      refine ⟨hltQ, ?_⟩
      have hexp := expUp_le_expUpN 64 hSm1pos (le_of_eq hargEq) (by omega : iv.xLo < (2 ^ D - 1) * 2 ^ 14)
      rw [← S64m1_eq, ← S64_eq, ← S64_cast] at hexp
      have hmul := mul_le_mul_of_nonneg_left hexp hbLoNN
      have hleQ : iv.bLo * (((expUpN S64 S64m1 iv.xLo (2 ^ D - 1) 14 : ℕ) : ℚ) / (S64 : ℚ)) ≤ 1 - uLo := by
        rw [← rat_nonneg_eq_div hbLoNN, h1sub]
        have hnat : ((iv.bLo.num.toNat * expUpN S64 S64m1 iv.xLo (2 ^ D - 1) 14 * 2 ^ D : ℕ) : ℚ) ≤
            ((iv.bLo.den * (2 ^ D - iv.xLo) * S64 : ℕ) : ℚ) := by exact_mod_cast h2
        have hd : (0 : ℚ) < (iv.bLo.den : ℚ) := by exact_mod_cast iv.bLo.den_pos
        rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hd hS64) hSpos]
        unfold S at *; push_cast at hnat ⊢; linarith only [hnat]
      exact le_trans hmul hleQ
  have hokBHiOrig : (decide (iv.bHi ≤ (1 - 1 / S) * (1 - uHi) * (1 - uHi)) ||
      (decide ((iv.xHi : ℚ) / (S - 1) < 16) && decide (iv.bHi * expUp ((iv.xHi : ℚ) / (S - 1)) 14 64 ≤ (1 - 1 / S) * (1 - uHi)))) = true := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    have h1sub : 1 - uHi = ((2 ^ D - iv.xHi : ℕ) : ℚ) / S := by
      unfold uHi S; rw [Nat.cast_sub (by omega : iv.xHi ≤ 2 ^ D)]; push_cast; field_simp
    have h1subS : 1 - 1 / S = ((2 ^ D - 1 : ℕ) : ℚ) / S := by
      unfold S; rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ D)]; push_cast; field_simp
    rcases hokBHi2 with h1 | ⟨hlt, h2⟩
    · left
      rw [← rat_nonneg_eq_div hbHiNN, h1subS, h1sub]
      have hnat : ((iv.bHi.num.toNat * 2 ^ D * 2 ^ D * 2 ^ D : ℕ) : ℚ) ≤
          ((iv.bHi.den * (2 ^ D - 1) * (2 ^ D - iv.xHi) * (2 ^ D - iv.xHi) : ℕ) : ℚ) := by exact_mod_cast h1
      have hd : (0 : ℚ) < (iv.bHi.den : ℚ) := by exact_mod_cast iv.bHi.den_pos
      rw [div_mul_div_comm, div_mul_div_comm, div_le_div_iff₀ hd (mul_pos (mul_pos hSpos hSpos) hSpos)]
      unfold S at *; push_cast at hnat ⊢; linarith only [hnat]
    · right
      have hSm1pos : 0 < 2 ^ D - 1 := by omega
      have hargEq : (iv.xHi : ℚ) / (S - 1) = (iv.xHi : ℚ) / ((2 ^ D - 1 : ℕ) : ℚ) := by
        unfold S; rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ D)]; push_cast; rfl
      have hltQ : (iv.xHi : ℚ) / (S - 1) < 16 := by
        rw [hargEq, div_lt_iff₀ (by exact_mod_cast hSm1pos)]; exact_mod_cast hlt
      refine ⟨hltQ, ?_⟩
      have hexp := expUp_le_expUpN 64 hSm1pos (le_of_eq hargEq) (by omega : iv.xHi < (2 ^ D - 1) * 2 ^ 14)
      rw [← S64m1_eq, ← S64_eq, ← S64_cast] at hexp
      have hmul := mul_le_mul_of_nonneg_left hexp hbHiNN
      have hleQ : iv.bHi * (((expUpN S64 S64m1 iv.xHi (2 ^ D - 1) 14 : ℕ) : ℚ) / (S64 : ℚ)) ≤ (1 - 1 / S) * (1 - uHi) := by
        rw [← rat_nonneg_eq_div hbHiNN, h1subS, h1sub]
        have hnat : ((iv.bHi.num.toNat * expUpN S64 S64m1 iv.xHi (2 ^ D - 1) 14 * 2 ^ D * 2 ^ D : ℕ) : ℚ) ≤
            ((iv.bHi.den * (2 ^ D - 1) * (2 ^ D - iv.xHi) * S64 : ℕ) : ℚ) := by exact_mod_cast h2
        have hd : (0 : ℚ) < (iv.bHi.den : ℚ) := by exact_mod_cast iv.bHi.den_pos
        rw [div_mul_div_comm, div_mul_div_comm, div_le_div_iff₀ (mul_pos hd hS64) (mul_pos hSpos hSpos)]
        unfold S at *; push_cast at hnat ⊢; linarith only [hnat]
      exact le_trans hmul hleQ
  have h2xHi16Q : (2 * (iv.xHi : ℚ)) / (S - (iv.xHi : ℚ) - 1) < 16 := by
    have hdenP : 0 < 2 ^ D - iv.xHi - 1 := by omega
    have heq : (2 * (iv.xHi : ℚ)) / (S - (iv.xHi : ℚ) - 1) = ((2 * iv.xHi : ℕ) : ℚ) / ((2 ^ D - iv.xHi - 1 : ℕ) : ℚ) := by
      unfold S; rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ D - iv.xHi), Nat.cast_sub (by omega : iv.xHi ≤ 2 ^ D)]; push_cast; ring
    rw [heq, div_lt_iff₀ (by exact_mod_cast hdenP)]; exact_mod_cast h2xHi16
  have hexcTab := allZipFast_getD' (0, []) ⟨0, []⟩ hexcZip iv.excIdx hexcIdx
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hexcTab
  rcases hexcTab with ⟨⟨hthrEq, hhsLen⟩, hcertsZip⟩
  have hallCertsLt : ((List.range envE.cells.length).all fun i =>
      decide (((excTabs.getD iv.excIdx ⟨0, []⟩).certs.getD i defChernoff).val < S - hbStar)) = true := by
    rw [List.all_eq_true]; intro i hi; rw [List.mem_range] at hi; rw [decide_eq_true_eq]
    have hch := allZipFast_getD' 0 defChernoff hcertsZip i (by omega)
    rw [decide_eq_true_eq] at hch
    rw [← hch]
    rw [List.all_eq_true] at hallLt
    have hmem : hs0.getD i 0 ∈ hs0 := by
      have hi' : i < hs0.length := by rw [hhsLen]; exact hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
      exact List.getElem_mem _
    have hh := hallLt _ hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
    exact hh.2
  refine ⟨hthrEq, hhsLen, hcertsZip, hokN6, hbLoNN, hbHiNN, ?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hxLo1, hxLoHi⟩, h2xHi⟩, hdenBound⟩, hTiltLt⟩, h2xHi16Q⟩, by omega⟩, hbStarNN⟩, hbStarLt⟩,
    hcStarNN⟩, hcsArgLt16⟩, hokCStarOrig⟩, hbLoNN⟩, hokBLoOrig⟩, hbHiNN⟩, hokBHiOrig⟩, hallCertsLt⟩, hokN6⟩

private theorem step_nonBellman_sound {D H b k a : ℕ}
    {envE : PoisEnvCert} {exactN6 : Option ExactN6Cert} {pre : IvPrecomp}
    {xLo xHi binE_div2uLo bLoUbUp lossUp excRest_div2uLo excRatLinUp gNewUp targetLo : ℕ}
    {hbStar bLo bLoUb binE0 excRest excCellsOrig gNewExact : ℚ}
    {hs0 : List ℚ} {ca1 ca' : IvCache3}
    (hH : D - H ≤ a * k) (hk4 : 4 ≤ k)
    (hxLoPos : 0 < xLo) (hbStarNN : 0 ≤ hbStar) (hsbPos : 0 < (2 : ℚ) ^ D - hbStar)
    (htailE : 0 < 1 - envE.tail) (h1tEPos : 0 < rLo64 (1 - envE.tail))
    (hcellPnn : envE.cellP.all (fun p => decide (0 ≤ p)) = true)
    (hallLt : hs0.all (fun h => decide (0 ≤ h) && decide (h < (2 : ℚ) ^ D - hbStar)) = true)
    (hcellPE64 : (envE.cellP.map fun p => (p.num.toNat * S64 + p.den - 1) / p.den) = pre.cellPEN64)
    (hn6nn : ExactN6NN2 exactN6)
    (hokN6 : okExactN6 D H k a hbStar ((2 : ℚ) ^ D) exactN6 = true)
    (hexcZipEq : excCellsOrig = sumZipFast (fun p h =>
      let a0 := h / ((2 : ℚ) ^ D - hbStar)
      let lin := (xLo : ℚ) * a0
      let expB := if lin / (1 - a0) < 16 then 1 - 1 / expUp (lin / (1 - a0)) 12 64 else 1
      p * (if lin ≤ expB then lin else expB)) envE.cellP hs0)
    (hecOrigNN : 0 ≤ excCellsOrig)
    (hbLoUbNN : 0 ≤ bLoUb) (hbLoUbUp : bLoUb ≤ (bLoUbUp : ℚ) / (S64 : ℚ))
    (hbinE_div : binE0 / (2 * ((xLo : ℚ) / (2 : ℚ) ^ D)) ≤ (binE_div2uLo : ℚ) / (S64 : ℚ))
    (hlossUp : (1 - bLo) / (2 * ((xLo : ℚ) / (2 : ℚ) ^ D)) ≤ (lossUp : ℚ) / (S64 : ℚ))
    (hexcRestUp : excRest / (2 * ((xLo : ℚ) / (2 : ℚ) ^ D)) ≤ (excRest_div2uLo : ℚ) / (S64 : ℚ))
    (hexcRatLinUp : ((bLoUb * excCellsOrig + excRest) / (1 - envE.tail) + binE0) / (2 * ((xLo : ℚ) / (2 : ℚ) ^ D)) +
      excN6Val D H b k a xLo hbStar bLoUb ((xLo : ℚ) / (2 : ℚ) ^ D) binE0 exactN6 ≤ (excRatLinUp : ℚ) / (S64 : ℚ))
    (hgNewUp : gNewExact ≤ (gNewUp : ℚ) / (S64 : ℚ))
    (htargetLo : (targetLo : ℚ) / (S64 : ℚ) ≤ (1 - 1 / (2 : ℚ) ^ 40) * (1 + 1 / (xHi : ℚ)))
    (hok : (if decide (lossUp + excRatLinUp + gNewUp ≤ targetLo) = true then some ca1
      else if decide (lossUp +
          (divUp64 (mulUp64 bLoUbUp
              ((excCellsPureNat12 xLo ((2 : ℚ) ^ D - hbStar).num.toNat ((2 : ℚ) ^ D - hbStar).den
                  pre.cellPEN64 (hs0.map fun h => (h.num.toNat, h.den)) * 2 ^ D + S96 * 2 * xLo - 1) / (S96 * 2 * xLo)) +
            excRest_div2uLo) (rLo64 (1 - envE.tail)) + binE_div2uLo +
          excN6ValTightN64 b (mkPrecomp0 D H k a) (2 ^ D) xLo hbStar.num.toNat hbStar.den
            ((2 : ℚ) ^ D - hbStar).num.toNat ((2 : ℚ) ^ D - hbStar).den bLoUbUp binE_div2uLo exactN6) + gNewUp ≤ targetLo) = true
        then some ca1 else none) = some ca') :
    (1 - bLo) / (2 * ((xLo : ℚ) / (2 : ℚ) ^ D)) +
    (((bLoUb * excCellsOrig + excRest) / (1 - envE.tail) + binE0) / (2 * ((xLo : ℚ) / (2 : ℚ) ^ D)) +
      excN6Val D H b k a xLo hbStar bLoUb ((xLo : ℚ) / (2 : ℚ) ^ D) binE0 exactN6) +
    gNewExact ≤ (1 - 1 / (2 : ℚ) ^ 40) * (1 + 1 / (xHi : ℚ)) ∧ ca1 = ca' := by
  have hS64 : (0 : ℚ) < (S64 : ℚ) := by rw [S64_cast]; positivity
  have hSpos : (0 : ℚ) < (2 : ℚ) ^ D := by positivity
  have huLoPos : (0 : ℚ) < (xLo : ℚ) / (2 : ℚ) ^ D := div_pos (by exact_mod_cast hxLoPos) hSpos
  have h1tELe : (rLo64 (1 - envE.tail) : ℚ) / (S64 : ℚ) ≤ 1 - envE.tail := rLo64_le (le_of_lt htailE)
  have h1tEPosQ : (0 : ℚ) < (rLo64 (1 - envE.tail) : ℚ) / (S64 : ℚ) := div_pos (by exact_mod_cast h1tEPos) hS64
  by_cases ht1 : lossUp + excRatLinUp + gNewUp ≤ targetLo
  · simp only [ht1, decide_true, ↓reduceIte, Option.some.injEq] at hok
    have h1 : ((lossUp + excRatLinUp + gNewUp : ℕ) : ℚ) / (S64 : ℚ) ≤ (targetLo : ℚ) / (S64 : ℚ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast ht1) (le_of_lt hS64)
    push_cast at h1; rw [add_div, add_div] at h1
    exact ⟨by linarith only [h1, hlossUp, hexcRatLinUp, hgNewUp, htargetLo], hok⟩
  · simp only [ht1, decide_false, Bool.false_eq_true, ↓reduceIte] at hok
    have ⟨ht2, hcaEq⟩ := ite_some_eq_some hok
    rw [decide_eq_true_eq] at ht2
    set sb0 := (2 : ℚ) ^ D - hbStar
    have hExcPure := excCells_le_pureNat (xLo := xLo) hsbPos envE.cellP hs0 hcellPnn hallLt
    have h12 := excCellsPureNat_le_12 xLo sb0.num.toNat sb0.den
      (envE.cellP.map fun p => (p.num.toNat * S64 + p.den - 1) / p.den) (hs0.map fun h => (h.num.toNat, h.den))
    rw [hcellPE64] at hExcPure h12
    set ecTightN := excCellsPureNat12 xLo sb0.num.toNat sb0.den pre.cellPEN64 (hs0.map fun h => (h.num.toNat, h.den))
    have hecLe : excCellsOrig ≤ (ecTightN : ℚ) / ((S64 : ℚ) * (S96 : ℚ)) := by
      rw [hexcZipEq]; exact le_trans hExcPure (div_le_div_of_nonneg_right (by exact_mod_cast h12) (by positivity))
    set ecTight_div2uLo := (ecTightN * 2 ^ D + S96 * 2 * xLo - 1) / (S96 * 2 * xLo)
    have hecDiv : excCellsOrig / (2 * ((xLo : ℚ) / (2 : ℚ) ^ D)) ≤ (ecTight_div2uLo : ℚ) / (S64 : ℚ) := by
      have h1 := div_le_div_of_nonneg_right hecLe (by linarith only [huLoPos] : (0 : ℚ) ≤ 2 * ((xLo : ℚ) / (2 : ℚ) ^ D))
      have hS96pos : 0 < S96 := by rw [S96_eq]; positivity
      have hcd := div_le_div_of_nonneg_right (div_le_cdiv_nat (ecTightN * 2 ^ D) (S96 * 2 * xLo) (Nat.mul_pos (Nat.mul_pos hS96pos (by omega)) hxLoPos)) (le_of_lt hS64)
      have heq : (ecTightN : ℚ) / ((S64 : ℚ) * (S96 : ℚ)) / (2 * ((xLo : ℚ) / (2 : ℚ) ^ D)) =
          ((ecTightN * 2 ^ D : ℕ) : ℚ) / ((S96 * 2 * xLo : ℕ) : ℚ) / (S64 : ℚ) := by
        have hxQ : (0 : ℚ) < (xLo : ℚ) := by exact_mod_cast hxLoPos
        have hS96Q : (0 : ℚ) < (S96 : ℚ) := by rw [S96_cast]; positivity
        push_cast; field_simp
      rw [heq] at h1; unfold ecTight_div2uLo; exact le_trans h1 hcd
    have hterm1 : bLoUb * (excCellsOrig / (2 * ((xLo : ℚ) / (2 : ℚ) ^ D))) + excRest / (2 * ((xLo : ℚ) / (2 : ℚ) ^ D)) ≤
        ((mulUp64 bLoUbUp ecTight_div2uLo + excRest_div2uLo : ℕ) : ℚ) / (S64 : ℚ) := by
      have hm := le_trans (mul_le_mul hbLoUbUp hecDiv (div_nonneg hecOrigNN (by linarith only [huLoPos])) (div_nonneg (Nat.cast_nonneg _) (le_of_lt hS64)))
        (mulUp64_ge bLoUbUp ecTight_div2uLo)
      conv_rhs => rw [Nat.cast_add, add_div]
      linarith only [hm, hexcRestUp]
    have hdivE : (bLoUb * excCellsOrig + excRest) / (1 - envE.tail) / (2 * ((xLo : ℚ) / (2 : ℚ) ^ D)) ≤
        (divUp64 (mulUp64 bLoUbUp ecTight_div2uLo + excRest_div2uLo) (rLo64 (1 - envE.tail)) : ℚ) / (S64 : ℚ) := by
      have heq : (bLoUb * excCellsOrig + excRest) / (1 - envE.tail) / (2 * ((xLo : ℚ) / (2 : ℚ) ^ D)) =
          (bLoUb * (excCellsOrig / (2 * ((xLo : ℚ) / (2 : ℚ) ^ D))) + excRest / (2 * ((xLo : ℚ) / (2 : ℚ) ^ D))) / (1 - envE.tail) := by ring
      rw [heq]
      exact le_trans (div_le_div_of_nonneg_right hterm1 (le_of_lt htailE))
        (le_trans (div_le_div_of_nonneg_left (div_nonneg (Nat.cast_nonneg _) (le_of_lt hS64)) h1tEPosQ h1tELe)
          (divUp64_ge (mulUp64 bLoUbUp ecTight_div2uLo + excRest_div2uLo) h1tEPos))
    have hen6 := excN6Val_le_tightN64 (b := b) hH hk4 hxLoPos hbStarNN hsbPos hbLoUbNN hbLoUbUp hbinE_div hn6nn hokN6
    have hsplit : ((bLoUb * excCellsOrig + excRest) / (1 - envE.tail) + binE0) / (2 * ((xLo : ℚ) / (2 : ℚ) ^ D)) =
        (bLoUb * excCellsOrig + excRest) / (1 - envE.tail) / (2 * ((xLo : ℚ) / (2 : ℚ) ^ D)) + binE0 / (2 * ((xLo : ℚ) / (2 : ℚ) ^ D)) := by ring
    have h1 : ((lossUp + (divUp64 (mulUp64 bLoUbUp ecTight_div2uLo + excRest_div2uLo) (rLo64 (1 - envE.tail)) + binE_div2uLo +
        excN6ValTightN64 b (mkPrecomp0 D H k a) (2 ^ D) xLo hbStar.num.toNat hbStar.den sb0.num.toNat sb0.den bLoUbUp binE_div2uLo exactN6) + gNewUp : ℕ) : ℚ) / (S64 : ℚ) ≤
        (targetLo : ℚ) / (S64 : ℚ) := div_le_div_of_nonneg_right (by exact_mod_cast ht2) (le_of_lt hS64)
    have hsum : ∀ (a1 a2 a3 a4 a5 : ℕ), ((a1 + (a2 + a3 + a4) + a5 : ℕ) : ℚ) / (S64 : ℚ) =
        (a1 : ℚ) / (S64 : ℚ) + ((a2 : ℚ) / (S64 : ℚ) + (a3 : ℚ) / (S64 : ℚ) + (a4 : ℚ) / (S64 : ℚ)) + (a5 : ℚ) / (S64 : ℚ) := by
      intro a1 a2 a3 a4 a5; push_cast; ring
    rw [hsum] at h1; rw [hsplit]
    exact ⟨by linarith only [h1, hlossUp, hdivE, hbinE_div, hen6, hgNewUp, htargetLo], hcaEq⟩

private theorem checkIvFast3StepTail_sound {D v H b k a N : ℕ}
    {envE envD : PoisEnvCert} {exactN6 : Option ExactN6Cert}
    {excTabs nearTabs p1Tabs : List HingeTableCert}
    {deltaCands : List DeltaCandCert} {aux : UnifiedFastAux} {pre : IvPrecomp}
    {iv : IntervalCert} {ca1 ca' : IvCache3}
    {binE_div2uLo SbinEUp binEUp binDUp bLoUbUp lossUp excRest_div2uLo excRatLinUp meanPMulUp bHiUp bHiLo gNewUp price2Up targetLo : ℕ}
    (hH : D - H ≤ a * k) (hk4 : 4 ≤ k)
    (hrSorted : rGridSorted aux.rGrid = true)
    (hpDnn : envD.cellPLo.all (fun p => decide (0 ≤ p)) = true)
    (hcovNN : aux.covInfo.all (fun (p, m, v) => decide (0 ≤ p) && decide (0 ≤ m) && decide (0 ≤ m * m + v)) = true)
    (htailE : 0 < 1 - envE.tail) (htailD : 0 < 1 - envD.tail)
    (h1tEPos : 0 < rLo64 (1 - envE.tail)) (h1tDPos : 0 < rLo64 (1 - envD.tail))
    (hrestProbNN : 0 ≤ envE.restProb) (hrestPNN : 0 ≤ envE.restP) (hmeanPNN : 0 ≤ envE.meanPTot)
    (htailDNN : 0 ≤ envD.tail)
    (hnearNN : aux.nearSums.all (fun (_, s) => decide (0 ≤ s)) = true)
    (hp1NN : aux.p1Sums.all (fun (_, s) => decide (0 ≤ s)) = true)
    (hn6nn : ExactN6NN2 exactN6)
    (hnR30 : aux.rGrid.length ≤ 30)
    (hdcN : checkDcTreeN aux.dcTree pre.dcTreeN = true)
    (hsumCov : sumCovTriples (mkCovTriples aux.covInfo) = (pre.covSumPMN, pre.covSumPM2VN))
    (hcovTrEq : mkCovTriples aux.covInfo = pre.covTriples)
    (hcellPE64 : (envE.cellP.map fun p => (p.num.toNat * S64 + p.den - 1) / p.den) = pre.cellPEN64)
    (hcellPD64 : (envD.cellPLo.map fun p => (p.num.toNat * S64) / p.den) = pre.cellPLoN64)
    (hrGridEq : (aux.rGrid.map fun r => (r.num.toNat, r.den)) = pre.rGridPairs)
    (hdcLen : aux.dcLen = deltaCands.length)
    (hcellPE : envE.cellP.length = envE.cells.length)
    (hcellPnn : envE.cellP.all (fun p => decide (0 ≤ p)) = true)
    (hcellPD : envD.cellPLo.length = envD.cells.length)
    (hexcZip : allZipFast (fun (thr, hs) tab => decide (thr = tab.thr) && decide (hs.length = envE.cells.length) &&
        allZipFast (fun h ch => decide (h = ch.val)) hs tab.certs) aux.excVals excTabs = true)
    (hnearZip : allZipFast (fun (thr, s) tab => decide (thr = tab.thr) && decide (tab.certs.length = envE.cells.length) &&
        decide (s = sumZipFast (fun p ch => p * ch.val) envE.cellP tab.certs)) aux.nearSums nearTabs = true)
    (hp1Zip : allZipFast (fun (thr, s) tab => decide (thr = tab.thr) && decide (tab.certs.length = envE.cells.length) &&
        decide (s = sumZipFast (fun p ch => p * ch.val) envE.cellP tab.certs)) aux.p1Sums p1Tabs = true)
    (hcovInfo : checkCovInfo D H b k a envE envE.cellP envE.cells aux.covInfo = true)
    (hwf : aux.dcTree.checkWf = some deltaCands.length)
    (hdcZip : allZipFast (fun (c, rIdx, kVal) dc => decide (c = dc.cellIdx) && decide (rIdx < aux.rGrid.length) &&
        decide (aux.rGrid.getD rIdx 0 = dc.rEff) &&
        decide (kVal = if dc.pCut.val ≤ 1 then 1 - dc.pCut.val else 0)) aux.dcTree.toList deltaCands = true)
    (hxLo1 : 1 ≤ iv.xLo) (hxLoHi : iv.xLo ≤ iv.xHi) (h2xHi : 2 * iv.xHi < 2 ^ D)
    (hexcIdx : iv.excIdx < aux.excVals.length)
    (hbStarNN : 0 ≤ (aux.excVals.getD iv.excIdx (0, [])).1)
    (hbStarLt : (aux.excVals.getD iv.excIdx (0, [])).1 < (2 : ℚ) ^ D)
    (hallLt : ((aux.excVals.getD iv.excIdx (0, [])).2.all fun h =>
        decide (0 ≤ h) && decide (h < (2 : ℚ) ^ D - (aux.excVals.getD iv.excIdx (0, [])).1)) = true)
    (hokN6 : okExactN6 D H k a (aux.excVals.getD iv.excIdx (0, [])).1 ((2 : ℚ) ^ D) exactN6 = true)
    (h2xHi16 : 2 * iv.xHi < 16 * (2 ^ D - iv.xHi - 1))
    (hthrEq : (aux.excVals.getD iv.excIdx (0, [])).1 = (excTabs.getD iv.excIdx ⟨0, []⟩).thr) :
    let S : ℚ := (2 : ℚ) ^ D
    let uLo : ℚ := (iv.xLo : ℚ) / S
    let uHi : ℚ := (iv.xHi : ℚ) / S
    let Mscan := scanMb H b
    let lmaxHi := lmaxB H b iv.xHi
    let denHi : ℚ := S - ((iv.xHi + 2 ^ 32 + (Mscan - 1) * lmaxHi : ℕ) : ℚ)
    let lwHi : ℚ := (2 * (Mscan : ℚ) - 1) / ((Mscan : ℚ) * denHi)
    let xlw := (iv.xHi : ℚ) * lwHi
    let rTilt := binTilt D iv.xHi
    let binE0 := expUp (((rTilt - 1 : ℕ) : ℚ) * xlw) 12 64 / (rTilt : ℚ) ^ (envE.kMax + 1)
    let binD0 := expUp (((rTilt - 1 : ℕ) : ℚ) * xlw) 12 64 / (rTilt : ℚ) ^ (envD.kMax + 1)
    let bLoUb := (1 - uLo) / expLow uLo 16 64
    let hbStar := (aux.excVals.getD iv.excIdx (0, [])).1
    let hs0 := (aux.excVals.getD iv.excIdx (0, [])).2
    let excRest := if bLoUb * envE.restProb ≤ uLo * envE.restP then bLoUb * envE.restProb else uLo * envE.restP
    let excCellsOrig := ((List.range envE.cells.length).map fun i =>
      let p := envE.cellP.getD i 0
      let h := ((excTabs.getD iv.excIdx ⟨0, []⟩).certs.getD i defChernoff).val
      let a0 := h / (S - (excTabs.getD iv.excIdx ⟨0, []⟩).thr)
      let lin := (iv.xLo : ℚ) * a0
      let expB := if lin / (1 - a0) < 16 then 1 - 1 / expUp (lin / (1 - a0)) 12 64 else 1
      p * (if lin ≤ expB then lin else expB)).sum
    excCellsOrig = sumZipFast (fun p h =>
      let a0 := h / (S - hbStar)
      let lin := (iv.xLo : ℚ) * a0
      let expB := if lin / (1 - a0) < 16 then 1 - 1 / expUp (lin / (1 - a0)) 12 64 else 1
      p * (if lin ≤ expB then lin else expB)) envE.cellP hs0 →
    0 ≤ excCellsOrig →
    0 ≤ binE0 → 0 ≤ binD0 →
    binE0 / (2 * uLo) ≤ (binE_div2uLo : ℚ) / (S64 : ℚ) →
    S * binE0 ≤ (SbinEUp : ℚ) / (S64 : ℚ) →
    binE0 ≤ (binEUp : ℚ) / (S64 : ℚ) →
    binD0 ≤ (binDUp : ℚ) / (S64 : ℚ) →
    0 ≤ bLoUb →
    bLoUb ≤ (bLoUbUp : ℚ) / (S64 : ℚ) →
    (1 - iv.bLo) / (2 * uLo) ≤ (lossUp : ℚ) / (S64 : ℚ) →
    excRest / (2 * uLo) ≤ (excRest_div2uLo : ℚ) / (S64 : ℚ) →
    ((bLoUb * excCellsOrig + excRest) / (1 - envE.tail) + binE0) / (2 * uLo) +
        excN6Val D H b k a iv.xLo hbStar bLoUb uLo binE0 exactN6 ≤ (excRatLinUp : ℚ) / (S64 : ℚ) →
    envE.meanPTot / (1 - envE.tail) + S * binE0 ≤ (meanPMulUp : ℚ) / (S64 : ℚ) →
    iv.bHi ≤ (bHiUp : ℚ) / (S64 : ℚ) →
    (bHiLo : ℚ) / (S64 : ℚ) ≤ iv.bHi →
    (lwHi / 2) * ((envE.meanPTot / (1 - envE.tail) + S * binE0) *
      (1 + if iv.useBellman = true then ((k + 1 : ℕ) : ℚ) * (iv.bHi / 1561) else 0)) ≤ (gNewUp : ℚ) / (S64 : ℚ) →
    (uHi * lwHi / 2) * (envE.meanPTot / (1 - envE.tail) + S * binE0) ≤ (price2Up : ℚ) / (S64 : ℚ) →
    (targetLo : ℚ) / (S64 : ℚ) ≤ (1 - 1 / (2 : ℚ) ^ 40) * (1 + 1 / (iv.xHi : ℚ)) →
    (decide (1 ≤ iv.xLo) && decide (iv.xLo ≤ iv.xHi) && decide (2 * iv.xHi < 2 ^ D) &&
     decide (iv.xHi + 2 ^ 32 + (Mscan - 1) * lmaxHi + (2 * Mscan - 1) ≤ 2 ^ D) &&
     decide (((rTilt - 1 : ℕ) : ℚ) * xlw < 4096) &&
     decide ((2 * (iv.xHi : ℚ)) / (S - (iv.xHi : ℚ) - 1) < 16) &&
     decide (iv.excIdx < excTabs.length) &&
     decide (0 ≤ hbStar) && decide (hbStar < S) &&
     decide (0 ≤ hbStar / (1 - hbStar / S) - 1) &&
     decide (uLo * (hbStar / (1 - hbStar / S) - 1) < 16) &&
     (decide (hbStar / (1 - hbStar / S) - 1 ≤ 1) ||
       decide ((1 - uLo) * expUp (uLo * (hbStar / (1 - hbStar / S) - 1)) 14 64 ≤ 1)) &&
     decide (0 ≤ iv.bLo) &&
     (decide (iv.bLo ≤ (1 - uLo) * (1 - uLo)) ||
       (decide ((iv.xLo : ℚ) / (S - 1) < 16) && decide (iv.bLo * expUp ((iv.xLo : ℚ) / (S - 1)) 14 64 ≤ 1 - uLo))) &&
     decide (0 ≤ iv.bHi) &&
     (decide (iv.bHi ≤ (1 - 1 / S) * (1 - uHi) * (1 - uHi)) ||
       (decide ((iv.xHi : ℚ) / (S - 1) < 16) && decide (iv.bHi * expUp ((iv.xHi : ℚ) / (S - 1)) 14 64 ≤ (1 - 1 / S) * (1 - uHi)))) &&
     ((List.range envE.cells.length).all fun i =>
       decide (((excTabs.getD iv.excIdx ⟨0, []⟩).certs.getD i defChernoff).val < S - hbStar)) &&
     okExactN6 D H k a hbStar S exactN6) = true →
    IvCache3Valid D H k a envE envD exactN6 aux pre ca1 →
    checkIvFast3StepTail D v H b k N (mkPrecomp0 D H k a) envE envD exactN6 aux pre
      (2 ^ D) Mscan aux.rGrid.length (((2 * 2 ^ (H - b) - 1) * S64 + 2 ^ (H - b) - 1) / 2 ^ (H - b))
      (rLo64 (1 - envE.tail)) (rLo64 (1 - envD.tail)) (rUp64 (1 - envD.tail)) (rUp64 envD.tail)
      envE.restProb.num.toNat envE.restProb.den envE.restP.num.toNat envE.restP.den
      iv lmaxHi binE_div2uLo SbinEUp binEUp binDUp
      hbStar.num.toNat hbStar.den (S - hbStar).num.toNat (S - hbStar).den
      (hs0.map fun h => (h.num.toNat, h.den))
      bLoUbUp lossUp excRest_div2uLo excRatLinUp meanPMulUp bHiUp bHiLo gNewUp price2Up targetLo ca1 = some ca' →
    checkInterval D v H b k a N envE envD exactN6 excTabs nearTabs p1Tabs deltaCands iv = true ∧
    IvCache3Valid D H k a envE envD exactN6 aux pre ca' := by
  intro S uLo uHi Mscan lmaxHi denHi lwHi xlw rTilt binE0 binD0 bLoUb hbStar hs0 excRest excCellsOrig
    hexcZipEq hecOrigNN hbinE0NN hbinD0NN hbinE_div hSbinE hbinEUp hbinDUp hbLoUbNN hbLoUbUp hlossUp
    hexcRestUp hexcRatLinUp hmeanPUp hbHiUp hbHiLo hgNewUp hprice2Up htargetLo hOkCommonOrig hca1 hok
  unfold checkIvFast3StepTail at hok; dsimp only at hok
  cases hBell : iv.useBellman with
  | false =>
      simp only [hBell, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hok hgNewUp
      have ⟨hTotOrig, hcaEq⟩ := step_nonBellman_sound hH hk4 (by omega) hbStarNN (sub_pos.mpr hbStarLt)
        htailE h1tEPos hcellPnn hallLt hcellPE64 hn6nn hokN6 hexcZipEq hecOrigNN hbLoUbNN hbLoUbUp
        hbinE_div hlossUp hexcRestUp hexcRatLinUp hgNewUp htargetLo hok
      subst hcaEq
      refine ⟨?_, hca1⟩
      unfold checkInterval; dsimp only; rw [hBell]
      simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, ↓reduceIte]
      rw [← hthrEq]; unfold excCellsOrig at hTotOrig; rw [← hthrEq] at hTotOrig
      exact Bool.and_eq_true _ _ |>.mpr ⟨hOkCommonOrig, decide_eq_true hTotOrig⟩
  | true =>
      simp only [hBell, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok hgNewUp
      exact checkIvFast3Bellman_sound hH hk4 hrSorted hpDnn hcovNN htailE htailD h1tEPos h1tDPos
        hrestProbNN hrestPNN hmeanPNN htailDNN hnearNN hp1NN hn6nn hnR30 hdcN hsumCov hcovTrEq
        hcellPE64 hcellPD64 hrGridEq hdcLen hcellPE hcellPnn hcellPD hexcZip hnearZip hp1Zip
        hcovInfo hwf hdcZip hBell hxLo1 hxLoHi h2xHi hexcIdx hbStarNN hbStarLt hallLt hokN6 h2xHi16
        hbinE0NN hbinD0NN hbinE_div hSbinE hbinEUp hbinDUp hbLoUbNN hbLoUbUp hlossUp hexcRestUp
        hexcRatLinUp hmeanPUp hbHiUp hbHiLo hgNewUp hprice2Up htargetLo hOkCommonOrig hca1 hok

private theorem checkIvFast3StepAfterExc_sound {D v H b k a N : ℕ}
    {envE envD : PoisEnvCert} {exactN6 : Option ExactN6Cert}
    {excTabs nearTabs p1Tabs : List HingeTableCert}
    {deltaCands : List DeltaCandCert} {aux : UnifiedFastAux} {pre : IvPrecomp}
    {iv : IntervalCert} {ca1 ca' : IvCache3}
    {binE_div2uLo SbinEUp binEUp binDUp : ℕ}
    (hH : D - H ≤ a * k) (hk4 : 4 ≤ k)
    (hrSorted : rGridSorted aux.rGrid = true)
    (hpDnn : envD.cellPLo.all (fun p => decide (0 ≤ p)) = true)
    (hcovNN : aux.covInfo.all (fun (p, m, v) => decide (0 ≤ p) && decide (0 ≤ m) && decide (0 ≤ m * m + v)) = true)
    (htailE : 0 < 1 - envE.tail) (htailD : 0 < 1 - envD.tail)
    (h1tEPos : 0 < rLo64 (1 - envE.tail)) (h1tDPos : 0 < rLo64 (1 - envD.tail))
    (hrestProbNN : 0 ≤ envE.restProb) (hrestPNN : 0 ≤ envE.restP) (hmeanPNN : 0 ≤ envE.meanPTot)
    (htailDNN : 0 ≤ envD.tail)
    (hnearNN : aux.nearSums.all (fun (_, s) => decide (0 ≤ s)) = true)
    (hp1NN : aux.p1Sums.all (fun (_, s) => decide (0 ≤ s)) = true)
    (hn6nn : ExactN6NN2 exactN6)
    (hnR30 : aux.rGrid.length ≤ 30)
    (hdcN : checkDcTreeN aux.dcTree pre.dcTreeN = true)
    (hsumCov : sumCovTriples (mkCovTriples aux.covInfo) = (pre.covSumPMN, pre.covSumPM2VN))
    (hcovTrEq : mkCovTriples aux.covInfo = pre.covTriples)
    (hcellPE64 : (envE.cellP.map fun p => (p.num.toNat * S64 + p.den - 1) / p.den) = pre.cellPEN64)
    (hcellPD64 : (envD.cellPLo.map fun p => (p.num.toNat * S64) / p.den) = pre.cellPLoN64)
    (hrGridEq : (aux.rGrid.map fun r => (r.num.toNat, r.den)) = pre.rGridPairs)
    (hdcLen : aux.dcLen = deltaCands.length)
    (hcellPE : envE.cellP.length = envE.cells.length)
    (hcellPnn : envE.cellP.all (fun p => decide (0 ≤ p)) = true)
    (hcellPD : envD.cellPLo.length = envD.cells.length)
    (hexcZip : allZipFast (fun (thr, hs) tab => decide (thr = tab.thr) && decide (hs.length = envE.cells.length) &&
        allZipFast (fun h ch => decide (h = ch.val)) hs tab.certs) aux.excVals excTabs = true)
    (hnearZip : allZipFast (fun (thr, s) tab => decide (thr = tab.thr) && decide (tab.certs.length = envE.cells.length) &&
        decide (s = sumZipFast (fun p ch => p * ch.val) envE.cellP tab.certs)) aux.nearSums nearTabs = true)
    (hp1Zip : allZipFast (fun (thr, s) tab => decide (thr = tab.thr) && decide (tab.certs.length = envE.cells.length) &&
        decide (s = sumZipFast (fun p ch => p * ch.val) envE.cellP tab.certs)) aux.p1Sums p1Tabs = true)
    (hcovInfo : checkCovInfo D H b k a envE envE.cellP envE.cells aux.covInfo = true)
    (hwf : aux.dcTree.checkWf = some deltaCands.length)
    (hdcZip : allZipFast (fun (c, rIdx, kVal) dc => decide (c = dc.cellIdx) && decide (rIdx < aux.rGrid.length) &&
        decide (aux.rGrid.getD rIdx 0 = dc.rEff) &&
        decide (kVal = if dc.pCut.val ≤ 1 then 1 - dc.pCut.val else 0)) aux.dcTree.toList deltaCands = true)
    (hxLo1 : 1 ≤ iv.xLo) (hxLoHi : iv.xLo ≤ iv.xHi) (h2xHi : 2 * iv.xHi < 2 ^ D)
    (hdenBound : iv.xHi + 2 ^ 32 + (scanMb H b - 1) * lmaxB H b iv.xHi + (2 * scanMb H b - 1) ≤ 2 ^ D)
    (hexcIdx : iv.excIdx < aux.excVals.length)
    (hMscanPos : 0 < scanMb H b)
    (hTiltLtN : (binTilt D iv.xHi - 1) * iv.xHi * (2 * scanMb H b - 1) <
      4096 * (scanMb H b * (2 ^ D - (iv.xHi + 2 ^ 32 + (scanMb H b - 1) * lmaxB H b iv.xHi)))) :
    let S : ℚ := (2 : ℚ) ^ D
    let uLo : ℚ := (iv.xLo : ℚ) / S
    let Mscan := scanMb H b
    let lmaxHi := lmaxB H b iv.xHi
    let denHiN := 2 ^ D - (iv.xHi + 2 ^ 32 + (Mscan - 1) * lmaxHi)
    let denHi : ℚ := S - ((iv.xHi + 2 ^ 32 + (Mscan - 1) * lmaxHi : ℕ) : ℚ)
    let lwHi : ℚ := (2 * (Mscan : ℚ) - 1) / ((Mscan : ℚ) * denHi)
    let xlw := (iv.xHi : ℚ) * lwHi
    let rTilt := binTilt D iv.xHi
    let binE0 := expUp (((rTilt - 1 : ℕ) : ℚ) * xlw) 12 64 / (rTilt : ℚ) ^ (envE.kMax + 1)
    let binD0 := expUp (((rTilt - 1 : ℕ) : ℚ) * xlw) 12 64 / (rTilt : ℚ) ^ (envD.kMax + 1)
    let hbStar := (aux.excVals.getD iv.excIdx (0, [])).1
    let hs0 := (aux.excVals.getD iv.excIdx (0, [])).2
    let sb0 := S - hbStar
    0 ≤ binE0 → 0 ≤ binD0 →
    binE0 / (2 * uLo) ≤ (binE_div2uLo : ℚ) / (S64 : ℚ) →
    S * binE0 ≤ (SbinEUp : ℚ) / (S64 : ℚ) →
    binE0 ≤ (binEUp : ℚ) / (S64 : ℚ) →
    binD0 ≤ (binDUp : ℚ) / (S64 : ℚ) →
    IvCache3Valid D H k a envE envD exactN6 aux pre ca1 →
    checkIvFast3StepAfterExc D v H b k N (mkPrecomp0 D H k a) envE envD exactN6 aux pre
      S (2 ^ D) Mscan aux.rGrid.length
      (((2 * 2 ^ (H - b) - 1) * S64 + 2 ^ (H - b) - 1) / 2 ^ (H - b))
      (rLo64 (1 - envE.tail)) (rLo64 (1 - envD.tail)) (rUp64 (1 - envD.tail)) (rUp64 envD.tail)
      envE.restProb.num.toNat envE.restProb.den envE.restP.num.toNat envE.restP.den (rUp64 envE.meanPTot)
      iv lmaxHi denHiN binE_div2uLo SbinEUp binEUp binDUp
      hbStar hbStar.num.toNat hbStar.den sb0.num.toNat sb0.den (hs0.map fun h => (h.num.toNat, h.den))
      (hs0.all fun h => decide (0 ≤ h) && decide (h < sb0)) (sumPHNat envE.cellP hs0)
      (exactN6HBarN96 (mkPrecomp0 D H k a) 2 hbStar exactN6)
      (exactN6HBarN96 (mkPrecomp0 D H k a) 3 hbStar exactN6) ca1 = some ca' →
    checkInterval D v H b k a N envE envD exactN6 excTabs nearTabs p1Tabs deltaCands iv = true ∧
    IvCache3Valid D H k a envE envD exactN6 aux pre ca' := by
  intro S uLo Mscan lmaxHi denHiN denHi lwHi xlw rTilt binE0 binD0 hbStar hs0 sb0
    hbinE0NN hbinD0NN hbinE_div hSbinE hbinEUp hbinDUp hca1 hok
  have hS64 : (0 : ℚ) < (S64 : ℚ) := by rw [S64_cast]; positivity
  have hS64pos : 0 < S64 := by rw [S64_eq]; positivity
  have hS96 : (0 : ℚ) < (S96 : ℚ) := by rw [S96_cast]; positivity
  have hS128 : (0 : ℚ) < (S128 : ℚ) := by rw [S128_cast]; positivity
  have hS128Eq : (S128 : ℚ) = (S64 : ℚ) * (S64 : ℚ) := by rw [S128_cast, S64_cast]; ring
  have hSpos : (0 : ℚ) < S := by positivity
  have hSDnat : 0 < 2 ^ D := by positivity
  have hxLoPos : 0 < iv.xLo := by omega
  have hxHiPos : 0 < iv.xHi := by omega
  have huLoPos : 0 < uLo := div_pos (by exact_mod_cast hxLoPos) hSpos
  set uHi : ℚ := (iv.xHi : ℚ) / S
  have hdenHiPos : 0 < denHiN := by unfold denHiN Mscan lmaxHi; omega
  have hdenHiEq : (denHiN : ℚ) = denHi := by
    unfold denHiN denHi S Mscan lmaxHi; rw [Nat.cast_sub (by omega)]; push_cast; rfl
  have hrTiltDenPos : 0 < Mscan * denHiN := Nat.mul_pos hMscanPos hdenHiPos
  unfold checkIvFast3StepAfterExc at hok; dsimp only at hok
  have ⟨hExcHdr, hok⟩ := ite_not_none_eq_some hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hExcHdr
  rcases hExcHdr with ⟨⟨⟨hallLt, hbStarNN⟩, hbStarLt⟩, hokN6Fast⟩
  have hsbPos : 0 < sb0 := sub_pos.mpr hbStarLt
  have hsbNpos : 0 < sb0.num.toNat := by
    have h1 : (0 : ℚ) < (sb0.num.toNat : ℚ) / (sb0.den : ℚ) := by rwa [rat_nonneg_eq_div (le_of_lt hsbPos)]
    rw [lt_div_iff₀ (by exact_mod_cast sb0.den_pos), zero_mul] at h1; exact_mod_cast h1
  have ⟨hcDenLe, hok⟩ := ite_not_none_eq_some hok
  rw [decide_eq_true_eq] at hcDenLe
  have ⟨hcsLt16, hok⟩ := ite_not_none_eq_some hok
  rw [decide_eq_true_eq] at hcsLt16
  have ⟨hOkMain, hok⟩ := ite_not_none_eq_some hok
  have hm3 := Bool.and_eq_true _ _ |>.mp hOkMain
  have hm2 := Bool.and_eq_true _ _ |>.mp hm3.1
  have hm1 := Bool.and_eq_true _ _ |>.mp hm2.1
  have h2xHi16 : 2 * iv.xHi < 16 * (2 ^ D - iv.xHi - 1) := decide_eq_true_eq.mp hm3.2
  have ⟨hthrEq, hhsLen, hcertsZip, hokN6, hbLoNN, hbHiNN, hOkCommonOrig⟩ :=
    step_okCommon_sound hH hexcZip hxLo1 hxLoHi h2xHi hdenBound hexcIdx hMscanPos hTiltLtN
      hallLt hbStarNN hbStarLt hokN6Fast hcDenLe hcsLt16 hm1.1 hm1.2 hm2.2 h2xHi16
  unfold checkIvFast3StepBounds at hok
  -- Lift `bLoUbUp`, `lossUp`, `excRest_div2uLo`, `excRatLinUp`, `meanPMulUp`, `bHiUp`, `bHiLo`, `gNewUp`, `price2Up`, `targetLo`
  set bLoUb := (1 - uLo) / expLow uLo 16 64
  set expLoU := expLowNat S64 iv.xLo (2 ^ D) 16
  have hExpLoUEq : (expLoU : ℚ) / (S64 : ℚ) = expLow uLo 16 64 := by
    have huNN : 0 ≤ uLo := le_of_lt huLoPos
    have h := expLow_eq_expLowNat 64 huNN 16
    rw [← S64_eq, ← S64_cast] at h
    have huEq : (iv.xLo : ℚ) / ((2 ^ D : ℕ) : ℚ) = uLo := by unfold uLo S; push_cast; rfl
    have h2 := expLowNat_eq_of_div_eq S64 (p₂ := uLo.num.toNat) (q₂ := uLo.den) hSDnat uLo.den_pos
      (by rw [huEq, rat_nonneg_eq_div huNN]) 16
    unfold expLoU; rw [h2]; exact h.symm
  have hexpLoUPos : 0 < expLoU := Nat.lt_of_lt_of_le (by rw [S64_eq]; positivity) (scale_le_expLowNat ..)
  have hbLoUbNN : 0 ≤ bLoUb := by
    unfold bLoUb; rw [← hExpLoUEq]
    have h1 : (iv.xLo : ℚ) ≤ S := by unfold S; exact_mod_cast (by omega : iv.xLo ≤ 2 ^ D)
    have h2 : uLo ≤ 1 := by unfold uLo; rw [div_le_one hSpos]; exact h1
    exact div_nonneg (by linarith only [h2]) (by positivity)
  set bLoUbUp := ((2 ^ D - iv.xLo) * S128 + 2 ^ D * expLoU - 1) / (2 ^ D * expLoU)
  have hbLoUbUp : bLoUb ≤ (bLoUbUp : ℚ) / (S64 : ℚ) := by
    have hcd := div_le_div_of_nonneg_right (div_le_cdiv_nat ((2 ^ D - iv.xLo) * S128) (2 ^ D * expLoU) (Nat.mul_pos hSDnat hexpLoUPos)) (le_of_lt hS64)
    have heq : (((2 ^ D - iv.xLo) * S128 : ℕ) : ℚ) / ((2 ^ D * expLoU : ℕ) : ℚ) / (S64 : ℚ) = bLoUb := by
      unfold bLoUb; rw [← hExpLoUEq]
      have h1sub : 1 - uLo = ((2 ^ D - iv.xLo : ℕ) : ℚ) / S := by
        unfold uLo S; rw [Nat.cast_sub (by omega : iv.xLo ≤ 2 ^ D)]; push_cast; field_simp
      rw [h1sub]; unfold S; push_cast; rw [hS128Eq]
      have hexpQ : (0 : ℚ) < (expLoU : ℚ) := by exact_mod_cast hexpLoUPos
      field_simp
    unfold bLoUbUp; linarith only [hcd, heq]
  set lossUp := if iv.bLo.den ≤ iv.bLo.num.toNat then 0 else ((iv.bLo.den - iv.bLo.num.toNat) * 2 ^ D * S64 + iv.bLo.den * 2 * iv.xLo - 1) / (iv.bLo.den * 2 * iv.xLo)
  have hlossUp : (1 - iv.bLo) / (2 * uLo) ≤ (lossUp : ℚ) / (S64 : ℚ) := by
    unfold lossUp; split_ifs with hge
    · simp only [Nat.cast_zero, zero_div]
      have h1 : 1 ≤ iv.bLo := by
        rw [← rat_nonneg_eq_div hbLoNN, one_le_div (by exact_mod_cast iv.bLo.den_pos)]; exact_mod_cast hge
      exact div_nonpos_of_nonpos_of_nonneg (by linarith only [h1]) (by linarith only [huLoPos])
    · have hlt : iv.bLo.num.toNat ≤ iv.bLo.den := by omega
      have hcd := div_le_div_of_nonneg_right (div_le_cdiv_nat ((iv.bLo.den - iv.bLo.num.toNat) * 2 ^ D * S64) (iv.bLo.den * 2 * iv.xLo) (by positivity)) (le_of_lt hS64)
      have heq : (((iv.bLo.den - iv.bLo.num.toNat) * 2 ^ D * S64 : ℕ) : ℚ) / ((iv.bLo.den * 2 * iv.xLo : ℕ) : ℚ) / (S64 : ℚ) =
          (1 - iv.bLo) / (2 * uLo) := by
        have hd : (0 : ℚ) < (iv.bLo.den : ℚ) := by exact_mod_cast iv.bLo.den_pos
        conv_rhs => rw [← rat_nonneg_eq_div hbLoNN]
        unfold uLo S; push_cast; rw [Nat.cast_sub hlt]; field_simp
      rw [heq] at hcd; exact hcd
  set excRest := if bLoUb * envE.restProb ≤ uLo * envE.restP then bLoUb * envE.restProb else uLo * envE.restP
  set er1 := (bLoUbUp * envE.restProb.num.toNat * 2 ^ D + envE.restProb.den * 2 * iv.xLo - 1) / (envE.restProb.den * 2 * iv.xLo)
  set er2 := (envE.restP.num.toNat * S64 + 2 * envE.restP.den - 1) / (2 * envE.restP.den)
  set excRest_div2uLo := Nat.min er1 er2
  have hexcRestUp : excRest / (2 * uLo) ≤ (excRest_div2uLo : ℚ) / (S64 : ℚ) := by
    have her1 : bLoUb * envE.restProb / (2 * uLo) ≤ (er1 : ℚ) / (S64 : ℚ) := by
      have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hbLoUbUp hrestProbNN) (by linarith only [huLoPos] : (0 : ℚ) ≤ 2 * uLo)
      have hcd := div_le_div_of_nonneg_right (div_le_cdiv_nat (bLoUbUp * envE.restProb.num.toNat * 2 ^ D) (envE.restProb.den * 2 * iv.xLo) (by positivity)) (le_of_lt hS64)
      have hd : (0 : ℚ) < (envE.restProb.den : ℚ) := by exact_mod_cast envE.restProb.den_pos
      have heq : ((bLoUbUp : ℚ) / (S64 : ℚ)) * envE.restProb / (2 * uLo) =
          ((bLoUbUp * envE.restProb.num.toNat * 2 ^ D : ℕ) : ℚ) / ((envE.restProb.den * 2 * iv.xLo : ℕ) : ℚ) / (S64 : ℚ) := by
        conv_lhs => rw [← rat_nonneg_eq_div hrestProbNN]
        unfold uLo S; push_cast; field_simp
      unfold er1; rw [heq] at h1; exact le_trans h1 hcd
    have her2 : uLo * envE.restP / (2 * uLo) ≤ (er2 : ℚ) / (S64 : ℚ) := by
      have hcd := div_le_div_of_nonneg_right (div_le_cdiv_nat (envE.restP.num.toNat * S64) (2 * envE.restP.den) (by positivity)) (le_of_lt hS64)
      have hd : (0 : ℚ) < (envE.restP.den : ℚ) := by exact_mod_cast envE.restP.den_pos
      have heq : uLo * envE.restP / (2 * uLo) = ((envE.restP.num.toNat * S64 : ℕ) : ℚ) / ((2 * envE.restP.den : ℕ) : ℚ) / (S64 : ℚ) := by
        conv_lhs => rw [← rat_nonneg_eq_div hrestPNN]
        push_cast; field_simp
      unfold er2; rw [heq]; exact hcd
    unfold excRest_div2uLo
    by_cases hmn : er1 ≤ er2
    · simp only [Nat.min_def, hmn, ↓reduceIte]
      exact le_trans (div_le_div_of_nonneg_right (by unfold excRest; split_ifs <;> linarith) (by linarith only [huLoPos])) her1
    · simp only [Nat.min_def, hmn, ↓reduceIte]
      exact le_trans (div_le_div_of_nonneg_right (by unfold excRest; split_ifs <;> linarith) (by linarith only [huLoPos])) her2
  set excCellsOrig := ((List.range envE.cells.length).map fun i =>
    let p := envE.cellP.getD i 0
    let h := ((excTabs.getD iv.excIdx ⟨0, []⟩).certs.getD i defChernoff).val
    let a0 := h / (S - (excTabs.getD iv.excIdx ⟨0, []⟩).thr)
    let lin := (iv.xLo : ℚ) * a0
    let expB := if lin / (1 - a0) < 16 then 1 - 1 / expUp (lin / (1 - a0)) 12 64 else 1
    p * (if lin ≤ expB then lin else expB)).sum
  have hexcZipEq : excCellsOrig = sumZipFast (fun p h =>
      let a0 := h / sb0
      let lin := (iv.xLo : ℚ) * a0
      let expB := if lin / (1 - a0) < 16 then 1 - 1 / expUp (lin / (1 - a0)) 12 64 else 1
      p * (if lin ≤ expB then lin else expB)) envE.cellP hs0 := by
    rw [← sumZipFast_eq_range' _ 0 0 envE.cellP hs0 envE.cells.length hcellPE hhsLen]
    unfold excCellsOrig; congr 1; apply List.map_congr_left; intro i hi; rw [List.mem_range] at hi
    have hch := allZipFast_getD' 0 defChernoff hcertsZip i (by omega)
    rw [decide_eq_true_eq] at hch
    dsimp only; rw [← hthrEq, ← hch]
  have hecOrigNN : 0 ≤ excCellsOrig := by
    rw [hexcZipEq]
    have hgo : ∀ ps hs, ps.all (fun p => decide (0 ≤ p)) = true →
        hs.all (fun h => decide (0 ≤ h) && decide (h < sb0)) = true →
        0 ≤ sumZipFast (fun p h =>
          let a0 := h / sb0
          let lin := (iv.xLo : ℚ) * a0
          let expB := if lin / (1 - a0) < 16 then 1 - 1 / expUp (lin / (1 - a0)) 12 64 else 1
          p * (if lin ≤ expB then lin else expB)) ps hs := by
      intro ps hs hps hhs
      induction ps generalizing hs with
      | nil => simp [sumZipFast]
      | cons p ps' ih =>
          cases hs with
          | nil => simp [sumZipFast]
          | cons h hs' =>
              simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hps hhs
              simp only [sumZipFast]
              have ht := (excTerm_le_pureNat (xLo := iv.xLo) hsbPos hhs.1.1 hhs.1.2).1
              exact add_nonneg (mul_nonneg hps.1 ht) (ih hs' hps.2 hhs.2)
    exact hgo envE.cellP hs0 hcellPnn hallLt
  have h1tELe : (rLo64 (1 - envE.tail) : ℚ) / (S64 : ℚ) ≤ 1 - envE.tail := rLo64_le (le_of_lt htailE)
  have h1tEPosQ : (0 : ℚ) < (rLo64 (1 - envE.tail) : ℚ) / (S64 : ℚ) := div_pos (by exact_mod_cast h1tEPos) hS64
  set excCellsLin_div2uLo := (2 ^ D * sumPHNat envE.cellP hs0 * sb0.den + 2 * 4294967296 * sb0.num.toNat - 1) / (2 * 4294967296 * sb0.num.toNat)
  have hecLinDiv : excCellsOrig / (2 * uLo) ≤ (excCellsLin_div2uLo : ℚ) / (S64 : ℚ) := by
    have hsum := sumPHNat_ge (xLo := iv.xLo) hsbPos envE.cellP hs0 hcellPnn hallLt
    rw [← hexcZipEq] at hsum
    have h1 := div_le_div_of_nonneg_right hsum (by linarith only [huLoPos] : (0 : ℚ) ≤ 2 * uLo)
    have hcd := div_le_div_of_nonneg_right (div_le_cdiv_nat (2 ^ D * sumPHNat envE.cellP hs0 * sb0.den) (2 * 4294967296 * sb0.num.toNat) (by positivity)) (le_of_lt hS64)
    have hsbD : (0 : ℚ) < (sb0.den : ℚ) := by exact_mod_cast sb0.den_pos
    have hsbNQ : (0 : ℚ) < (sb0.num.toNat : ℚ) := by exact_mod_cast hsbNpos
    have heq : (iv.xLo : ℚ) * (sumPHNat envE.cellP hs0 : ℚ) / (S96 : ℚ) / sb0 / (2 * uLo) =
        ((2 ^ D * sumPHNat envE.cellP hs0 * sb0.den : ℕ) : ℚ) / ((2 * 4294967296 * sb0.num.toNat : ℕ) : ℚ) / (S64 : ℚ) := by
      conv_lhs => rw [← rat_nonneg_eq_div (le_of_lt hsbPos)]
      unfold uLo S; rw [S96_cast, S64_cast]; push_cast; field_simp; ring
    rw [heq] at h1; unfold excCellsLin_div2uLo; exact le_trans h1 hcd
  set en6Lin := excN6ValLinN64 b (2 ^ D) iv.xLo sb0.num.toNat sb0.den bLoUbUp binE_div2uLo
    (exactN6HBarN96 (mkPrecomp0 D H k a) 2 hbStar exactN6) (exactN6HBarN96 (mkPrecomp0 D H k a) 3 hbStar exactN6) exactN6
  set excRatLinUp := divUp64 (mulUp64 bLoUbUp excCellsLin_div2uLo + excRest_div2uLo) (rLo64 (1 - envE.tail)) + binE_div2uLo + en6Lin
  have hexcRatLinUp : ((bLoUb * excCellsOrig + excRest) / (1 - envE.tail) + binE0) / (2 * uLo) +
      excN6Val D H b k a iv.xLo hbStar bLoUb uLo binE0 exactN6 ≤ (excRatLinUp : ℚ) / (S64 : ℚ) := by
    have hterm1 : bLoUb * (excCellsOrig / (2 * uLo)) + excRest / (2 * uLo) ≤
        ((mulUp64 bLoUbUp excCellsLin_div2uLo + excRest_div2uLo : ℕ) : ℚ) / (S64 : ℚ) := by
      have hm := le_trans (mul_le_mul hbLoUbUp hecLinDiv (div_nonneg hecOrigNN (by linarith only [huLoPos])) (div_nonneg (Nat.cast_nonneg _) (le_of_lt hS64)))
        (mulUp64_ge bLoUbUp excCellsLin_div2uLo)
      conv_rhs => rw [Nat.cast_add, add_div]
      linarith only [hm, hexcRestUp]
    have hdivE : (bLoUb * excCellsOrig + excRest) / (1 - envE.tail) / (2 * uLo) ≤
        (divUp64 (mulUp64 bLoUbUp excCellsLin_div2uLo + excRest_div2uLo) (rLo64 (1 - envE.tail)) : ℚ) / (S64 : ℚ) := by
      have heq : (bLoUb * excCellsOrig + excRest) / (1 - envE.tail) / (2 * uLo) =
          (bLoUb * (excCellsOrig / (2 * uLo)) + excRest / (2 * uLo)) / (1 - envE.tail) := by ring
      rw [heq]
      exact le_trans (div_le_div_of_nonneg_right hterm1 (le_of_lt htailE))
        (le_trans (div_le_div_of_nonneg_left (div_nonneg (Nat.cast_nonneg _) (le_of_lt hS64)) h1tEPosQ h1tELe)
          (divUp64_ge (mulUp64 bLoUbUp excCellsLin_div2uLo + excRest_div2uLo) h1tEPos))
    have hen6 := excN6Val_le_linN64 (b := b) hH hxLoPos hsbPos hbLoUbNN hbLoUbUp hbinE_div hn6nn
    have hsplit : ((bLoUb * excCellsOrig + excRest) / (1 - envE.tail) + binE0) / (2 * uLo) =
        (bLoUb * excCellsOrig + excRest) / (1 - envE.tail) / (2 * uLo) + binE0 / (2 * uLo) := by ring
    rw [hsplit]; unfold excRatLinUp
    have hsum : ∀ (a1 a2 a3 : ℕ), ((a1 + a2 + a3 : ℕ) : ℚ) / (S64 : ℚ) = (a1 : ℚ) / (S64 : ℚ) + (a2 : ℚ) / (S64 : ℚ) + (a3 : ℚ) / (S64 : ℚ) := by
      intro a1 a2 a3; push_cast; ring
    rw [hsum]; linarith only [hdivE, hbinE_div, hen6]
  set meanPMulUp := divUp64 (rUp64 envE.meanPTot) (rLo64 (1 - envE.tail)) + SbinEUp
  have hmeanPUp : envE.meanPTot / (1 - envE.tail) + S * binE0 ≤ (meanPMulUp : ℚ) / (S64 : ℚ) := by
    have h1 : envE.meanPTot / (1 - envE.tail) ≤ (divUp64 (rUp64 envE.meanPTot) (rLo64 (1 - envE.tail)) : ℚ) / (S64 : ℚ) :=
      le_trans (div_le_div_of_nonneg_right (rUp64_ge hmeanPNN) (le_of_lt htailE))
        (le_trans (div_le_div_of_nonneg_left (div_nonneg (Nat.cast_nonneg _) (le_of_lt hS64)) h1tEPosQ h1tELe) (divUp64_ge (rUp64 envE.meanPTot) h1tEPos))
    unfold meanPMulUp; conv_rhs => rw [Nat.cast_add, add_div]
    linarith only [h1, hSbinE]
  set lwHi_S64 := ((2 * Mscan - 1) * 2 ^ D * S64 + Mscan * denHiN - 1) / (Mscan * denHiN)
  have hlwHiUp : lwHi * S ≤ (lwHi_S64 : ℚ) / (S64 : ℚ) := by
    have hcd := div_le_div_of_nonneg_right (div_le_cdiv_nat ((2 * Mscan - 1) * 2 ^ D * S64) (Mscan * denHiN) hrTiltDenPos) (le_of_lt hS64)
    have heq : (((2 * Mscan - 1) * 2 ^ D * S64 : ℕ) : ℚ) / ((Mscan * denHiN : ℕ) : ℚ) / (S64 : ℚ) = lwHi * S := by
      unfold lwHi; rw [← hdenHiEq]; unfold S; push_cast; rw [Nat.cast_sub (by omega : 1 ≤ 2 * Mscan)]; push_cast; field_simp
    rw [heq] at hcd; exact hcd
  set bHiUp := (iv.bHi.num.toNat * S64 + iv.bHi.den - 1) / iv.bHi.den
  set bHiLo := (iv.bHi.num.toNat * S64) / iv.bHi.den
  have hbHiUp : iv.bHi ≤ (bHiUp : ℚ) / (S64 : ℚ) := qToN64Up_ge_self hbHiNN
  have hbHiLo : (bHiLo : ℚ) / (S64 : ℚ) ≤ iv.bHi := qToN64Lo_le_self hbHiNN
  set gFacUp := if iv.useBellman then S64 + ((k + 1) * bHiUp + 1560) / 1561 else S64
  have hgFacUp : (1 + if iv.useBellman = true then ((k + 1 : ℕ) : ℚ) * (iv.bHi / 1561) else 0) ≤ (gFacUp : ℚ) / (S64 : ℚ) := by
    unfold gFacUp; cases iv.useBellman with
    | false => simp [div_self (ne_of_gt hS64)]
    | true =>
        simp only [↓reduceIte]
        have h1 : ((k + 1 : ℕ) : ℚ) * (iv.bHi / 1561) ≤ (((k + 1) * bHiUp + 1560) / 1561 : ℕ) / (S64 : ℚ) := by
          have ha : ((k + 1 : ℕ) : ℚ) * (iv.bHi / 1561) ≤ ((k + 1 : ℕ) : ℚ) * (((bHiUp : ℚ) / (S64 : ℚ)) / 1561) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hbHiUp (by norm_num)) (by positivity)
          have hb := div_le_div_of_nonneg_right (div_le_cdiv_nat ((k + 1) * bHiUp) 1561 (by omega)) (le_of_lt hS64)
          have h1560 : (k + 1) * bHiUp + 1561 - 1 = (k + 1) * bHiUp + 1560 := by omega
          rw [h1560] at hb
          have heq : ((k + 1 : ℕ) : ℚ) * (((bHiUp : ℚ) / (S64 : ℚ)) / 1561) = (((k + 1) * bHiUp : ℕ) : ℚ) / ((1561 : ℕ) : ℚ) / (S64 : ℚ) := by
            push_cast; ring
          rw [heq] at ha; exact le_trans ha hb
        conv_rhs => rw [Nat.cast_add, add_div, div_self (ne_of_gt hS64)]
        linarith only [h1]
  set gNewUp := (lwHi_S64 * meanPMulUp * gFacUp + 2 * 2 ^ D * S128 - 1) / (2 * 2 ^ D * S128)
  have hgNewUp : (lwHi / 2) * ((envE.meanPTot / (1 - envE.tail) + S * binE0) *
      (1 + if iv.useBellman = true then ((k + 1 : ℕ) : ℚ) * (iv.bHi / 1561) else 0)) ≤ (gNewUp : ℚ) / (S64 : ℚ) := by
    have hmeanNN : 0 ≤ envE.meanPTot / (1 - envE.tail) + S * binE0 :=
      add_nonneg (div_nonneg hmeanPNN (le_of_lt htailE)) (mul_nonneg (le_of_lt hSpos) hbinE0NN)
    have hfacNN : 0 ≤ 1 + if iv.useBellman = true then ((k + 1 : ℕ) : ℚ) * (iv.bHi / 1561) else 0 := by
      split_ifs
      · exact add_nonneg (by norm_num) (mul_nonneg (by positivity) (div_nonneg hbHiNN (by norm_num)))
      · norm_num
    have hprod : (lwHi * S) * ((envE.meanPTot / (1 - envE.tail) + S * binE0) *
        (1 + if iv.useBellman = true then ((k + 1 : ℕ) : ℚ) * (iv.bHi / 1561) else 0)) ≤
        ((lwHi_S64 : ℚ) / (S64 : ℚ)) * (((meanPMulUp : ℚ) / (S64 : ℚ)) * ((gFacUp : ℚ) / (S64 : ℚ))) :=
      mul_le_mul hlwHiUp
        (mul_le_mul hmeanPUp hgFacUp hfacNN (div_nonneg (Nat.cast_nonneg _) (le_of_lt hS64)))
        (mul_nonneg hmeanNN hfacNN) (div_nonneg (Nat.cast_nonneg _) (le_of_lt hS64))
    have hdiv := div_le_div_of_nonneg_right hprod (by linarith only [hSpos] : (0 : ℚ) ≤ 2 * S)
    have hS128pos : 0 < S128 := by rw [S128_eq]; positivity
    have hcd := div_le_div_of_nonneg_right (div_le_cdiv_nat (lwHi_S64 * meanPMulUp * gFacUp) (2 * 2 ^ D * S128) (Nat.mul_pos (Nat.mul_pos (by omega) hSDnat) hS128pos)) (le_of_lt hS64)
    have halg1 : ∀ (a b c : ℚ), c ≠ 0 → (a * c) * b / (2 * c) = (a / 2) * b := fun _ _ _ hc => by field_simp
    have halg2 : ∀ (a b c d : ℚ), (a / (S64 : ℚ)) * ((b / (S64 : ℚ)) * (c / (S64 : ℚ))) / (2 * d) =
        (a * b * c) / (2 * d * ((S64 : ℚ) * (S64 : ℚ))) / (S64 : ℚ) := fun _ _ _ _ => by ring
    have heq1 := halg1 lwHi ((envE.meanPTot / (1 - envE.tail) + S * binE0) *
        (1 + if iv.useBellman = true then ((k + 1 : ℕ) : ℚ) * (iv.bHi / 1561) else 0)) S (ne_of_gt hSpos)
    have heq2 : ((lwHi_S64 : ℚ) / (S64 : ℚ)) * (((meanPMulUp : ℚ) / (S64 : ℚ)) * ((gFacUp : ℚ) / (S64 : ℚ))) / (2 * S) =
        ((lwHi_S64 * meanPMulUp * gFacUp : ℕ) : ℚ) / ((2 * 2 ^ D * S128 : ℕ) : ℚ) / (S64 : ℚ) := by
      rw [halg2, ← hS128Eq]; unfold S; push_cast; ring
    rw [heq1, heq2] at hdiv; unfold gNewUp; exact le_trans hdiv hcd
  set price2Up := (iv.xHi * lwHi_S64 * meanPMulUp + 2 * 2 ^ D * 2 ^ D * S64 - 1) / (2 * 2 ^ D * 2 ^ D * S64)
  have hprice2Up : (uHi * lwHi / 2) * (envE.meanPTot / (1 - envE.tail) + S * binE0) ≤ (price2Up : ℚ) / (S64 : ℚ) := by
    have hmeanNN : 0 ≤ envE.meanPTot / (1 - envE.tail) + S * binE0 :=
      add_nonneg (div_nonneg hmeanPNN (le_of_lt htailE)) (mul_nonneg (le_of_lt hSpos) hbinE0NN)
    have hprod : (lwHi * S) * (envE.meanPTot / (1 - envE.tail) + S * binE0) ≤
        ((lwHi_S64 : ℚ) / (S64 : ℚ)) * ((meanPMulUp : ℚ) / (S64 : ℚ)) :=
      mul_le_mul hlwHiUp hmeanPUp hmeanNN (div_nonneg (Nat.cast_nonneg _) (le_of_lt hS64))
    have hmul := mul_le_mul_of_nonneg_left hprod (div_nonneg (Nat.cast_nonneg _) (mul_nonneg (by linarith only [hSpos]) (le_of_lt hSpos)) : 0 ≤ (iv.xHi : ℚ) / (2 * S * S))
    have hcd := div_le_div_of_nonneg_right (div_le_cdiv_nat (iv.xHi * lwHi_S64 * meanPMulUp) (2 * 2 ^ D * 2 ^ D * S64) (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hSDnat) hSDnat) hS64pos)) (le_of_lt hS64)
    have halg1 : ∀ (x y z c : ℚ), c ≠ 0 → x / (2 * c * c) * ((y * c) * z) = (x / c * y / 2) * z := fun _ _ _ _ hc => by field_simp
    have halg2 : ∀ (x a b c : ℚ), x / (2 * c * c) * ((a / (S64 : ℚ)) * (b / (S64 : ℚ))) =
        (x * a * b) / (2 * c * c * (S64 : ℚ)) / (S64 : ℚ) := fun _ _ _ _ => by ring
    have heq1 : (iv.xHi : ℚ) / (2 * S * S) * ((lwHi * S) * (envE.meanPTot / (1 - envE.tail) + S * binE0)) =
        (uHi * lwHi / 2) * (envE.meanPTot / (1 - envE.tail) + S * binE0) := halg1 _ _ _ S (ne_of_gt hSpos)
    have heq2 : (iv.xHi : ℚ) / (2 * S * S) * (((lwHi_S64 : ℚ) / (S64 : ℚ)) * ((meanPMulUp : ℚ) / (S64 : ℚ))) =
        ((iv.xHi * lwHi_S64 * meanPMulUp : ℕ) : ℚ) / ((2 * 2 ^ D * 2 ^ D * S64 : ℕ) : ℚ) / (S64 : ℚ) := by
      rw [halg2]; unfold S; push_cast; ring
    rw [heq1, heq2] at hmul; unfold price2Up; exact le_trans hmul hcd
  set targetLo := (1099511627775 * (iv.xHi + 1) * S64) / (1099511627776 * iv.xHi)
  have htargetLo : (targetLo : ℚ) / (S64 : ℚ) ≤ (1 - 1 / (2 : ℚ) ^ 40) * (1 + 1 / (iv.xHi : ℚ)) := by
    have h1 := div_le_div_of_nonneg_right (nat_div_le_div (1099511627775 * (iv.xHi + 1) * S64) (1099511627776 * iv.xHi) (Nat.mul_pos (by omega) hxHiPos)) (le_of_lt hS64)
    have h40 : (1099511627776 : ℚ) = (2 : ℚ) ^ 40 := by norm_num
    have h40' : (1099511627775 : ℚ) = (2 : ℚ) ^ 40 - 1 := by norm_num
    have heq : ((1099511627775 * (iv.xHi + 1) * S64 : ℕ) : ℚ) / ((1099511627776 * iv.xHi : ℕ) : ℚ) / (S64 : ℚ) =
        (1 - 1 / (2 : ℚ) ^ 40) * (1 + 1 / (iv.xHi : ℚ)) := by
      have hxQ : (0 : ℚ) < (iv.xHi : ℚ) := by exact_mod_cast hxHiPos
      push_cast; rw [h40, h40']; field_simp
    rw [heq] at h1; exact h1
  exact checkIvFast3StepTail_sound hH hk4 hrSorted hpDnn hcovNN htailE htailD h1tEPos h1tDPos
    hrestProbNN hrestPNN hmeanPNN htailDNN hnearNN hp1NN hn6nn hnR30 hdcN hsumCov hcovTrEq
    hcellPE64 hcellPD64 hrGridEq hdcLen hcellPE hcellPnn hcellPD hexcZip hnearZip hp1Zip
    hcovInfo hwf hdcZip hxLo1 hxLoHi h2xHi hexcIdx hbStarNN hbStarLt hallLt hokN6 h2xHi16 hthrEq
    hexcZipEq hecOrigNN hbinE0NN hbinD0NN hbinE_div hSbinE hbinEUp hbinDUp hbLoUbNN hbLoUbUp
    hlossUp hexcRestUp hexcRatLinUp hmeanPUp hbHiUp hbHiLo hgNewUp hprice2Up htargetLo hOkCommonOrig hca1 hok

private theorem checkIvFast3Step_sound {D v H b k a N : ℕ}
    {envE envD : PoisEnvCert} {exactN6 : Option ExactN6Cert}
    {excTabs nearTabs p1Tabs : List HingeTableCert}
    {deltaCands : List DeltaCandCert} {aux : UnifiedFastAux} {pre : IvPrecomp}
    {iv : IntervalCert} {ca ca' : IvCache3}
    (hH : D - H ≤ a * k) (hk4 : 4 ≤ k)
    (haux : checkFastAux D H b k a envE envD excTabs nearTabs p1Tabs deltaCands aux = true)
    (hpre : checkIvPrecomp envE envD exactN6 aux pre = true)
    (hca : IvCache3Valid D H k a envE envD exactN6 aux pre ca)
    (hok : checkIvFast3Step D v H b k N (mkPrecomp0 D H k a) envE envD exactN6 aux pre
      ((2 ^ D : ℕ) : ℚ) (2 ^ D) (scanMb H b) aux.rGrid.length
      (((2 * 2 ^ (H - b) - 1) * S64 + 2 ^ (H - b) - 1) / 2 ^ (H - b))
      (rLo64 (1 - envE.tail)) (rLo64 (1 - envD.tail)) (rUp64 (1 - envD.tail)) (rUp64 envD.tail)
      envE.restProb.num.toNat envE.restProb.den envE.restP.num.toNat envE.restP.den (rUp64 envE.meanPTot) iv ca = some ca') :
    checkInterval D v H b k a N envE envD exactN6 excTabs nearTabs p1Tabs deltaCands iv = true ∧
    IvCache3Valid D H k a envE envD exactN6 aux pre ca' := by
  have hS64 : (0 : ℚ) < (S64 : ℚ) := by rw [S64_cast]; positivity
  have hSeq : ((2 ^ D : ℕ) : ℚ) = (2 : ℚ) ^ D := by push_cast; rfl
  -- Unpack `haux`
  have haux' := haux; unfold checkFastAux at haux'
  have ha12 := Bool.and_eq_true _ _ |>.mp haux'
  have ha11 := Bool.and_eq_true _ _ |>.mp ha12.1
  have ha10 := Bool.and_eq_true _ _ |>.mp ha11.1
  have ha9 := Bool.and_eq_true _ _ |>.mp ha10.1
  have ha8 := Bool.and_eq_true _ _ |>.mp ha9.1
  have ha7 := Bool.and_eq_true _ _ |>.mp ha8.1
  have ha6 := Bool.and_eq_true _ _ |>.mp ha7.1
  have ha5 := Bool.and_eq_true _ _ |>.mp ha6.1
  have ha4 := Bool.and_eq_true _ _ |>.mp ha5.1
  have ha3 := Bool.and_eq_true _ _ |>.mp ha4.1
  have ha2 := Bool.and_eq_true _ _ |>.mp ha3.1
  have hdcLen : aux.dcLen = deltaCands.length := decide_eq_true_eq.mp ha2.2
  have hcellPE : envE.cellP.length = envE.cells.length := decide_eq_true_eq.mp ha3.2
  have hcellPnn : envE.cellP.all (fun p => decide (0 ≤ p)) = true := ha4.2
  have hcellPD : envD.cellPLo.length = envD.cells.length := decide_eq_true_eq.mp ha6.2
  have hexcZip := ha7.2
  have hnearZip := ha8.2
  have hp1Zip := ha9.2
  have hcovInfo := ha10.2
  have hwfRaw := ha11.2
  have hdcZip := ha12.2
  have hwf : aux.dcTree.checkWf = some deltaCands.length := by
    cases h : aux.dcTree.checkWf with
    | none => simp [h] at hwfRaw
    | some len => simp [h] at hwfRaw; rw [hwfRaw]
  -- Unpack `hpre`
  unfold checkIvPrecomp at hpre
  simp only [Bool.and_eq_true] at hpre
  rcases hpre with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrSorted, hpDnn⟩, hcovNN⟩, htailE⟩, htailD⟩, h1tEPos⟩, h1tDPos⟩, hrestProbNN⟩, hrestPNN⟩, hmeanPNN⟩, htailDNN⟩, hnearNN⟩, hp1NN⟩, hn6Raw⟩, hnR30⟩, hdcN⟩, hsumCov⟩, hcovTrEq⟩, hcellPE64⟩, hcellPD64⟩, hrGridEq⟩
  rw [decide_eq_true_eq] at htailE htailD h1tEPos h1tDPos hrestProbNN hrestPNN hmeanPNN htailDNN hnR30 hsumCov hcovTrEq hcellPE64 hcellPD64 hrGridEq
  have hn6nn : ExactN6NN2 exactN6 := by
    cases exactN6 with
    | none => trivial
    | some n6 =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hn6Raw
        exact ⟨hn6Raw.1.1.1.1, hn6Raw.1.1.1.2, hn6Raw.1.1.2, hn6Raw.1.2, hn6Raw.2⟩
  -- Unpack `checkIvFast3Step`
  rw [hSeq] at hok
  unfold checkIvFast3Step at hok; dsimp only at hok
  have ⟨hHdr1, hok⟩ := ite_not_none_eq_some hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hHdr1
  rcases hHdr1 with ⟨⟨⟨⟨hxLo1, hxLoHi⟩, h2xHi⟩, hdenBound⟩, hexcIdx⟩
  have ⟨hTiltOk, hok⟩ := ite_not_none_eq_some hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hTiltOk
  rcases hTiltOk with ⟨hMscanPos, hTiltLtN⟩
  set S : ℚ := (2 : ℚ) ^ D
  set uLo : ℚ := (iv.xLo : ℚ) / S
  set Mscan := scanMb H b
  set lmaxHi := lmaxB H b iv.xHi
  set denHiN := 2 ^ D - (iv.xHi + 2 ^ 32 + (Mscan - 1) * lmaxHi)
  set denHi : ℚ := S - ((iv.xHi + 2 ^ 32 + (Mscan - 1) * lmaxHi : ℕ) : ℚ)
  set lwHi : ℚ := (2 * (Mscan : ℚ) - 1) / ((Mscan : ℚ) * denHi)
  set xlw := (iv.xHi : ℚ) * lwHi
  set rTilt : ℕ := binTilt D iv.xHi
  have hSpos : (0 : ℚ) < S := by positivity
  have hxLoPos : 0 < iv.xLo := by omega
  have huLoPos : 0 < uLo := div_pos (by exact_mod_cast hxLoPos) hSpos
  have hdenHiPos : 0 < denHiN := by omega
  have hdenHiEq : (denHiN : ℚ) = denHi := by
    unfold denHiN denHi S; rw [Nat.cast_sub (by omega)]; push_cast; rfl
  have hrTiltDenPos : 0 < Mscan * denHiN := Nat.mul_pos hMscanPos hdenHiPos
  have hTiltArgEq : ((rTilt - 1 : ℕ) : ℚ) * xlw =
      (((rTilt - 1) * iv.xHi * (2 * Mscan - 1) : ℕ) : ℚ) / ((Mscan * denHiN : ℕ) : ℚ) := by
    unfold xlw lwHi; rw [← hdenHiEq]; push_cast; rw [Nat.cast_sub (by omega : 1 ≤ 2 * Mscan)]; push_cast; ring
  have hTiltLt : ((rTilt - 1 : ℕ) : ℚ) * xlw < 4096 := by
    rw [hTiltArgEq, div_lt_iff₀ (by exact_mod_cast hrTiltDenPos)]; exact_mod_cast hTiltLtN
  set expTiltN := expUpN12 ((rTilt - 1) * iv.xHi * (2 * Mscan - 1)) (Mscan * denHiN)
  have hExpTiltLe : expUp (((rTilt - 1 : ℕ) : ℚ) * xlw) 12 64 ≤ (expTiltN : ℚ) / (S64 : ℚ) := by
    have h := expUp_le_expUpN 64 hrTiltDenPos (le_of_eq hTiltArgEq) (by omega : (rTilt - 1) * iv.xHi * (2 * Mscan - 1) < Mscan * denHiN * 2 ^ 12)
    rwa [← S64m1_eq, ← S64_eq, ← S64_cast, ← expUpN12_eq] at h
  set binE0 := expUp (((rTilt - 1 : ℕ) : ℚ) * xlw) 12 64 / (rTilt : ℚ) ^ (envE.kMax + 1)
  set binD0 := expUp (((rTilt - 1 : ℕ) : ℚ) * xlw) 12 64 / (rTilt : ℚ) ^ (envD.kMax + 1)
  have hrTiltPos : 0 < rTilt := by
    unfold rTilt binTilt; split_ifs <;> positivity
  have hrPowEPos : 0 < rTilt ^ (envE.kMax + 1) := by positivity
  have hrPowDPos : 0 < rTilt ^ (envD.kMax + 1) := by positivity
  have hExpGe1 : (1 : ℚ) ≤ expUp (((rTilt - 1 : ℕ) : ℚ) * xlw) 12 64 :=
    expUp_ge_one _ 12 64 (by rw [hTiltArgEq]; positivity) hTiltLt
  have hbinE0NN : 0 ≤ binE0 := div_nonneg (by linarith only [hExpGe1]) (by positivity)
  have hbinD0NN : 0 ≤ binD0 := div_nonneg (by linarith only [hExpGe1]) (by positivity)
  set binE_div2uLo := (expTiltN * 2 ^ D + rTilt ^ (envE.kMax + 1) * 2 * iv.xLo - 1) / (rTilt ^ (envE.kMax + 1) * 2 * iv.xLo)
  set SbinEUp := (expTiltN * 2 ^ D + rTilt ^ (envE.kMax + 1) - 1) / rTilt ^ (envE.kMax + 1)
  set binEUp := (expTiltN + rTilt ^ (envE.kMax + 1) - 1) / rTilt ^ (envE.kMax + 1)
  set binDUp := (expTiltN + rTilt ^ (envD.kMax + 1) - 1) / rTilt ^ (envD.kMax + 1)
  have hbinE_div : binE0 / (2 * uLo) ≤ (binE_div2uLo : ℚ) / (S64 : ℚ) := by
    have h1 := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hExpTiltLe (by positivity : 0 ≤ (rTilt : ℚ) ^ (envE.kMax + 1))) (by linarith only [huLoPos] : (0 : ℚ) ≤ 2 * uLo)
    have hcd := div_le_div_of_nonneg_right (div_le_cdiv_nat (expTiltN * 2 ^ D) (rTilt ^ (envE.kMax + 1) * 2 * iv.xLo) (by positivity)) (le_of_lt hS64)
    have heq : (expTiltN : ℚ) / (S64 : ℚ) / (rTilt : ℚ) ^ (envE.kMax + 1) / (2 * uLo) =
        ((expTiltN * 2 ^ D : ℕ) : ℚ) / ((rTilt ^ (envE.kMax + 1) * 2 * iv.xLo : ℕ) : ℚ) / (S64 : ℚ) := by
      unfold uLo S; push_cast; field_simp
    unfold binE0 binE_div2uLo; rw [heq] at h1; exact le_trans h1 hcd
  have hSbinE : S * binE0 ≤ (SbinEUp : ℚ) / (S64 : ℚ) := by
    have h1 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hExpTiltLe (by positivity : 0 ≤ (rTilt : ℚ) ^ (envE.kMax + 1))) (le_of_lt hSpos)
    have hcd := div_le_div_of_nonneg_right (div_le_cdiv_nat (expTiltN * 2 ^ D) (rTilt ^ (envE.kMax + 1)) hrPowEPos) (le_of_lt hS64)
    have heq : S * ((expTiltN : ℚ) / (S64 : ℚ) / (rTilt : ℚ) ^ (envE.kMax + 1)) =
        ((expTiltN * 2 ^ D : ℕ) : ℚ) / ((rTilt ^ (envE.kMax + 1) : ℕ) : ℚ) / (S64 : ℚ) := by
      unfold S; push_cast; ring
    unfold binE0 SbinEUp; rw [heq] at h1; exact le_trans h1 hcd
  have hbinEUp : binE0 ≤ (binEUp : ℚ) / (S64 : ℚ) := by
    have h1 := div_le_div_of_nonneg_right hExpTiltLe (by positivity : 0 ≤ (rTilt : ℚ) ^ (envE.kMax + 1))
    have hcd := div_le_div_of_nonneg_right (div_le_cdiv_nat expTiltN (rTilt ^ (envE.kMax + 1)) hrPowEPos) (le_of_lt hS64)
    have heq : (expTiltN : ℚ) / (S64 : ℚ) / (rTilt : ℚ) ^ (envE.kMax + 1) =
        (expTiltN : ℚ) / ((rTilt ^ (envE.kMax + 1) : ℕ) : ℚ) / (S64 : ℚ) := by push_cast; ring
    unfold binE0 binEUp; rw [heq] at h1; exact le_trans h1 hcd
  have hbinDUp : binD0 ≤ (binDUp : ℚ) / (S64 : ℚ) := by
    have h1 := div_le_div_of_nonneg_right hExpTiltLe (by positivity : 0 ≤ (rTilt : ℚ) ^ (envD.kMax + 1))
    have hcd := div_le_div_of_nonneg_right (div_le_cdiv_nat expTiltN (rTilt ^ (envD.kMax + 1)) hrPowDPos) (le_of_lt hS64)
    have heq : (expTiltN : ℚ) / (S64 : ℚ) / (rTilt : ℚ) ^ (envD.kMax + 1) =
        (expTiltN : ℚ) / ((rTilt ^ (envD.kMax + 1) : ℕ) : ℚ) / (S64 : ℚ) := by push_cast; ring
    unfold binD0 binDUp; rw [heq] at h1; exact le_trans h1 hcd
  -- Fetch `excCache3` and delegate to `checkIvFast3StepAfterExc_sound`
  have ⟨he1, he2, he3, he4, he5, he6, he7, he8, he9, he10, hca1⟩ :=
    fetchExcCache3_spec (excIdx := iv.excIdx) hca
  rw [he1, he2, he3, he4, he5, he6, he7, he8, he9, he10] at hok
  exact checkIvFast3StepAfterExc_sound hH hk4 hrSorted hpDnn hcovNN htailE htailD h1tEPos h1tDPos
    hrestProbNN hrestPNN hmeanPNN htailDNN hnearNN hp1NN hn6nn hnR30 hdcN hsumCov hcovTrEq
    hcellPE64 hcellPD64 hrGridEq hdcLen hcellPE hcellPnn hcellPD hexcZip hnearZip hp1Zip
    hcovInfo hwf hdcZip hxLo1 hxLoHi h2xHi hdenBound hexcIdx hMscanPos hTiltLtN
    hbinE0NN hbinD0NN hbinE_div hSbinE hbinEUp hbinDUp hca1 hok

private theorem checkIntervalsFast3Go_sound {D v H b k a N : ℕ}
    {envE envD : PoisEnvCert} {exactN6 : Option ExactN6Cert}
    {excTabs nearTabs p1Tabs : List HingeTableCert}
    {deltaCands : List DeltaCandCert} {aux : UnifiedFastAux} {pre : IvPrecomp}
    (hH : D - H ≤ a * k) (hk4 : 4 ≤ k)
    (haux : checkFastAux D H b k a envE envD excTabs nearTabs p1Tabs deltaCands aux = true)
    (hpre : checkIvPrecomp envE envD exactN6 aux pre = true) :
    ∀ (ivs : List IntervalCert) (ca : IvCache3),
      IvCache3Valid D H k a envE envD exactN6 aux pre ca →
      checkIntervalsFast3Go D v H b k N (mkPrecomp0 D H k a) envE envD exactN6 aux pre
        ((2 ^ D : ℕ) : ℚ) (2 ^ D) (scanMb H b) aux.rGrid.length
        (((2 * 2 ^ (H - b) - 1) * S64 + 2 ^ (H - b) - 1) / 2 ^ (H - b))
        (rLo64 (1 - envE.tail)) (rLo64 (1 - envD.tail)) (rUp64 (1 - envD.tail)) (rUp64 envD.tail)
        envE.restProb.num.toNat envE.restProb.den envE.restP.num.toNat envE.restP.den (rUp64 envE.meanPTot) ivs ca = true →
      ivs.all (checkInterval D v H b k a N envE envD exactN6 excTabs nearTabs p1Tabs deltaCands) = true
  | [], _, _, _ => rfl
  | iv :: rest, ca, hca, hok => by
      unfold checkIntervalsFast3Go at hok
      cases hs : checkIvFast3Step D v H b k N (mkPrecomp0 D H k a) envE envD exactN6 aux pre
          ((2 ^ D : ℕ) : ℚ) (2 ^ D) (scanMb H b) aux.rGrid.length
          (((2 * 2 ^ (H - b) - 1) * S64 + 2 ^ (H - b) - 1) / 2 ^ (H - b))
          (rLo64 (1 - envE.tail)) (rLo64 (1 - envD.tail)) (rUp64 (1 - envD.tail)) (rUp64 envD.tail)
          envE.restProb.num.toNat envE.restProb.den envE.restP.num.toNat envE.restP.den (rUp64 envE.meanPTot) iv ca with
      | none => rw [hs] at hok; simp at hok
      | some ca' =>
          simp only [hs] at hok
          have ⟨hiv, hca'⟩ := checkIvFast3Step_sound hH hk4 haux hpre hca hs
          have hrest := checkIntervalsFast3Go_sound hH hk4 haux hpre rest ca' hca' hok
          simp only [List.all_cons, Bool.and_eq_true]
          exact ⟨hiv, hrest⟩

theorem intervals_of_fast3 {D v H b k a N : ℕ} {p0 : Precomp0}
    {envE envD : PoisEnvCert} {exactN6 : Option ExactN6Cert}
    {excTabs nearTabs p1Tabs : List HingeTableCert}
    {deltaCands : List DeltaCandCert} {aux : UnifiedFastAux} {pre : IvPrecomp}
    {ivs : List IntervalCert}
    (hH : D - H ≤ a * k) (hk4 : 4 ≤ k) (hp0 : p0 = mkPrecomp0 D H k a)
    (haux : checkFastAux D H b k a envE envD excTabs nearTabs p1Tabs deltaCands aux = true)
    (hpre : checkIvPrecomp envE envD exactN6 aux pre = true)
    (hok : checkIntervalsFast3 D v H b k N p0 envE envD exactN6 aux pre ivs = true) :
    ivs.all (checkInterval D v H b k a N envE envD exactN6 excTabs nearTabs p1Tabs deltaCands) = true := by
  subst hp0
  have hca0 : IvCache3Valid D H k a envE envD exactN6 aux pre
      ⟨false, [], 0, zW30, false, 0, 0, 0, 1, 0, 1, [], false, 0, 0, 0⟩ :=
    ⟨fun h => by simp at h, fun h => by simp at h⟩
  exact checkIntervalsFast3Go_sound hH hk4 haux hpre ivs _ hca0 hok

end leanSphincs.Security.Unified
