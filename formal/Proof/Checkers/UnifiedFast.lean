module

public import Proof.Checkers.Unified

@[expose] public section

/-! Fast kernel-verified checkers for `Proof/Certificates/` (`UExc`, `UNear`, `UP1`, `UCands`, `UIvs`).
Every fast checker has a proven implication lemma lifting it directly to the original checker in
`Proof/Checkers/Unified.lean`, so `Proof/Unified/ThinningCert.lean` and all data files remain untouched. -/

set_option exponentiation.threshold 512

namespace leanSphincs.Security.Unified

open leanSphincs.Base.H0 leanSphincs.Security.H0

/-! ### Section 1: Pure `ℕ` fixed-point primitives and soundness -/

def S64 : ℕ := 18446744073709551616
def S64m1 : ℕ := 18446744073709551615
def S96 : ℕ := 79228162514264337593543950336
def S96m1 : ℕ := 79228162514264337593543950335
def S128 : ℕ := 340282366920938463463374607431768211456
def S128m1 : ℕ := 340282366920938463463374607431768211455

theorem S64_eq : S64 = 2 ^ 64 := rfl
theorem S64m1_eq : S64m1 = 2 ^ 64 - 1 := rfl
theorem S96_eq : S96 = 2 ^ 96 := rfl
theorem S96m1_eq : S96m1 = 2 ^ 96 - 1 := rfl
theorem S128_eq : S128 = 2 ^ 128 := rfl
theorem S128m1_eq : S128m1 = 2 ^ 128 - 1 := rfl

theorem S64_cast : (S64 : ℚ) = (2 : ℚ) ^ 64 := by norm_num [S64]
theorem S96_cast : (S96 : ℚ) = (2 : ℚ) ^ 96 := by norm_num [S96]
theorem S128_cast : (S128 : ℚ) = (2 : ℚ) ^ 128 := by norm_num [S128]

def sqUpN (scale scale1 : ℕ) : ℕ → ℕ → ℕ
  | 0, m => m
  | s + 1, m => sqUpN scale scale1 s ((m * m + scale1) / scale)

def sqUpN4 (scale scale1 : ℕ) : ℕ → ℕ → ℕ
  | 0, m => m
  | 1, m => (m * m + scale1) / scale
  | 2, m =>
      let m1 := (m * m + scale1) / scale
      (m1 * m1 + scale1) / scale
  | 3, m =>
      let m1 := (m * m + scale1) / scale
      let m2 := (m1 * m1 + scale1) / scale
      (m2 * m2 + scale1) / scale
  | s + 4, m =>
      let m1 := (m * m + scale1) / scale
      let m2 := (m1 * m1 + scale1) / scale
      let m3 := (m2 * m2 + scale1) / scale
      let m4 := (m3 * m3 + scale1) / scale
      sqUpN4 scale scale1 s m4

def expUpN (scale scale1 : ℕ) (p q s : ℕ) : ℕ :=
  let sh := 2 ^ s
  let den := q * sh - p
  let m0 := (q * sh * scale + den - 1) / den
  sqUpN4 scale scale1 s m0

def expLowGoN (p q : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, t, acc => acc + t
  | r + 1, j, t, acc => expLowGoN p q r (j + 1) ((t * p) / (q * (j + 1))) (acc + t)

def expLowGoN4 (p q : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, t, acc => acc + t
  | 1, j, t, acc =>
      if t == 0 then acc else acc + t + (t * p) / (q * (j + 1))
  | 2, j, t, acc =>
      if t == 0 then acc
      else
        let t1 := (t * p) / (q * (j + 1))
        let t2 := (t1 * p) / (q * (j + 2))
        acc + t + t1 + t2
  | 3, j, t, acc =>
      if t == 0 then acc
      else
        let t1 := (t * p) / (q * (j + 1))
        let t2 := (t1 * p) / (q * (j + 2))
        let t3 := (t2 * p) / (q * (j + 3))
        acc + t + t1 + t2 + t3
  | r + 4, j, t, acc =>
      if t == 0 then acc
      else
        let t1 := (t * p) / (q * (j + 1))
        let t2 := (t1 * p) / (q * (j + 2))
        let t3 := (t2 * p) / (q * (j + 3))
        let t4 := (t3 * p) / (q * (j + 4))
        expLowGoN4 p q r (j + 4) t4 (acc + t + t1 + t2 + t3)

def expLowNat (scale : ℕ) (p q J : ℕ) : ℕ :=
  expLowGoN4 p q J 0 scale 0

def powUpGoN (scale scale1 : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => scale
  | _ + 1, _, 0 => scale
  | bits + 1, m, e =>
      let h := powUpGoN scale scale1 bits ((m * m + scale1) / scale) (e / 2)
      if e % 2 == 0 then h else (m * h + scale1) / scale

def powUpN64 (m e : ℕ) : ℕ := powUpGoN S64 S64m1 32 m e

def qToN64Up (q : ℚ) : ℕ := (q.num.toNat * S64 + q.den - 1) / q.den
def qToN64Lo (q : ℚ) : ℕ := (q.num.toNat * S64) / q.den
def rToN96Hi (q : ℚ) : ℕ := (q.num.toNat * S96 + q.den - 1) / q.den
def rToN96Lo (q : ℚ) : ℕ := (q.num.toNat * S96) / q.den

def sq64 (x : ℕ) : ℕ := (x * x + S64m1) / S64
def mul64 (x h : ℕ) : ℕ := (x * h + S64m1) / S64

/-- 7-bit split of `powUpGoN S64 S64m1 32 m e` for fast cached evaluation on `e = 2^b - s` (`1 ≤ s ≤ 128`). -/
structure PowSplit7 where
  m0 : ℕ
  m1 : ℕ
  m2 : ℕ
  m3 : ℕ
  m4 : ℕ
  m5 : ℕ
  m6 : ℕ
  topQ : ℕ
  topVal : ℕ

def mkPowSplit7 (m topQ : ℕ) : PowSplit7 :=
  let m1 := sq64 m
  let m2 := sq64 m1
  let m3 := sq64 m2
  let m4 := sq64 m3
  let m5 := sq64 m4
  let m6 := sq64 m5
  let m7 := sq64 m6
  ⟨m, m1, m2, m3, m4, m5, m6, topQ, powUpGoN S64 S64m1 25 m7 topQ⟩

def evalPowSplit7 (ps : PowSplit7) (e : ℕ) : ℕ :=
  if e / 128 == ps.topQ then
    let h6 := if (e / 64) % 2 == 0 then ps.topVal else mul64 ps.m6 ps.topVal
    let h5 := if (e / 32) % 2 == 0 then h6 else mul64 ps.m5 h6
    let h4 := if (e / 16) % 2 == 0 then h5 else mul64 ps.m4 h5
    let h3 := if (e / 8) % 2 == 0 then h4 else mul64 ps.m3 h4
    let h2 := if (e / 4) % 2 == 0 then h3 else mul64 ps.m2 h3
    let h1 := if (e / 2) % 2 == 0 then h2 else mul64 ps.m1 h2
    if e % 2 == 0 then h1 else mul64 ps.m0 h1
  else
    powUpN64 ps.m0 e

private theorem cdiv_nat_eq_neg_ediv (a b : ℕ) (hb : 0 < b) :
    (((a + (b - 1)) / b : ℕ) : ℤ) = -(-(a : ℤ) / (b : ℤ)) := by
  have hbZ : (0 : ℤ) < (b : ℤ) := by omega
  have hdiv : (b : ℤ) * (-(a : ℤ) / (b : ℤ)) + -(a : ℤ) % (b : ℤ) = -(a : ℤ) :=
    Int.mul_ediv_add_emod (-(a : ℤ)) (b : ℤ)
  have hlt : -(a : ℤ) % (b : ℤ) < (b : ℤ) := Int.emod_lt_of_pos (-(a : ℤ)) hbZ
  have hnn : 0 ≤ -(a : ℤ) % (b : ℤ) := Int.emod_nonneg (-(a : ℤ)) (ne_of_gt hbZ)
  have hnd : b * ((a + (b - 1)) / b) + (a + (b - 1)) % b = a + (b - 1) := Nat.div_add_mod _ _
  have hnm : (a + (b - 1)) % b < b := Nat.mod_lt _ hb
  have hndZ : (b : ℤ) * (((a + (b - 1)) / b : ℕ) : ℤ) + (((a + (b - 1)) % b : ℕ) : ℤ) =
      (a : ℤ) + (b : ℤ) - 1 := by omega
  have hnmZ : (((a + (b - 1)) % b : ℕ) : ℤ) < (b : ℤ) := by omega
  have hq : (b : ℤ) * ((((a + (b - 1)) / b : ℕ) : ℤ) - -(-(a : ℤ) / (b : ℤ))) =
      ((b : ℤ) - 1 - (((a + (b - 1)) % b : ℕ) : ℤ)) - (-(a : ℤ) % (b : ℤ)) := by linarith
  have hlo : -(b : ℤ) < (b : ℤ) * ((((a + (b - 1)) / b : ℕ) : ℤ) - -(-(a : ℤ) / (b : ℤ))) := by linarith
  have hhi : (b : ℤ) * ((((a + (b - 1)) / b : ℕ) : ℤ) - -(-(a : ℤ) / (b : ℤ))) < (b : ℤ) := by linarith
  have hzero : (((a + (b - 1)) / b : ℕ) : ℤ) - -(-(a : ℤ) / (b : ℤ)) = 0 := by nlinarith
  linarith

theorem rat_nonneg_num_toNat {q : ℚ} (hq : 0 ≤ q) : ((q.num.toNat : ℕ) : ℤ) = q.num :=
  Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)

theorem rat_nonneg_eq_div {q : ℚ} (hq : 0 ≤ q) : (q.num.toNat : ℚ) / (q.den : ℚ) = q := by
  have h := rat_nonneg_num_toNat hq
  calc (q.num.toNat : ℚ) / (q.den : ℚ)
      = ((q.num.toNat : ℤ) : ℚ) / (q.den : ℚ) := by rw [Int.cast_natCast]
    _ = (q.num : ℚ) / (q.den : ℚ) := by rw [h]
    _ = q := Rat.num_div_den q

theorem div_le_cdiv_nat (a b : ℕ) (hb : 0 < b) :
    (a : ℚ) / (b : ℚ) ≤ (((a + b - 1) / b : ℕ) : ℚ) := by
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  have h : a ≤ (a + b - 1) / b * b := by
    have hm := Nat.div_add_mod (a + b - 1) b
    have hlt := Nat.mod_lt (a + b - 1) hb
    have hmul : b * ((a + b - 1) / b) = (a + b - 1) / b * b := Nat.mul_comm _ _
    omega
  exact_mod_cast h

theorem div_le_cdiv_nat' (a b : ℕ) (hb : 0 < b) :
    (a : ℚ) / (b : ℚ) ≤ (((a + (b - 1)) / b : ℕ) : ℚ) := by
  have ha : a + (b - 1) = a + b - 1 := by omega
  rw [ha]
  exact div_le_cdiv_nat a b hb

theorem cdiv_nat_eq_ceil_div (a b : ℕ) (hb : 0 < b) :
    (((a + (b - 1)) / b : ℕ) : ℤ) = ⌈(a : ℚ) / (b : ℚ)⌉ := by
  have h := Rat.ceil_intCast_div_natCast (a : ℤ) b
  simp only [Int.cast_natCast] at h
  rw [h, cdiv_nat_eq_neg_ediv a b hb]

theorem nat_div_le_div (a b : ℕ) (hb : 0 < b) :
    ((a / b : ℕ) : ℚ) ≤ (a : ℚ) / (b : ℚ) := by
  rw [le_div_iff₀ (by exact_mod_cast hb)]
  exact_mod_cast Nat.div_mul_le_self a b

theorem le_qToN64Up {q : ℚ} (hq : 0 ≤ q) : q ≤ (qToN64Up q : ℚ) / (S64 : ℚ) := by
  unfold qToN64Up
  rw [le_div_iff₀ (by rw [S64_cast]; positivity)]
  conv_lhs => rw [← rat_nonneg_eq_div hq]
  rw [div_mul_eq_mul_div]
  have h := div_le_cdiv_nat (q.num.toNat * S64) q.den q.den_pos
  rwa [Nat.cast_mul] at h

theorem qToN64Lo_le {q : ℚ} (hq : 0 ≤ q) : (qToN64Lo q : ℚ) / (S64 : ℚ) ≤ q := by
  unfold qToN64Lo
  rw [div_le_iff₀ (by rw [S64_cast]; positivity)]
  conv_rhs => rw [← rat_nonneg_eq_div hq]
  rw [div_mul_eq_mul_div]
  have h := nat_div_le_div (q.num.toNat * S64) q.den q.den_pos
  rwa [Nat.cast_mul] at h

theorem le_rToN96Hi {q : ℚ} (hq : 0 ≤ q) : q ≤ (rToN96Hi q : ℚ) / (S96 : ℚ) := by
  unfold rToN96Hi
  rw [le_div_iff₀ (by rw [S96_cast]; positivity)]
  conv_lhs => rw [← rat_nonneg_eq_div hq]
  rw [div_mul_eq_mul_div]
  have h := div_le_cdiv_nat (q.num.toNat * S96) q.den q.den_pos
  rwa [Nat.cast_mul] at h

theorem rToN96Lo_le {q : ℚ} (hq : 0 ≤ q) : (rToN96Lo q : ℚ) / (S96 : ℚ) ≤ q := by
  unfold rToN96Lo
  rw [div_le_iff₀ (by rw [S96_cast]; positivity)]
  conv_rhs => rw [← rat_nonneg_eq_div hq]
  rw [div_mul_eq_mul_div]
  have h := nat_div_le_div (q.num.toNat * S96) q.den q.den_pos
  rwa [Nat.cast_mul] at h

theorem sqUpN_eq_sqUpZ (P : ℕ) :
    ∀ (s m : ℕ), ((sqUpN (2 ^ P) (2 ^ P - 1) s m : ℕ) : ℤ) = sqUpZ P s (m : ℤ)
  | 0, _ => rfl
  | s + 1, m => by
      simp only [sqUpN, sqUpZ]
      rw [sqUpN_eq_sqUpZ P s]
      congr 1
      have h := cdiv_nat_eq_neg_ediv (m * m) (2 ^ P) (Nat.two_pow_pos P)
      simpa [Nat.cast_mul] using h

theorem sqUpZ_mono (P : ℕ) :
    ∀ (s : ℕ) {a b : ℤ}, 0 ≤ a → a ≤ b → sqUpZ P s a ≤ sqUpZ P s b
  | 0, _, _, _, hab => hab
  | s + 1, a, b, ha, hab => by
      simp only [sqUpZ]
      have hsq : a * a ≤ b * b := mul_le_mul hab hab ha (le_trans ha hab)
      have hb2 : (0 : ℤ) < (2 ^ P : ℕ) := by positivity
      have hdiv : -(b * b) / ((2 ^ P : ℕ) : ℤ) ≤ -(a * a) / ((2 ^ P : ℕ) : ℤ) :=
        Int.ediv_le_ediv hb2 (neg_le_neg hsq)
      have hnn : 0 ≤ -(-(a * a) / ((2 ^ P : ℕ) : ℤ)) := by
        have h1 : -(a * a) ≤ 0 := neg_nonpos.mpr (mul_nonneg ha ha)
        have h2 : -(a * a) / ((2 ^ P : ℕ) : ℤ) ≤ 0 / ((2 ^ P : ℕ) : ℤ) :=
          Int.ediv_le_ediv hb2 h1
        rw [Int.zero_ediv] at h2
        linarith
      exact sqUpZ_mono P s hnn (neg_le_neg hdiv)

private theorem sqUpN4_eq (scale scale1 : ℕ) :
    ∀ (s m : ℕ), sqUpN4 scale scale1 s m = sqUpN scale scale1 s m
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | s + 4, m => by
      simp only [sqUpN4, sqUpN]
      exact sqUpN4_eq scale scale1 s _

private theorem expLowGoN_zero (p q : ℕ) :
    ∀ (r j acc : ℕ), expLowGoN p q r j 0 acc = acc
  | 0, _, _ => by simp [expLowGoN]
  | r + 1, j, acc => by
      simp only [expLowGoN, Nat.zero_mul, Nat.zero_div, Nat.add_zero]
      exact expLowGoN_zero p q r (j + 1) acc

private theorem expLowGoN4_eq (p q : ℕ) :
    ∀ (r j t acc : ℕ), expLowGoN4 p q r j t acc = expLowGoN p q r j t acc
  | 0, _, _, _ => rfl
  | 1, j, t, acc => by
      unfold expLowGoN4
      by_cases ht : t = 0
      · subst ht; simp [expLowGoN]
      · simp [ht, expLowGoN]
  | 2, j, t, acc => by
      unfold expLowGoN4
      by_cases ht : t = 0
      · subst ht; simp [expLowGoN]
      · simp [ht, expLowGoN]
  | 3, j, t, acc => by
      unfold expLowGoN4
      by_cases ht : t = 0
      · subst ht; simp [expLowGoN]
      · simp [ht, expLowGoN]
  | r + 4, j, t, acc => by
      unfold expLowGoN4
      by_cases ht : t = 0
      · subst ht; simp [expLowGoN_zero]
      · simp only [beq_false_of_ne ht, Bool.false_eq_true, ↓reduceIte, expLowGoN]
        exact expLowGoN4_eq p q r (j + 4) _ _

theorem expUp_le_expUpN (P : ℕ) {u : ℚ} {p q s : ℕ}
    (hq : 0 < q) (hupq : u ≤ (p : ℚ) / (q : ℚ)) (hlt : p < q * 2 ^ s) :
    expUp u s P ≤ (expUpN (2 ^ P) (2 ^ P - 1) p q s : ℚ) / (2 ^ P : ℚ) := by
  unfold expUp expUpN
  dsimp only
  rw [sqUpN4_eq]
  have hcast : ((sqUpN (2 ^ P) (2 ^ P - 1) s ((q * 2 ^ s * 2 ^ P + (q * 2 ^ s - p) - 1) / (q * 2 ^ s - p)) : ℕ) : ℚ) =
      (sqUpZ P s (((q * 2 ^ s * 2 ^ P + (q * 2 ^ s - p) - 1) / (q * 2 ^ s - p) : ℕ) : ℤ) : ℚ) := by
    rw [← sqUpN_eq_sqUpZ P s]; simp
  rw [hcast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hsh : (0 : ℚ) < (2 : ℚ) ^ s := by positivity
  have hqQ : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq
  have hdenPos : 0 < q * 2 ^ s - p := Nat.sub_pos_of_lt hlt
  have h1 : 0 < 1 - ((p : ℚ) / (q : ℚ)) / (2 : ℚ) ^ s := by
    rw [sub_pos, div_div, div_lt_one (mul_pos hqQ hsh)]
    exact_mod_cast hlt
  have h2 : 1 - ((p : ℚ) / (q : ℚ)) / (2 : ℚ) ^ s ≤ 1 - u / (2 : ℚ) ^ s :=
    sub_le_sub_left (div_le_div_of_nonneg_right hupq (le_of_lt hsh)) 1
  have hinv : 1 / (1 - u / (2 : ℚ) ^ s) ≤ 1 / (1 - ((p : ℚ) / (q : ℚ)) / (2 : ℚ) ^ s) :=
    one_div_le_one_div_of_le h1 h2
  have hmul : 1 / (1 - u / (2 : ℚ) ^ s) * (2 : ℚ) ^ P ≤
      1 / (1 - ((p : ℚ) / (q : ℚ)) / (2 : ℚ) ^ s) * (2 : ℚ) ^ P :=
    mul_le_mul_of_nonneg_right hinv (by positivity)
  have heq : 1 / (1 - ((p : ℚ) / (q : ℚ)) / (2 : ℚ) ^ s) * (2 : ℚ) ^ P =
      ((q * 2 ^ s * 2 ^ P : ℕ) : ℚ) / ((q * 2 ^ s - p : ℕ) : ℚ) := by
    have hsub : ((q * 2 ^ s - p : ℕ) : ℚ) = (q : ℚ) * (2 : ℚ) ^ s - (p : ℚ) := by
      rw [Nat.cast_sub (le_of_lt hlt)]; push_cast; rfl
    have hne1 : (q : ℚ) * (2 : ℚ) ^ s ≠ 0 := ne_of_gt (mul_pos hqQ hsh)
    have hne2 : (q : ℚ) * (2 : ℚ) ^ s - (p : ℚ) ≠ 0 := by
      rw [← hsub]; exact_mod_cast ne_of_gt hdenPos
    rw [hsub]; push_cast; field_simp
  have hceil : ⌈1 / (1 - u / (2 : ℚ) ^ s) * (2 : ℚ) ^ P⌉ ≤
      (((q * 2 ^ s * 2 ^ P + (q * 2 ^ s - p) - 1) / (q * 2 ^ s - p) : ℕ) : ℤ) := by
    have hle := Int.ceil_mono hmul
    rw [heq] at hle
    have hc := cdiv_nat_eq_ceil_div (q * 2 ^ s * 2 ^ P) (q * 2 ^ s - p) hdenPos
    have ha : q * 2 ^ s * 2 ^ P + (q * 2 ^ s - p - 1) = q * 2 ^ s * 2 ^ P + (q * 2 ^ s - p) - 1 := by omega
    rw [← ha, hc]
    exact hle
  have hnn : 0 ≤ ⌈1 / (1 - u / (2 : ℚ) ^ s) * (2 : ℚ) ^ P⌉ :=
    Int.ceil_nonneg (mul_nonneg (one_div_nonneg.mpr (le_of_lt (lt_of_lt_of_le h1 h2))) (by positivity))
  exact_mod_cast sqUpZ_mono P s hnn hceil

theorem expLowGoN_eq_expLowGoZ (p q : ℕ) :
    ∀ (r j t acc : ℕ), ((expLowGoN p q r j t acc : ℕ) : ℤ) =
      expLowGoZ (p : ℤ) q r j (t : ℤ) (acc : ℤ)
  | 0, _, t, acc => by simp [expLowGoN, expLowGoZ]
  | r + 1, j, t, acc => by
      simp only [expLowGoN, expLowGoZ]
      rw [expLowGoN_eq_expLowGoZ p q r (j + 1)]
      congr 1

theorem expLow_eq_expLowNat (P : ℕ) {u : ℚ} (hu : 0 ≤ u) (J : ℕ) :
    expLow u J P = (expLowNat (2 ^ P) u.num.toNat u.den J : ℚ) / (2 ^ P : ℚ) := by
  unfold expLow expLowNat
  rw [expLowGoN4_eq]
  have hnum := rat_nonneg_num_toNat hu
  have h := expLowGoN_eq_expLowGoZ u.num.toNat u.den J 0 (2 ^ P) 0
  rw [hnum] at h
  have hq : ((expLowGoN u.num.toNat u.den J 0 (2 ^ P) 0 : ℕ) : ℚ) =
      (expLowGoZ u.num u.den J 0 ((2 ^ P : ℕ) : ℤ) 0 : ℚ) := by exact_mod_cast h
  rw [hq]

private theorem expLowGoN_eq_of_cross {p₁ q₁ p₂ q₂ : ℕ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hcross : p₁ * q₂ = p₂ * q₁) :
    ∀ (r j t acc : ℕ), expLowGoN p₁ q₁ r j t acc = expLowGoN p₂ q₂ r j t acc
  | 0, _, _, _ => rfl
  | r + 1, j, t, acc => by
      simp only [expLowGoN]
      have hdiv : (t * p₁) / (q₁ * (j + 1)) = (t * p₂) / (q₂ * (j + 1)) := by
        rw [← Nat.mul_div_mul_right (t * p₁) (q₁ * (j + 1)) hq₂,
            ← Nat.mul_div_mul_right (t * p₂) (q₂ * (j + 1)) hq₁]
        have h1 : t * p₁ * q₂ = t * p₂ * q₁ := by
          calc t * p₁ * q₂ = t * (p₁ * q₂) := by ring
            _ = t * (p₂ * q₁) := by rw [hcross]
            _ = t * p₂ * q₁ := by ring
        have h2 : q₁ * (j + 1) * q₂ = q₂ * (j + 1) * q₁ := by ring
        rw [h1, h2]
      rw [hdiv]
      exact expLowGoN_eq_of_cross hq₁ hq₂ hcross r (j + 1) _ _

theorem expLowNat_eq_of_div_eq (S : ℕ) {p₁ q₁ p₂ q₂ : ℕ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (heq : (p₁ : ℚ) / (q₁ : ℚ) = (p₂ : ℚ) / (q₂ : ℚ)) (J : ℕ) :
    expLowNat S p₁ q₁ J = expLowNat S p₂ q₂ J := by
  have hq₁Q : (0 : ℚ) < (q₁ : ℚ) := by exact_mod_cast hq₁
  have hq₂Q : (0 : ℚ) < (q₂ : ℚ) := by exact_mod_cast hq₂
  rw [div_eq_div_iff (ne_of_gt hq₁Q) (ne_of_gt hq₂Q)] at heq
  have hcross : p₁ * q₂ = p₂ * q₁ := by exact_mod_cast heq
  unfold expLowNat; rw [expLowGoN4_eq, expLowGoN4_eq]
  exact expLowGoN_eq_of_cross hq₁ hq₂ hcross J 0 S 0

private theorem expLowGoN_le_expLowGo (P : ℕ) {u : ℚ} {p q : ℕ}
    (hpq : (p : ℚ) / (q : ℚ) ≤ u) (hq : 0 < q) :
    ∀ (r j t acc : ℕ) {tQ accQ : ℚ},
      (t : ℚ) / (2 : ℚ) ^ P ≤ tQ →
      (acc : ℚ) / (2 : ℚ) ^ P ≤ accQ →
      (expLowGoN p q r j t acc : ℚ) / (2 : ℚ) ^ P ≤ expLowGo u P r j tQ accQ
  | 0, _, t, acc, tQ, accQ, ht, hacc => by
      simp only [expLowGoN, expLowGo, Nat.cast_add, add_div]
      linarith
  | r + 1, j, t, acc, tQ, accQ, ht, hacc => by
      simp only [expLowGoN, expLowGo]
      apply expLowGoN_le_expLowGo P hpq hq r (j + 1)
      · unfold rdown
        apply div_le_div_of_nonneg_right _ (by positivity)
        have h2p : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
        have hqQ : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq
        have hjQ : (0 : ℚ) < (j : ℚ) + 1 := by positivity
        have h1 : (((t * p) / (q * (j + 1)) : ℕ) : ℚ) ≤
            ((t * p : ℕ) : ℚ) / ((q * (j + 1) : ℕ) : ℚ) :=
          nat_div_le_div (t * p) (q * (j + 1)) (Nat.mul_pos hq (Nat.succ_pos j))
        have h2 : ((t * p : ℕ) : ℚ) / ((q * (j + 1) : ℕ) : ℚ) ≤ tQ * u / ((j : ℚ) + 1) * (2 : ℚ) ^ P := by
          have ht0 : (0 : ℚ) ≤ (t : ℚ) / (2 : ℚ) ^ P := by positivity
          have hpq0 : (0 : ℚ) ≤ (p : ℚ) / (q : ℚ) := by positivity
          have hmul : (t : ℚ) / (2 : ℚ) ^ P * ((p : ℚ) / (q : ℚ)) ≤ tQ * u :=
            mul_le_mul ht hpq hpq0 (le_trans ht0 ht)
          have hdiv : (t : ℚ) / (2 : ℚ) ^ P * ((p : ℚ) / (q : ℚ)) / ((j : ℚ) + 1) * (2 : ℚ) ^ P ≤
              tQ * u / ((j : ℚ) + 1) * (2 : ℚ) ^ P :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hmul (le_of_lt hjQ)) (le_of_lt h2p)
          have heq : (t : ℚ) / (2 : ℚ) ^ P * ((p : ℚ) / (q : ℚ)) / ((j : ℚ) + 1) * (2 : ℚ) ^ P =
              ((t * p : ℕ) : ℚ) / ((q * (j + 1) : ℕ) : ℚ) := by
            push_cast; field_simp
          rwa [heq] at hdiv
        have hfl : (((t * p) / (q * (j + 1)) : ℕ) : ℤ) ≤ ⌊tQ * u / ((j : ℚ) + 1) * (2 : ℚ) ^ P⌋ := by
          rw [Int.le_floor]
          exact_mod_cast le_trans h1 h2
        have hflQ : (((t * p / (q * (j + 1)) : ℕ) : ℤ) : ℚ) ≤ (⌊tQ * u / ((j : ℚ) + 1) * (2 : ℚ) ^ P⌋ : ℚ) :=
          Int.cast_le.mpr hfl
        rwa [Int.cast_natCast] at hflQ
      · simp only [Nat.cast_add, add_div]
        linarith

theorem expLowNat_le_expLow (P : ℕ) {u : ℚ} {p q : ℕ}
    (hpq : (p : ℚ) / (q : ℚ) ≤ u) (hq : 0 < q) (J : ℕ) :
    (expLowNat (2 ^ P) p q J : ℚ) / (2 : ℚ) ^ P ≤ expLow u J P := by
  rw [expLow_def, expLowNat, expLowGoN4_eq]
  apply expLowGoN_le_expLowGo P hpq hq J 0 (2 ^ P) 0
  · push_cast; rw [div_self (by positivity)]
  · simp

theorem powUpGo_nonneg (P : ℕ) : ∀ (bits : ℕ) {x : ℚ} (e : ℕ), 0 ≤ x → 0 ≤ powUpGo P bits x e
  | 0, _, _, _ => by simp [powUpGo]
  | _ + 1, _, 0, _ => by simp [powUpGo]
  | bits + 1, x, e + 1, hx => by
      simp only [powUpGo]
      have hsq : 0 ≤ rup (x * x) P := le_trans (mul_nonneg hx hx) (le_rup _ _)
      have ih := powUpGo_nonneg P bits ((e + 1) / 2) hsq
      split_ifs
      · exact ih
      · exact le_trans (mul_nonneg hx ih) (le_rup _ _)

theorem powUpGo_le_powUpGoN (P : ℕ) :
    ∀ (bits : ℕ) {x : ℚ} {m : ℕ} (e : ℕ),
      0 ≤ x → x ≤ (m : ℚ) / (2 ^ P : ℚ) →
      powUpGo P bits x e ≤ (powUpGoN (2 ^ P) (2 ^ P - 1) bits m e : ℚ) / (2 ^ P : ℚ)
  | 0, _, _, _, _, _ => by
      simp only [powUpGo, powUpGoN, Nat.cast_pow, Nat.cast_ofNat]
      rw [div_self (by positivity)]
  | _ + 1, _, _, 0, _, _ => by
      simp only [powUpGo, powUpGoN, Nat.cast_pow, Nat.cast_ofNat]
      rw [div_self (by positivity)]
  | bits + 1, x, m, e + 1, hx0, hxm => by
      simp only [powUpGo, powUpGoN]
      have h2p : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
      have hsq : rup (x * x) P ≤ (((m * m + (2 ^ P - 1)) / 2 ^ P : ℕ) : ℚ) / (2 ^ P : ℚ) := by
        unfold rup
        apply div_le_div_of_nonneg_right _ (le_of_lt h2p)
        have hmul : x * x * (2 : ℚ) ^ P ≤ ((m * m : ℕ) : ℚ) / ((2 ^ P : ℕ) : ℚ) := by
          have h1 : x * x ≤ ((m : ℚ) / (2 : ℚ) ^ P) * ((m : ℚ) / (2 : ℚ) ^ P) :=
            mul_le_mul hxm hxm hx0 (by positivity)
          calc x * x * (2 : ℚ) ^ P
              ≤ ((m : ℚ) / (2 : ℚ) ^ P) * ((m : ℚ) / (2 : ℚ) ^ P) * (2 : ℚ) ^ P :=
                mul_le_mul_of_nonneg_right h1 (le_of_lt h2p)
            _ = ((m * m : ℕ) : ℚ) / ((2 ^ P : ℕ) : ℚ) := by push_cast; field_simp
        have hc := Int.ceil_mono hmul
        rw [← cdiv_nat_eq_ceil_div (m * m) (2 ^ P) (Nat.two_pow_pos P)] at hc
        have hcQ : (⌈x * x * (2 : ℚ) ^ P⌉ : ℚ) ≤ ((((m * m + (2 ^ P - 1)) / 2 ^ P : ℕ) : ℤ) : ℚ) :=
          Int.cast_le.mpr hc
        rwa [Int.cast_natCast] at hcQ
      have hsq0 : 0 ≤ rup (x * x) P := le_trans (mul_nonneg hx0 hx0) (le_rup _ _)
      have ih := powUpGo_le_powUpGoN P bits ((e + 1) / 2) hsq0 hsq
      by_cases he : (e + 1) % 2 = 0
      · simp [he, ih]
      · have hbeq : ((e + 1) % 2 == 0) = false := beq_false_of_ne he
        simp only [he, ↓reduceIte, hbeq, Bool.false_eq_true]
        unfold rup
        apply div_le_div_of_nonneg_right _ (le_of_lt h2p)
        have hih0 : 0 ≤ powUpGo P bits (rup (x * x) P) ((e + 1) / 2) :=
          powUpGo_nonneg P bits ((e + 1) / 2) hsq0
        have hmul : x * powUpGo P bits (rup (x * x) P) ((e + 1) / 2) * (2 : ℚ) ^ P ≤
            ((m * powUpGoN (2 ^ P) (2 ^ P - 1) bits ((m * m + (2 ^ P - 1)) / 2 ^ P) ((e + 1) / 2) : ℕ) : ℚ) /
              ((2 ^ P : ℕ) : ℚ) := by
          have h1 := mul_le_mul hxm ih hih0 (by positivity)
          calc x * powUpGo P bits (rup (x * x) P) ((e + 1) / 2) * (2 : ℚ) ^ P
              ≤ ((m : ℚ) / (2 : ℚ) ^ P) *
                  ((powUpGoN (2 ^ P) (2 ^ P - 1) bits ((m * m + (2 ^ P - 1)) / 2 ^ P) ((e + 1) / 2) : ℚ) / (2 : ℚ) ^ P) *
                  (2 : ℚ) ^ P := mul_le_mul_of_nonneg_right h1 (le_of_lt h2p)
            _ = _ := by push_cast; field_simp
        have hc := Int.ceil_mono hmul
        rw [← cdiv_nat_eq_ceil_div _ (2 ^ P) (Nat.two_pow_pos P)] at hc
        have hcQ : (⌈x * powUpGo P bits (rup (x * x) P) ((e + 1) / 2) * (2 : ℚ) ^ P⌉ : ℚ) ≤
            ((((m * powUpGoN (2 ^ P) (2 ^ P - 1) bits ((m * m + (2 ^ P - 1)) / 2 ^ P) ((e + 1) / 2) + (2 ^ P - 1)) / 2 ^ P : ℕ) : ℤ) : ℚ) :=
          Int.cast_le.mpr hc
        rwa [Int.cast_natCast] at hcQ

theorem powUpQ_le_powUpN64 {x : ℚ} {m : ℕ} (e : ℕ)
    (hx0 : 0 ≤ x) (hxm : x ≤ (m : ℚ) / (S64 : ℚ)) :
    powUpQ 64 x e ≤ (powUpN64 m e : ℚ) / (S64 : ℚ) := by
  have hxm' : x ≤ (m : ℚ) / (2 : ℚ) ^ 64 := by rwa [← S64_cast]
  have h := powUpGo_le_powUpGoN 64 32 e hx0 hxm'
  rw [← S64_cast] at h
  exact h

private theorem powUpGoN_step64 (bits m e : ℕ) (he : 0 < e) :
    powUpGoN S64 S64m1 (bits + 1) m e =
      let h := powUpGoN S64 S64m1 bits (sq64 m) (e / 2)
      if e % 2 == 0 then h else mul64 m h := by
  cases e with
  | zero => omega
  | succ k => rfl

theorem evalPowSplit7_eq (m topQ e : ℕ) (he : 128 ≤ e) :
    evalPowSplit7 (mkPowSplit7 m topQ) e = powUpN64 m e := by
  unfold evalPowSplit7 mkPowSplit7 powUpN64
  dsimp only
  by_cases hq : (e / 128 == topQ) = true
  · simp only [hq, ↓reduceIte]
    have hq' : e / 128 = topQ := beq_iff_eq.mp hq
    subst hq'
    have h0 : 0 < e := by omega
    have h1 : 0 < e / 2 := by omega
    have h2 : 0 < e / 4 := by omega
    have h3 : 0 < e / 8 := by omega
    have h4 : 0 < e / 16 := by omega
    have h5 : 0 < e / 32 := by omega
    have h6 : 0 < e / 64 := by omega
    have hd1 : e / 2 / 2 = e / 4 := by omega
    have hd2 : e / 4 / 2 = e / 8 := by omega
    have hd3 : e / 8 / 2 = e / 16 := by omega
    have hd4 : e / 16 / 2 = e / 32 := by omega
    have hd5 : e / 32 / 2 = e / 64 := by omega
    have hd6 : e / 64 / 2 = e / 128 := by omega
    rw [powUpGoN_step64 31 m e h0]
    rw [powUpGoN_step64 30 _ (e / 2) h1, hd1]
    rw [powUpGoN_step64 29 _ (e / 4) h2, hd2]
    rw [powUpGoN_step64 28 _ (e / 8) h3, hd3]
    rw [powUpGoN_step64 27 _ (e / 16) h4, hd4]
    rw [powUpGoN_step64 26 _ (e / 32) h5, hd5]
    rw [powUpGoN_step64 25 _ (e / 64) h6, hd6]
  · simp only [hq, ↓reduceIte, Bool.false_eq_true]

/-! ### Section 2: Precomputed `(D, H, k, a)` tables and fast Chernoff checkers -/

theorem qToN64Up_div_pow64 (m : ℕ) : qToN64Up ((m : ℚ) / (2 : ℚ) ^ 64) = m := by
  unfold qToN64Up
  set q : ℚ := (m : ℚ) / (2 : ℚ) ^ 64
  have hq0 : 0 ≤ q := by positivity
  have h1 : (q.num.toNat : ℚ) / (q.den : ℚ) = (m : ℚ) / (S64 : ℚ) := by
    rw [rat_nonneg_eq_div hq0, S64_cast]
  have hd : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  have hS : (0 : ℚ) < S64 := by rw [S64_cast]; positivity
  have hmulQ : (q.num.toNat : ℚ) * (S64 : ℚ) = (m : ℚ) * (q.den : ℚ) := by
    have := (div_eq_div_iff (ne_of_gt hd) (ne_of_gt hS)).mp h1
    exact this
  have hmul : q.num.toNat * S64 = m * q.den := by exact_mod_cast hmulQ
  rw [hmul]
  have hdp := q.den_pos
  have hlt : q.den - 1 < q.den := by omega
  have ha : m * q.den + q.den - 1 = (q.den - 1) + q.den * m := by
    have := Nat.mul_comm m q.den; omega
  rw [ha, Nat.add_mul_div_left _ _ hdp, Nat.div_eq_of_lt hlt, Nat.zero_add]

theorem qToN64Lo_div_pow64 (m : ℕ) : qToN64Lo ((m : ℚ) / (2 : ℚ) ^ 64) = m := by
  unfold qToN64Lo
  set q : ℚ := (m : ℚ) / (2 : ℚ) ^ 64
  have hq0 : 0 ≤ q := by positivity
  have h1 : (q.num.toNat : ℚ) / (q.den : ℚ) = (m : ℚ) / (S64 : ℚ) := by
    rw [rat_nonneg_eq_div hq0, S64_cast]
  have hd : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  have hS : (0 : ℚ) < S64 := by rw [S64_cast]; positivity
  have hmulQ : (q.num.toNat : ℚ) * (S64 : ℚ) = (m : ℚ) * (q.den : ℚ) :=
    (div_eq_div_iff (ne_of_gt hd) (ne_of_gt hS)).mp h1
  have hmul : q.num.toNat * S64 = m * q.den := by exact_mod_cast hmulQ
  rw [hmul, Nat.mul_div_cancel _ q.den_pos]

theorem rup64_eq_qToN64Up {x : ℚ} (hx : 0 ≤ x) :
    rup x 64 = (qToN64Up (rup x 64) : ℚ) / (S64 : ℚ) := by
  have hnn : 0 ≤ ⌈x * (2 : ℚ) ^ 64⌉ := Int.ceil_nonneg (mul_nonneg hx (by positivity))
  have hm : ((⌈x * (2 : ℚ) ^ 64⌉.toNat : ℕ) : ℤ) = ⌈x * (2 : ℚ) ^ 64⌉ := Int.toNat_of_nonneg hnn
  have hr : rup x 64 = (⌈x * (2 : ℚ) ^ 64⌉.toNat : ℚ) / (2 : ℚ) ^ 64 := by
    conv_lhs => unfold rup; rw [← hm, Int.cast_natCast]
  rw [hr, qToN64Up_div_pow64, S64_cast]

theorem rdown64_eq_qToN64Lo {x : ℚ} (hx : 0 ≤ x) :
    rdown x 64 = (qToN64Lo (rdown x 64) : ℚ) / (S64 : ℚ) := by
  have hnn : 0 ≤ ⌊x * (2 : ℚ) ^ 64⌋ := Int.floor_nonneg.mpr (mul_nonneg hx (by positivity))
  have hm : ((⌊x * (2 : ℚ) ^ 64⌋.toNat : ℕ) : ℤ) = ⌊x * (2 : ℚ) ^ 64⌋ := Int.toNat_of_nonneg hnn
  have hr : rdown x 64 = (⌊x * (2 : ℚ) ^ 64⌋.toNat : ℚ) / (2 : ℚ) ^ 64 := by
    conv_lhs => unfold rdown; rw [← hm, Int.cast_natCast]
  rw [hr, qToN64Lo_div_pow64, S64_cast]

theorem expLowGoN_ge_acc_add_t (p q : ℕ) :
    ∀ (r j t acc : ℕ), acc + t ≤ expLowGoN p q r j t acc
  | 0, _, _, _ => le_rfl
  | r + 1, j, t, acc => by
      simp only [expLowGoN]
      exact le_trans (Nat.le_add_right _ _) (expLowGoN_ge_acc_add_t p q r (j + 1) _ _)

theorem scale_le_expLowNat (scale p q J : ℕ) : scale ≤ expLowNat scale p q J := by
  unfold expLowNat; rw [expLowGoN4_eq]
  simpa using expLowGoN_ge_acc_add_t p q J 0 scale 0

private theorem sqUpN_ge_linear (P : ℕ) {p q : ℕ} (hq : 0 < q) :
    ∀ (s m : ℕ),
      (q * 2 ^ s + p) * 2 ^ P ≤ q * 2 ^ s * m →
      (q + p) * 2 ^ P ≤ q * sqUpN (2 ^ P) (2 ^ P - 1) s m
  | 0, m, h => by simpa [sqUpN] using h
  | s + 1, m, h => by
      simp only [sqUpN]
      apply sqUpN_ge_linear P hq s
      -- Need: (q * 2^s + p) * 2^P ≤ q * 2^s * ((m * m + 2^P - 1) / 2^P)
      -- From h: (q * 2^(s+1) + p) * 2^P ≤ q * 2^(s+1) * m
      -- Square both sides:
      -- (q * 2^(s+1))^2 * m^2 ≥ ((q * 2^(s+1) + p) * 2^P)^2
      --   = (q^2 * 4 * 2^(2s) + 4 * q * 2^s * p + p^2) * 2^(2P)
      --   ≥ 4 * q * 2^s * (q * 2^s + p) * 2^(2P)
      -- Divide by 4 * q * 2^s * 2^P: q * 2^s * (m^2 / 2^P) ≥ (q * 2^s + p) * 2^P!
      have h2p : 0 < 2 ^ P := Nat.two_pow_pos P
      have hdiv : m * m ≤ ((m * m + (2 ^ P - 1)) / 2 ^ P) * 2 ^ P := by
        have hm := Nat.div_add_mod (m * m + (2 ^ P - 1)) (2 ^ P)
        have hlt := Nat.mod_lt (m * m + (2 ^ P - 1)) h2p
        have hc := Nat.mul_comm (2 ^ P) ((m * m + (2 ^ P - 1)) / 2 ^ P)
        omega
      set A := q * 2 ^ s
      have hA : 0 < A := Nat.mul_pos hq (Nat.two_pow_pos s)
      have h' : (2 * A + p) * 2 ^ P ≤ 2 * A * m := by
        have : q * 2 ^ (s + 1) = 2 * A := by simp [A, pow_succ]; ring
        rwa [this] at h
      have hsq : ((2 * A + p) * 2 ^ P) ^ 2 ≤ (2 * A * m) ^ 2 := Nat.pow_le_pow_left h' 2
      have hkey : 4 * A * (A + p) * 2 ^ P * 2 ^ P ≤ 4 * A * A * (m * m) := by
        have h1 : 4 * A * (A + p) * 2 ^ P * 2 ^ P ≤ ((2 * A + p) * 2 ^ P) ^ 2 := by
          have : ((2 * A + p) * 2 ^ P) ^ 2 = 4 * A * (A + p) * 2 ^ P * 2 ^ P + (p * 2 ^ P) ^ 2 := by ring
          omega
        have h2 : (2 * A * m) ^ 2 = 4 * A * A * (m * m) := by ring
        omega
      have hkey2 : 4 * A * 2 ^ P * ((A + p) * 2 ^ P) ≤ 4 * A * 2 ^ P * (A * ((m * m + (2 ^ P - 1)) / 2 ^ P)) := by
        calc 4 * A * 2 ^ P * ((A + p) * 2 ^ P)
            = 4 * A * (A + p) * 2 ^ P * 2 ^ P := by ring
          _ ≤ 4 * A * A * (m * m) := hkey
          _ ≤ 4 * A * A * (((m * m + (2 ^ P - 1)) / 2 ^ P) * 2 ^ P) := Nat.mul_le_mul_left _ hdiv
          _ = 4 * A * 2 ^ P * (A * ((m * m + (2 ^ P - 1)) / 2 ^ P)) := by ring
      exact Nat.le_of_mul_le_mul_left hkey2 (by positivity)

theorem expUpN_ge_linear (P p q s : ℕ) (hq : 0 < q) (hlt : p < q * 2 ^ s) :
    (q + p) * 2 ^ P ≤ q * expUpN (2 ^ P) (2 ^ P - 1) p q s := by
  unfold expUpN
  dsimp only
  rw [sqUpN4_eq]
  apply sqUpN_ge_linear P hq s
  set B := q * 2 ^ s
  have hden : 0 < B - p := Nat.sub_pos_of_lt hlt
  have hdiv : B * 2 ^ P ≤ ((B * 2 ^ P + (B - p) - 1) / (B - p)) * (B - p) := by
    have hm := Nat.div_add_mod (B * 2 ^ P + (B - p) - 1) (B - p)
    have hlt' := Nat.mod_lt (B * 2 ^ P + (B - p) - 1) hden
    have hc := Nat.mul_comm (B - p) ((B * 2 ^ P + (B - p) - 1) / (B - p))
    omega
  have h1 : (B + p) * (B - p) ≤ B * B := by
    have hle : p ≤ B := le_of_lt hlt
    zify [hle]
    nlinarith
  have h2 : (B - p) * ((B + p) * 2 ^ P) ≤ (B - p) * (B * ((B * 2 ^ P + (B - p) - 1) / (B - p))) := by
    calc (B - p) * ((B + p) * 2 ^ P)
        = (B + p) * (B - p) * 2 ^ P := by ring
      _ ≤ B * B * 2 ^ P := Nat.mul_le_mul_right _ h1
      _ = B * (B * 2 ^ P) := by ring
      _ ≤ B * (((B * 2 ^ P + (B - p) - 1) / (B - p)) * (B - p)) := Nat.mul_le_mul_left _ hdiv
      _ = (B - p) * (B * ((B * 2 ^ P + (B - p) - 1) / (B - p))) := by ring
  exact Nat.le_of_mul_le_mul_left h2 hden

structure CLTable where
  states : List (ℕ × ℕ)
  rem : ℕ
  yT : ℕ
  den : ℕ
  negStates : List (ℕ × ℕ)
  negRem : ℕ
  y0 : ℕ
  deriving DecidableEq

structure Precomp0 where
  scDen : ℕ
  m1Hi : List ℕ
  m1Lo : List ℕ
  m2Hi : List ℕ
  mMax : List ℕ
  cl : List CLTable
  w5_0 : ℕ
  w5_1 : ℕ
  w5_2 : ℕ
  w5_3 : ℕ
  den5 : ℕ
  y5_0_nat : ℕ
  y5_1_nat : ℕ
  y5_2_nat : ℕ
  y5_3_nat : ℕ
  deriving DecidableEq

def mkCL (k a n : ℕ) : CLTable :=
  let den := (2 ^ a) ^ (n * k)
  let states := (lawStates 4).map fun p => (lawWt k a n p.1 p.2, lawY k n p.1 p.2)
  let rem := den - lawMass k a n 4
  let yT := lawY k n 4 0
  let negStates := (List.range 4).map fun w => (lawWt k a n w 0, lawY k n w 0)
  let mass0 := ((List.range 4).map fun w => lawWt k a n w 0).sum
  let negRem := den - mass0
  ⟨states, rem, yT, den, negStates, negRem, lawY k n 0 0⟩

def mkPrecomp0 (D H k a : ℕ) : Precomp0 :=
  ⟨2 ^ (a * k - (D - H)),
   (List.range 9).map (fun n => qToN64Up (yM1Hi D H k a n)),
   (List.range 9).map (fun n => qToN64Lo (yM1Lo D H k a n)),
   (List.range 9).map (fun n => qToN64Up (yM2Hi D H k a n)),
   (List.range 9).map (fun n => qToN64Up (yMMax D H k a n)),
   [mkCL k a 4, mkCL k a 5, mkCL k a 6, mkCL k a 7, mkCL k a 8],
   lawWt k a 5 0 0,
   lawWt k a 5 1 0 + lawWt k a 5 1 1,
   lawWt k a 5 2 0 + lawWt k a 5 2 1 + lawWt k a 5 2 2,
   (2 ^ a) ^ (5 * k) - lawMass k a 5 3,
   (2 ^ a) ^ (5 * k),
   lawY k 5 0 0,
   lawY k 5 1 0,
   lawY k 5 2 0,
   lawY k 5 3 0⟩

def clPosN (scDen : ℕ) (cl : CLTable) (sM : ℕ) (tn td0 : ℕ) : ℕ :=
  let td := td0 * scDen
  let s1 := cl.states.foldl (fun acc (wt, y) => acc + wt * expUpN S64 S64m1 (tn * y) td sM) 0
  let eT := expUpN S64 S64m1 (tn * cl.yT) td sM
  (s1 + cl.rem * eT + cl.den - 1) / cl.den

def clNegN (scDen : ℕ) (cl : CLTable) (jE : ℕ) (tn td0 : ℕ) : ℕ :=
  let td := td0 * scDen
  let s1 := cl.negStates.foldl (fun acc (wt, y) =>
    let e := expLowNat S64 (tn * y) td jE
    acc + (wt * S64 * S64 + e - 1) / e) 0
  (s1 + cl.negRem * S64 + cl.den - 1) / cl.den

def quadPosNat64 (m1N m2N ymN sM tn td : ℕ) : ℕ :=
  if ymN == 0 then 0
  else
    let e := expUpN S128 S128m1 (tn * ymN) (td * S64) sM
    let numE := e * td - S128 * td - S64 * tn * ymN
    let ym2 := ymN * ymN
    let num := tn * m1N * ym2 + numE * m2N
    let den := td * ym2
    (num + den - 1) / den

def quadNegNat64 (m1LoN m2N tn td : ℕ) : ℕ :=
  let lhs := 2 * tn * td * m1LoN
  let rhs := tn * tn * m2N
  if lhs ≤ rhs then 0
  else (lhs - rhs) / (2 * td * td)

theorem lawY_le_zero_fast (k n w v : ℕ) (hvw : v ≤ w) (hwk : w ≤ k) :
    lawY k n w v ≤ lawY k n 0 0 := by
  unfold lawY
  simp only [Nat.sub_zero, pow_zero, mul_one]
  have h1 : (n - 1) ^ (w - v) ≤ n ^ (w - v) := Nat.pow_le_pow_left (Nat.sub_le n 1) _
  have h2 : (n - 2) ^ v ≤ n ^ v := Nat.pow_le_pow_left (Nat.sub_le n 2) _
  calc n ^ (k - w) * (n - 1) ^ (w - v) * (n - 2) ^ v
      ≤ n ^ (k - w) * n ^ (w - v) * n ^ v :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
    _ = n ^ ((k - w) + (w - v) + v) := by rw [← pow_add, ← pow_add]
    _ = n ^ k := by congr 1; omega

private theorem foldl_add_nat_eq_sum {α : Type} (f : α → ℕ) :
    ∀ (l : List α) (init : ℕ), l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum
  | [], init => by simp
  | x :: xs, init => by
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [foldl_add_nat_eq_sum f xs (init + f x)]
      omega

theorem sc_eq_inv_scDen {D H k a : ℕ} (hH : D - H ≤ a * k) :
    (2 : ℚ) ^ (D - H) / (2 ^ a : ℚ) ^ k = 1 / ((2 ^ (a * k - (D - H)) : ℕ) : ℚ) := by
  have hpow : ((2 ^ a : ℚ) ^ k) = (2 : ℚ) ^ (a * k) := by rw [← pow_mul]
  rw [hpow, Nat.cast_pow, Nat.cast_ofNat]
  rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
  congr 1; omega

private theorem list_sum_div (l : List ℚ) (c : ℚ) :
    l.sum / c = (l.map (· / c)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [add_div, ih]

private theorem list_sum_le_list_sum {α : Type} {f g : α → ℚ} :
    ∀ (l : List α), (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum
  | [], _ => le_rfl
  | x :: xs, h => by
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (h x (List.mem_cons_self ..))
        (list_sum_le_list_sum xs (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem classLawPosMGF_le_clPosN {D H k a n sM : ℕ} {t : ℚ}
    (hH : D - H ≤ a * k) (hk4 : 4 ≤ k) (ht : 0 ≤ t)
    (hlt : t.num.toNat * lawY k n 0 0 < t.den * 2 ^ (a * k - (D - H)) * 2 ^ sM) :
    classLawPosMGF D H k a n sM t ≤
      (clPosN (2 ^ (a * k - (D - H))) (mkCL k a n) sM t.num.toNat t.den : ℚ) / (S64 : ℚ) := by
  unfold classLawPosMGF clPosN mkCL
  dsimp only
  set scDen := 2 ^ (a * k - (D - H))
  set denN := (2 ^ a) ^ (n * k)
  have hsc : (2 : ℚ) ^ (D - H) / (2 ^ a : ℚ) ^ k = 1 / (scDen : ℚ) := sc_eq_inv_scDen hH
  have hdenPos : 0 < denN := Nat.pow_pos (Nat.two_pow_pos a)
  have hdenQ : (0 : ℚ) < (denN : ℚ) := by exact_mod_cast hdenPos
  have hS64 : (0 : ℚ) < (S64 : ℚ) := by rw [S64_cast]; positivity
  have htdPos : 0 < t.den * scDen := Nat.mul_pos t.den_pos (Nat.two_pow_pos _)
  have hterm : ∀ w v, v ≤ w → w ≤ k →
      expUp (t * (lawY k n w v : ℚ) * ((2 : ℚ) ^ (D - H) / (2 ^ a : ℚ) ^ k)) sM 64 ≤
        (expUpN S64 S64m1 (t.num.toNat * lawY k n w v) (t.den * scDen) sM : ℚ) / (S64 : ℚ) := by
    intro w v hvw hwk
    have hyle : lawY k n w v ≤ lawY k n 0 0 := lawY_le_zero_fast k n w v hvw hwk
    have hltw : t.num.toNat * lawY k n w v < t.den * scDen * 2 ^ sM :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ hyle) hlt
    have heq : t * (lawY k n w v : ℚ) * ((2 : ℚ) ^ (D - H) / (2 ^ a : ℚ) ^ k) =
        ((t.num.toNat * lawY k n w v : ℕ) : ℚ) / ((t.den * scDen : ℕ) : ℚ) := by
      conv_lhs => rw [hsc, ← rat_nonneg_eq_div ht]
      push_cast; ring
    have hle := expUp_le_expUpN 64 htdPos (le_of_eq heq) hltw
    rw [← S64m1_eq, ← S64_eq, ← S64_cast] at hle
    exact hle
  -- Bound s1
  rw [foldl_add_nat_eq_sum (fun p : ℕ × ℕ => p.1 * expUpN S64 S64m1 (t.num.toNat * p.2) (t.den * scDen) sM),
    Nat.zero_add, List.map_map]
  set s1N := ((lawStates 4).map fun p =>
    lawWt k a n p.1 p.2 * expUpN S64 S64m1 (t.num.toNat * lawY k n p.1 p.2) (t.den * scDen) sM).sum
  have hs1 : ((lawStates 4).map fun p =>
      (lawWt k a n p.1 p.2 : ℚ) *
        expUp (t * (lawY k n p.1 p.2 : ℚ) * ((2 : ℚ) ^ (D - H) / (2 ^ a : ℚ) ^ k)) sM 64).sum ≤
      (s1N : ℚ) / (S64 : ℚ) := by
    have hsum : (s1N : ℚ) / (S64 : ℚ) = ((lawStates 4).map fun p =>
        (lawWt k a n p.1 p.2 : ℚ) *
          ((expUpN S64 S64m1 (t.num.toNat * lawY k n p.1 p.2) (t.den * scDen) sM : ℚ) / (S64 : ℚ))).sum := by
      simp only [s1N, Nat.cast_list_sum, list_sum_div, List.map_map]
      congr 1; apply List.map_congr_left; intro p _; dsimp only [Function.comp_def]
      push_cast; ring
    rw [hsum]
    apply list_sum_le_list_sum
    intro p hp
    have hmem : p.2 ≤ p.1 ∧ p.1 < 4 := by
      simp only [lawStates, List.mem_flatMap, List.mem_range, List.mem_map] at hp
      rcases hp with ⟨w, hw, v, hv, hp'⟩
      cases hp'; exact ⟨by omega, hw⟩
    exact mul_le_mul_of_nonneg_left (hterm p.1 p.2 hmem.1 (by omega)) (by positivity)
  have heT := hterm 4 0 (Nat.zero_le 4) hk4
  set eTN := expUpN S64 S64m1 (t.num.toNat * lawY k n 4 0) (t.den * scDen) sM
  set remN := denN - lawMass k a n 4
  have hnum : ((lawStates 4).map fun p =>
        (lawWt k a n p.1 p.2 : ℚ) *
          expUp (t * (lawY k n p.1 p.2 : ℚ) * ((2 : ℚ) ^ (D - H) / (2 ^ a : ℚ) ^ k)) sM 64).sum +
      (remN : ℚ) * expUp (t * (lawY k n 4 0 : ℚ) * ((2 : ℚ) ^ (D - H) / (2 ^ a : ℚ) ^ k)) sM 64 ≤
      ((s1N + remN * eTN : ℕ) : ℚ) / (S64 : ℚ) := by
    have hr := mul_le_mul_of_nonneg_left heT (by positivity : (0 : ℚ) ≤ (remN : ℚ))
    calc _ ≤ (s1N : ℚ) / (S64 : ℚ) + (remN : ℚ) * ((eTN : ℚ) / (S64 : ℚ)) := add_le_add hs1 hr
      _ = ((s1N + remN * eTN : ℕ) : ℚ) / (S64 : ℚ) := by push_cast; ring
  have hdenCast : ((2 ^ a : ℚ) ^ (n * k)) = (denN : ℚ) := by simp [denN]
  rw [hdenCast]
  unfold rup
  rw [← S64_cast]
  apply div_le_div_of_nonneg_right _ (le_of_lt hS64)
  have hmul : (((lawStates 4).map fun p =>
        (lawWt k a n p.1 p.2 : ℚ) *
          expUp (t * (lawY k n p.1 p.2 : ℚ) * ((2 : ℚ) ^ (D - H) / (2 ^ a : ℚ) ^ k)) sM 64).sum +
      (remN : ℚ) * expUp (t * (lawY k n 4 0 : ℚ) * ((2 : ℚ) ^ (D - H) / (2 ^ a : ℚ) ^ k)) sM 64) /
      (denN : ℚ) * (S64 : ℚ) ≤ ((s1N + remN * eTN : ℕ) : ℚ) / (denN : ℚ) := by
    have h1 := div_le_div_of_nonneg_right hnum (le_of_lt hdenQ)
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hS64)
    have h3 : ((s1N + remN * eTN : ℕ) : ℚ) / (S64 : ℚ) / (denN : ℚ) * (S64 : ℚ) =
        ((s1N + remN * eTN : ℕ) : ℚ) / (denN : ℚ) := by field_simp
    rwa [h3] at h2
  have hc := Int.ceil_mono hmul
  have hc2 := cdiv_nat_eq_ceil_div (s1N + remN * eTN) denN hdenPos
  have ha : s1N + remN * eTN + (denN - 1) = s1N + remN * eTN + denN - 1 := by omega
  rw [ha] at hc2
  rw [← hc2] at hc
  have hcQ : (⌈_⌉ : ℚ) ≤ (((((s1N + remN * eTN + denN - 1) / denN : ℕ) : ℤ) : ℚ)) := Int.cast_le.mpr hc
  rwa [Int.cast_natCast] at hcQ

theorem classLawNegMGF_le_clNegN {D H k a n jE : ℕ} {t : ℚ}
    (hH : D - H ≤ a * k) (ht : 0 ≤ t) :
    classLawNegMGF D H k a n jE t ≤
      (clNegN (2 ^ (a * k - (D - H))) (mkCL k a n) jE t.num.toNat t.den : ℚ) / (S64 : ℚ) := by
  unfold classLawNegMGF clNegN mkCL
  dsimp only
  set scDen := 2 ^ (a * k - (D - H))
  set denN := (2 ^ a) ^ (n * k)
  have hsc : (2 : ℚ) ^ (D - H) / (2 ^ a : ℚ) ^ k = 1 / (scDen : ℚ) := sc_eq_inv_scDen hH
  have hdenPos : 0 < denN := Nat.pow_pos (Nat.two_pow_pos a)
  have hdenQ : (0 : ℚ) < (denN : ℚ) := by exact_mod_cast hdenPos
  have hS64Pos : 0 < S64 := by rw [S64_eq]; positivity
  have hS64 : (0 : ℚ) < (S64 : ℚ) := by exact_mod_cast hS64Pos
  have htdPos : 0 < t.den * scDen := Nat.mul_pos t.den_pos (Nat.two_pow_pos _)
  rw [foldl_add_nat_eq_sum (fun p : ℕ × ℕ =>
      let e := expLowNat S64 (t.num.toNat * p.2) (t.den * scDen) jE
      (p.1 * S64 * S64 + e - 1) / e),
    Nat.zero_add, List.map_map]
  set s1N := ((List.range 4).map fun w =>
    let e := expLowNat S64 (t.num.toNat * lawY k n w 0) (t.den * scDen) jE
    (lawWt k a n w 0 * S64 * S64 + e - 1) / e).sum
  have hs1 : ((List.range 4).map fun w =>
      (lawWt k a n w 0 : ℚ) /
        expLow (t * (lawY k n w 0 : ℚ) * ((2 : ℚ) ^ (D - H) / (2 ^ a : ℚ) ^ k)) jE 64).sum ≤
      (s1N : ℚ) / (S64 : ℚ) := by
    have hsum : (s1N : ℚ) / (S64 : ℚ) = ((List.range 4).map fun w =>
        (((lawWt k a n w 0 * S64 * S64 +
          expLowNat S64 (t.num.toNat * lawY k n w 0) (t.den * scDen) jE - 1) /
          expLowNat S64 (t.num.toNat * lawY k n w 0) (t.den * scDen) jE : ℕ) : ℚ) / (S64 : ℚ)).sum := by
      simp only [s1N, Nat.cast_list_sum, list_sum_div, List.map_map]; rfl
    rw [hsum]
    apply list_sum_le_list_sum
    intro w _
    set e := expLowNat S64 (t.num.toNat * lawY k n w 0) (t.den * scDen) jE
    have hePos : 0 < e := lt_of_lt_of_le hS64Pos (scale_le_expLowNat S64 _ _ jE)
    have heQ : (0 : ℚ) < (e : ℚ) := by exact_mod_cast hePos
    have hu : t * (lawY k n w 0 : ℚ) * ((2 : ℚ) ^ (D - H) / (2 ^ a : ℚ) ^ k) =
        ((t.num.toNat * lawY k n w 0 : ℕ) : ℚ) / ((t.den * scDen : ℕ) : ℚ) := by
      conv_lhs => rw [hsc, ← rat_nonneg_eq_div ht]
      push_cast; ring
    have hexp : (e : ℚ) / (S64 : ℚ) ≤ expLow (t * (lawY k n w 0 : ℚ) * ((2 : ℚ) ^ (D - H) / (2 ^ a : ℚ) ^ k)) jE 64 := by
      have hle := expLowNat_le_expLow 64 (le_of_eq hu.symm) htdPos jE
      rw [← S64_eq, ← S64_cast] at hle
      exact hle
    have hdiv : (lawWt k a n w 0 : ℚ) /
          expLow (t * (lawY k n w 0 : ℚ) * ((2 : ℚ) ^ (D - H) / (2 ^ a : ℚ) ^ k)) jE 64 ≤
        (lawWt k a n w 0 : ℚ) / ((e : ℚ) / (S64 : ℚ)) :=
      div_le_div_of_nonneg_left (by positivity) (div_pos heQ hS64) hexp
    have hcd := div_le_cdiv_nat (lawWt k a n w 0 * S64 * S64) e hePos
    have hcd' : (lawWt k a n w 0 : ℚ) / ((e : ℚ) / (S64 : ℚ)) ≤
        (((lawWt k a n w 0 * S64 * S64 + e - 1) / e : ℕ) : ℚ) / (S64 : ℚ) := by
      rw [le_div_iff₀ hS64]
      have hl : (lawWt k a n w 0 : ℚ) / ((e : ℚ) / (S64 : ℚ)) * (S64 : ℚ) =
          ((lawWt k a n w 0 * S64 * S64 : ℕ) : ℚ) / (e : ℚ) := by push_cast; field_simp
      rw [hl]
      exact hcd
    exact le_trans hdiv hcd'
  set remN := denN - ((List.range 4).map fun w => lawWt k a n w 0).sum
  have hnum : ((List.range 4).map fun w =>
        (lawWt k a n w 0 : ℚ) /
          expLow (t * (lawY k n w 0 : ℚ) * ((2 : ℚ) ^ (D - H) / (2 ^ a : ℚ) ^ k)) jE 64).sum + (remN : ℚ) ≤
      ((s1N + remN * S64 : ℕ) : ℚ) / (S64 : ℚ) := by
    calc _ ≤ (s1N : ℚ) / (S64 : ℚ) + (remN : ℚ) := add_le_add hs1 le_rfl
      _ = ((s1N + remN * S64 : ℕ) : ℚ) / (S64 : ℚ) := by push_cast; field_simp
  have hdenCast : ((2 ^ a : ℚ) ^ (n * k)) = (denN : ℚ) := by simp [denN]
  rw [hdenCast]
  unfold rup
  rw [← S64_cast]
  apply div_le_div_of_nonneg_right _ (le_of_lt hS64)
  have hmul : (((List.range 4).map fun w =>
        (lawWt k a n w 0 : ℚ) /
          expLow (t * (lawY k n w 0 : ℚ) * ((2 : ℚ) ^ (D - H) / (2 ^ a : ℚ) ^ k)) jE 64).sum + (remN : ℚ)) /
      (denN : ℚ) * (S64 : ℚ) ≤ ((s1N + remN * S64 : ℕ) : ℚ) / (denN : ℚ) := by
    have h1 := div_le_div_of_nonneg_right hnum (le_of_lt hdenQ)
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hS64)
    have h3 : ((s1N + remN * S64 : ℕ) : ℚ) / (S64 : ℚ) / (denN : ℚ) * (S64 : ℚ) =
        ((s1N + remN * S64 : ℕ) : ℚ) / (denN : ℚ) := by field_simp
    rwa [h3] at h2
  have hc := Int.ceil_mono hmul
  have hc2 := cdiv_nat_eq_ceil_div (s1N + remN * S64) denN hdenPos
  have ha : s1N + remN * S64 + (denN - 1) = s1N + remN * S64 + denN - 1 := by omega
  rw [ha] at hc2
  rw [← hc2] at hc
  have hcQ : (⌈_⌉ : ℚ) ≤ (((((s1N + remN * S64 + denN - 1) / denN : ℕ) : ℤ) : ℚ)) := Int.cast_le.mpr hc
  rwa [Int.cast_natCast] at hcQ

theorem quadPosExcess_le_quadPosNat64 {D H k a n sM : ℕ} {t : ℚ}
    {m1N m2N ymN : ℕ} (ht : 0 ≤ t)
    (hm1 : yM1Hi D H k a n ≤ (m1N : ℚ) / (S64 : ℚ))
    (hm2 : yM2Hi D H k a n ≤ (m2N : ℚ) / (S64 : ℚ))
    (hm2nn : 0 ≤ yM2Hi D H k a n)
    (hym : yMMax D H k a n = (ymN : ℚ) / (S64 : ℚ))
    (hlt : t.num.toNat * ymN < t.den * S64 * 2 ^ sM) :
    quadPosExcess D H k a 0 n sM t ≤ (quadPosNat64 m1N m2N ymN sM t.num.toNat t.den : ℚ) / (S64 : ℚ) := by
  unfold quadPosExcess quadPosNat64
  dsimp only [varMax, varM1Hi, varM2Hi, ↓reduceIte]
  by_cases hn0 : n = 0
  · subst hn0; simp only [↓reduceIte]; positivity
  · simp only [hn0, ↓reduceIte]
    by_cases hym0 : ymN = 0
    · -- Impossible for n > 0 since yMMax > 0, actually check ymN = 0 → yMMax = 0 → a2 = 0
      exfalso
      have hpos : (0 : ℚ) < yMMax D H k a n := by
        unfold yMMax
        have hp : (0 : ℚ) < ((n : ℚ) / (2 : ℚ) ^ a) ^ k * (2 : ℚ) ^ (D - H) := by
          have hnQ : (0 : ℚ) < (n : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
          positivity
        exact lt_of_lt_of_le hp (le_rup _ _)
      rw [hym, hym0] at hpos; simp at hpos
    · have hbeq : (ymN == 0) = false := beq_false_of_ne hym0
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hS64Pos : 0 < S64 := by rw [S64_eq]; positivity
      have hS64 : (0 : ℚ) < (S64 : ℚ) := by exact_mod_cast hS64Pos
      have hS128 : (0 : ℚ) < (S128 : ℚ) := by rw [S128_cast]; positivity
      have hS128eq : (S128 : ℚ) = (S64 : ℚ) * (S64 : ℚ) := by rw [S128_cast, S64_cast]; ring
      have htdPos : 0 < t.den * S64 := Nat.mul_pos t.den_pos hS64Pos
      have hymPos : 0 < ymN := Nat.pos_of_ne_zero hym0
      have hymQ : (0 : ℚ) < (ymN : ℚ) := by exact_mod_cast hymPos
      have htu : t * yMMax D H k a n = ((t.num.toNat * ymN : ℕ) : ℚ) / ((t.den * S64 : ℕ) : ℚ) := by
        conv_lhs => rw [hym, ← rat_nonneg_eq_div ht]
        push_cast; ring
      set eN := expUpN S128 S128m1 (t.num.toNat * ymN) (t.den * S64) sM
      have hexp : expUp (t * yMMax D H k a n) sM 128 ≤ (eN : ℚ) / (S128 : ℚ) := by
        have hle := expUp_le_expUpN 128 htdPos (le_of_eq htu) hlt
        rw [← S128m1_eq, ← S128_eq, ← S128_cast] at hle
        exact hle
      have hlin : (t.den * S64 + t.num.toNat * ymN) * S128 ≤ t.den * S64 * eN := by
        have hl := expUpN_ge_linear 128 (t.num.toNat * ymN) (t.den * S64) sM htdPos hlt
        rw [← S128m1_eq, ← S128_eq] at hl
        exact hl
      have hS128Nat : S128 = S64 * S64 := by rfl
      have hge : S128 * t.den + S64 * t.num.toNat * ymN ≤ eN * t.den := by
        have h1 : S64 * (S128 * t.den + S64 * t.num.toNat * ymN) ≤ S64 * (eN * t.den) := by
          calc S64 * (S128 * t.den + S64 * t.num.toNat * ymN)
              = (t.den * S64 + t.num.toNat * ymN) * (S64 * S64) := by rw [hS128Nat]; ring
            _ = (t.den * S64 + t.num.toNat * ymN) * S128 := by rw [← hS128Nat]
            _ ≤ t.den * S64 * eN := hlin
            _ = S64 * (eN * t.den) := by ring
        exact Nat.le_of_mul_le_mul_left h1 hS64Pos
      set numE := eN * t.den - S128 * t.den - S64 * t.num.toNat * ymN
      have hnumEQ : (numE : ℚ) = (eN : ℚ) * (t.den : ℚ) - (S128 : ℚ) * (t.den : ℚ) - (S64 : ℚ) * (t.num.toNat : ℚ) * (ymN : ℚ) := by
        have h1 : S128 * t.den ≤ eN * t.den := by omega
        have h2 : S64 * t.num.toNat * ymN ≤ eN * t.den - S128 * t.den := by omega
        dsimp only [numE]
        rw [Nat.cast_sub h2, Nat.cast_sub h1]
        push_cast; ring
      have ha2 : (expUp (t * yMMax D H k a n) sM 128 - 1 - t * yMMax D H k a n) /
          (yMMax D H k a n * yMMax D H k a n) ≤ (numE : ℚ) / ((t.den * (ymN * ymN) : ℕ) : ℚ) := by
        have h1 : expUp (t * yMMax D H k a n) sM 128 - 1 - t * yMMax D H k a n ≤
            (eN : ℚ) / (S128 : ℚ) - 1 - t * yMMax D H k a n := by linarith
        have h2 : (eN : ℚ) / (S128 : ℚ) - 1 - t * yMMax D H k a n =
            (numE : ℚ) / ((S128 : ℚ) * (t.den : ℚ)) := by
          rw [htu, hnumEQ]
          have hdQ : (0 : ℚ) < (t.den : ℚ) := by exact_mod_cast t.den_pos
          push_cast; rw [hS128eq]; field_simp
        have h3 : ((numE : ℚ) / ((S128 : ℚ) * (t.den : ℚ))) / (yMMax D H k a n * yMMax D H k a n) =
            (numE : ℚ) / ((t.den * (ymN * ymN) : ℕ) : ℚ) := by
          rw [hym]
          have hdQ : (0 : ℚ) < (t.den : ℚ) := by exact_mod_cast t.den_pos
          push_cast; rw [hS128eq]; field_simp
        rw [← h3]
        exact div_le_div_of_nonneg_right (by linarith) (by rw [hym]; positivity)
      have ha2m2 : (expUp (t * yMMax D H k a n) sM 128 - 1 - t * yMMax D H k a n) /
            (yMMax D H k a n * yMMax D H k a n) * yM2Hi D H k a n ≤
          ((numE * m2N : ℕ) : ℚ) / ((t.den * (ymN * ymN) : ℕ) : ℚ) / (S64 : ℚ) := by
        have h1 := mul_le_mul ha2 hm2 hm2nn (by positivity)
        have h2 : (numE : ℚ) / ((t.den * (ymN * ymN) : ℕ) : ℚ) * ((m2N : ℚ) / (S64 : ℚ)) =
            ((numE * m2N : ℕ) : ℚ) / ((t.den * (ymN * ymN) : ℕ) : ℚ) / (S64 : ℚ) := by
          push_cast; ring
        rwa [h2] at h1
      have htm1 : t * yM1Hi D H k a n ≤
          ((t.num.toNat * m1N * (ymN * ymN) : ℕ) : ℚ) / ((t.den * (ymN * ymN) : ℕ) : ℚ) / (S64 : ℚ) := by
        have h1 := mul_le_mul_of_nonneg_left hm1 ht
        have hdQ : (0 : ℚ) < (t.den : ℚ) := by exact_mod_cast t.den_pos
        have h2 : t * ((m1N : ℚ) / (S64 : ℚ)) =
            ((t.num.toNat * m1N * (ymN * ymN) : ℕ) : ℚ) / ((t.den * (ymN * ymN) : ℕ) : ℚ) / (S64 : ℚ) := by
          conv_lhs => rw [← rat_nonneg_eq_div ht]
          push_cast; field_simp
        rwa [h2] at h1
      set den := t.den * (ymN * ymN)
      have hdenPos : 0 < den := Nat.mul_pos t.den_pos (Nat.mul_pos hymPos hymPos)
      set num := t.num.toNat * m1N * (ymN * ymN) + numE * m2N
      have hsum : (t * yM1Hi D H k a n +
          (expUp (t * yMMax D H k a n) sM 128 - 1 - t * yMMax D H k a n) /
            (yMMax D H k a n * yMMax D H k a n) * yM2Hi D H k a n) * (S64 : ℚ) ≤
          (num : ℚ) / (den : ℚ) := by
        have h1 : t * yM1Hi D H k a n +
            (expUp (t * yMMax D H k a n) sM 128 - 1 - t * yMMax D H k a n) /
              (yMMax D H k a n * yMMax D H k a n) * yM2Hi D H k a n ≤
            (num : ℚ) / (den : ℚ) / (S64 : ℚ) := by
          calc _ ≤ ((t.num.toNat * m1N * (ymN * ymN) : ℕ) : ℚ) / (den : ℚ) / (S64 : ℚ) +
                ((numE * m2N : ℕ) : ℚ) / (den : ℚ) / (S64 : ℚ) := add_le_add htm1 ha2m2
            _ = (num : ℚ) / (den : ℚ) / (S64 : ℚ) := by simp only [num]; push_cast; ring
        have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hS64)
        rwa [div_mul_cancel₀ _ (ne_of_gt hS64)] at h2
      unfold rup
      rw [← S64_cast]
      apply div_le_div_of_nonneg_right _ (le_of_lt hS64)
      have hc := Int.ceil_mono hsum
      have hc2 := cdiv_nat_eq_ceil_div num den hdenPos
      have ha : num + (den - 1) = num + den - 1 := by omega
      rw [ha] at hc2
      rw [← hc2] at hc
      have hcQ : (⌈_⌉ : ℚ) ≤ ((((num + den - 1) / den : ℕ) : ℤ) : ℚ) := Int.cast_le.mpr hc
      rwa [Int.cast_natCast] at hcQ

theorem quadNegNat64_le_quadNegDeficit {D H k a n : ℕ} {t : ℚ}
    {m1LoN m2N : ℕ} (ht : 0 ≤ t)
    (hm1 : (m1LoN : ℚ) / (S64 : ℚ) ≤ yM1Lo D H k a n)
    (hm2 : yM2Hi D H k a n ≤ (m2N : ℚ) / (S64 : ℚ))
    (hn : n ≠ 0) :
    (quadNegNat64 m1LoN m2N t.num.toNat t.den : ℚ) / (S64 : ℚ) ≤ quadNegDeficit D H k a 0 n t := by
  unfold quadNegNat64 quadNegDeficit
  dsimp only [varM1Lo, varM2Hi, ↓reduceIte]
  simp only [hn, ↓reduceIte]
  set lhs := 2 * t.num.toNat * t.den * m1LoN
  set rhs := t.num.toNat * t.num.toNat * m2N
  have hS64 : (0 : ℚ) < (S64 : ℚ) := by rw [S64_cast]; positivity
  by_cases hlr : lhs ≤ rhs
  · simp only [hlr, ↓reduceIte, Nat.cast_zero, zero_div]
    split_ifs with hd
    · exact le_rfl
    · unfold rdown
      apply div_nonneg _ (by positivity)
      exact_mod_cast Int.floor_nonneg.mpr (mul_nonneg (le_of_lt (lt_of_not_ge hd)) (by positivity))
  · simp only [hlr, ↓reduceIte]
    have hgt : rhs < lhs := Nat.lt_of_not_ge hlr
    have htd : (0 : ℚ) < (t.den : ℚ) := by exact_mod_cast t.den_pos
    have hdenPos : 0 < 2 * t.den * t.den := by have := t.den_pos; positivity
    have hd_ge : ((lhs - rhs : ℕ) : ℚ) / ((2 * t.den * t.den : ℕ) : ℚ) / (S64 : ℚ) ≤
        t * yM1Lo D H k a n - t * t / 2 * yM2Hi D H k a n := by
      have h1 : t * ((m1LoN : ℚ) / (S64 : ℚ)) ≤ t * yM1Lo D H k a n :=
        mul_le_mul_of_nonneg_left hm1 ht
      have h2 : t * t / 2 * yM2Hi D H k a n ≤ t * t / 2 * ((m2N : ℚ) / (S64 : ℚ)) :=
        mul_le_mul_of_nonneg_left hm2 (by positivity)
      have heq : t * ((m1LoN : ℚ) / (S64 : ℚ)) - t * t / 2 * ((m2N : ℚ) / (S64 : ℚ)) =
          ((lhs - rhs : ℕ) : ℚ) / ((2 * t.den * t.den : ℕ) : ℚ) / (S64 : ℚ) := by
        rw [Nat.cast_sub (le_of_lt hgt)]
        conv_lhs => rw [← rat_nonneg_eq_div ht]
        simp only [lhs, rhs]; push_cast; field_simp
      linarith
    have hd_pos : 0 < t * yM1Lo D H k a n - t * t / 2 * yM2Hi D H k a n := by
      have hpos : (0 : ℚ) < ((lhs - rhs : ℕ) : ℚ) / ((2 * t.den * t.den : ℕ) : ℚ) / (S64 : ℚ) := by
        have hsub : 0 < lhs - rhs := Nat.sub_pos_of_lt hgt
        positivity
      linarith
    have hnd : ¬ (t * yM1Lo D H k a n - t * t / 2 * yM2Hi D H k a n ≤ 0) := not_le.mpr hd_pos
    simp only [hnd, ↓reduceIte]
    unfold rdown
    rw [← S64_cast]
    apply div_le_div_of_nonneg_right _ (le_of_lt hS64)
    have hfl : (((lhs - rhs) / (2 * t.den * t.den) : ℕ) : ℤ) ≤
        ⌊(t * yM1Lo D H k a n - t * t / 2 * yM2Hi D H k a n) * (S64 : ℚ)⌋ := by
      rw [Int.le_floor]
      have h1 := nat_div_le_div (lhs - rhs) (2 * t.den * t.den) hdenPos
      have h2 := mul_le_mul_of_nonneg_right hd_ge (le_of_lt hS64)
      rw [div_mul_cancel₀ _ (ne_of_gt hS64)] at h2
      have h3 := le_trans h1 h2
      rwa [Int.cast_natCast]
    have hflQ : ((((lhs - rhs) / (2 * t.den * t.den) : ℕ) : ℤ) : ℚ) ≤
        (⌊(t * yM1Lo D H k a n - t * t / 2 * yM2Hi D H k a n) * (S64 : ℚ)⌋ : ℚ) :=
      Int.cast_le.mpr hfl
    rwa [Int.cast_natCast] at hflQ

/-! ### Section 2b: Fast Chernoff environment, 5-slot cache with `PowSplit7`, and soundness -/

structure EnvFast where
  pw4 : List (ℕ × ℕ)
  pw5 : List (ℕ × ℕ)
  pwLo4 : List (ℕ × ℕ)
  pwLo5 : List (ℕ × ℕ)
  sm4Mean : ℚ
  sm5Mean : ℚ
  okNonneg : Bool
  deriving DecidableEq

def mkEnvFast (p0 : Precomp0) (env : PoisEnvCert) : EnvFast :=
  let toPair (q : ℚ) : ℕ × ℕ := (q.num.toNat, q.den)
  let ok4 := decide (0 < env.pSm3Lo) && ((List.range 4).all fun n => decide (0 ≤ env.pW.getD n 0))
  let ok5 := decide (0 < env.pSmLo) && ((List.range 5).all fun n => decide (0 ≤ env.pW.getD n 0))
  let okL4 := decide (0 < env.pSm3Hi) && ((List.range 4).all fun n => decide (0 ≤ env.pWLo.getD n 0))
  let okL5 := decide (0 < env.pSmHi) && ((List.range 5).all fun n => decide (0 ≤ env.pWLo.getD n 0))
  let pw4 := (List.range 4).map fun n => toPair (env.pW.getD n 0 / env.pSm3Lo)
  let pw5 := (List.range 5).map fun n => toPair (env.pW.getD n 0 / env.pSmLo)
  let pwLo4 := (List.range 4).map fun n => toPair (env.pWLo.getD n 0 / env.pSm3Hi)
  let pwLo5 := (List.range 5).map fun n => toPair (env.pWLo.getD n 0 / env.pSmHi)
  let sm4 := ((List.range 4).map fun n => (env.pW.getD n 0 / env.pSm3Lo) * ((p0.m1Hi.getD n 0 : ℚ) / (S64 : ℚ))).sum
  let sm5 := ((List.range 5).map fun n => (env.pW.getD n 0 / env.pSmLo) * ((p0.m1Hi.getD n 0 : ℚ) / (S64 : ℚ))).sum
  ⟨pw4, pw5, pwLo4, pwLo5, sm4, sm5, ok4 && ok5 && okL4 && okL5⟩

def smExNatOk (p0 : Precomp0) (pws : List (ℕ × ℕ)) (sM tn td : ℕ) (mSm : ℚ) : Bool :=
  let rec go (n : ℕ) : List (ℕ × ℕ) → ℕ → ℕ
    | [], acc => acc
    | (pn, pd) :: rest, acc =>
        if n == 0 then go 1 rest acc
        else
          let qN := quadPosNat64 (p0.m1Hi.getD n 0) (p0.m2Hi.getD n 0) (p0.mMax.getD n 0) sM tn td
          go (n + 1) rest (acc + (pn * qN * S64 + pd - 1) / pd)
  let s128 := go 0 pws 0
  decide ((S128 + s128) * mSm.den ≤ mSm.num.toNat * S128)

def smDefNatOk (p0 : Precomp0) (pwLos : List (ℕ × ℕ)) (tn td : ℕ) (mSm : ℚ) : Bool :=
  let rec go (n : ℕ) : List (ℕ × ℕ) → ℕ → ℕ
    | [], acc => acc
    | (pn, pd) :: rest, acc =>
        if n == 0 then go 1 rest acc
        else
          let qN := quadNegNat64 (p0.m1Lo.getD n 0) (p0.m2Hi.getD n 0) tn td
          go (n + 1) rest (acc + (pn * qN * S64) / pd)
  let s128 := go 0 pwLos 0
  decide (S128 * mSm.den ≤ mSm.num.toNat * S128 + s128 * mSm.den)

def cellMeanHiFast (p0 : Precomp0) (b : ℕ) (isCap5 : Bool) (ef : EnvFast) (c : UCell) : ℚ :=
  let sm := if c.1.isSome then ef.sm4Mean else ef.sm5Mean
  let m6 := if isCap5 then p0.mMax.getD 5 0 else p0.m1Hi.getD 6 0
  let m7 := if isCap5 then p0.mMax.getD 5 0 else p0.m1Hi.getD 7 0
  let m8 := if isCap5 then p0.mMax.getD 5 0 else p0.m1Hi.getD 8 0
  ((n4OfQ c * p0.m1Hi.getD 4 0 + c.2.1 * p0.m1Hi.getD 5 0 +
    c.2.2.1 * m6 + c.2.2.2.1 * m7 + c.2.2.2.2 * m8 : ℕ) : ℚ) / (S64 : ℚ) +
    ((2 ^ b - cellSumQ c : ℕ) : ℚ) * sm

structure SlotCache where
  mode : ℕ
  isCap5 : Bool
  isSplit4 : Bool
  need4 : Bool
  need5 : Bool
  need6 : Bool
  need7 : Bool
  need8 : Bool
  t : ℚ
  sM : ℕ
  jE : ℕ
  mSm : ℚ
  m4 : ℚ
  m6 : ℚ
  m7 : ℚ
  m8 : ℚ
  m9 : ℚ
  thr : ℚ
  expVal : ℕ
  mSmSplit : PowSplit7
  m4N : ℕ

def matchSlot (e : SlotCache) (mode : ℕ) (isCap5 isSplit4 n4 n5 n6 n7 n8 : Bool)
    (ch : ChernoffLeaf) (thr : ℚ) : Bool :=
  e.mode == mode && e.isCap5 == isCap5 && e.isSplit4 == isSplit4 &&
  e.need4 == n4 && e.need5 == n5 && e.need6 == n6 && e.need7 == n7 && e.need8 == n8 &&
  e.sM == ch.sM && e.jE == ch.jE &&
  e.t == ch.t && e.thr == thr && e.mSm == ch.mSm &&
  (!n4 || e.m4 == ch.m4) && (!n5 || e.m6 == ch.m6) && (!n6 || e.m7 == ch.m7) &&
  (!n7 || e.m8 == ch.m8) && (!n8 || e.m9 == ch.m9)

def mulUpN (a b : ℕ × ℕ) : ℕ × ℕ := (a.1 * b.1, a.2 * b.2)
def powPair (q : ℚ) (e : ℕ) : ℕ × ℕ := (q.num.toNat ^ e, q.den ^ e)

def mgfProdPair (b : ℕ) (c : UCell) (e : SlotCache) (ch : ChernoffLeaf) : ℕ × ℕ :=
  let n4 := n4OfQ c
  let eSm := 2 ^ b - cellSumQ c
  let pSm := if 128 ≤ eSm then evalPowSplit7 e.mSmSplit eSm else powUpN64 e.mSmSplit.m0 eSm
  let acc0 : ℕ × ℕ := (pSm, S64)
  let acc1 := if n4 == 0 then acc0 else (acc0.1 * powUpN64 e.m4N n4, acc0.2 * S64)
  let acc2 := if c.2.1 == 0 then acc1 else mulUpN acc1 (powPair ch.m6 c.2.1)
  let acc3 := if c.2.2.1 == 0 then acc2 else mulUpN acc2 (powPair ch.m7 c.2.2.1)
  let acc4 := if c.2.2.2.1 == 0 then acc3 else mulUpN acc3 (powPair ch.m8 c.2.2.2.1)
  if c.2.2.2.2 == 0 then acc4 else mulUpN acc4 (powPair ch.m9 c.2.2.2.2)

def checkTail1 (b : ℕ) (c : UCell) (isHinge : Bool) (e : SlotCache) (ch : ChernoffLeaf) : Bool :=
  let (mpN, mpD) := mgfProdPair b c e ch
  if isHinge then
    decide (mpN * ch.val.den * ch.t.den * S64 ≤ ch.val.num.toNat * ch.t.num.toNat * e.expVal * mpD)
  else
    decide (mpN * ch.val.den * S64 ≤ ch.val.num.toNat * e.expVal * mpD)

def checkTail2 (p0 : Precomp0) (b : ℕ) (isCap5 : Bool) (ef : EnvFast)
    (c : UCell) (thr : ℚ) (e : SlotCache) (ch : ChernoffLeaf) : Bool :=
  let (mpN, mpD) := mgfProdPair b c e ch
  let meanHi := cellMeanHiFast p0 b isCap5 ef c
  decide (0 ≤ ch.negVal) &&
  decide (e.expVal * mpN * ch.negVal.den * ch.t.den * 10000000000 ≤
    ch.negVal.num.toNat * ch.t.num.toNat * 27182818283 * S64 * mpD) &&
  decide ((if meanHi ≤ thr then 0 else meanHi - thr) + ch.negVal ≤ ch.val)

def buildSlot1 (p0 : Precomp0) (b : ℕ) (isCap5 isSplit4 need4 need5 need6 need7 need8 : Bool)
    (ef : EnvFast) (thr : ℚ) (isHinge : Bool) (ch : ChernoffLeaf) : Option SlotCache :=
  let tn := ch.t.num.toNat; let td := ch.t.den; let sh := 2 ^ ch.sM
  let cl4 := p0.cl.getD 0 ⟨[], 0, 0, 1, [], 0, 0⟩
  let cl5 := p0.cl.getD 1 ⟨[], 0, 0, 1, [], 0, 0⟩
  let cl6 := p0.cl.getD 2 ⟨[], 0, 0, 1, [], 0, 0⟩
  let cl7 := p0.cl.getD 3 ⟨[], 0, 0, 1, [], 0, 0⟩
  let cl8 := p0.cl.getD 4 ⟨[], 0, 0, 1, [], 0, 0⟩
  let lim := td * S64 * sh; let limCL := td * p0.scDen * sh
  let okArgs := decide (0 < ch.t) && decide (0 ≤ thr) &&
    decide (tn * p0.mMax.getD 1 0 < lim) && decide (tn * p0.mMax.getD 2 0 < lim) &&
    decide (tn * p0.mMax.getD 3 0 < lim) && decide (tn * p0.mMax.getD 4 0 < lim) &&
    (!need4 || decide (tn * cl4.y0 < limCL)) && (!need5 || decide (tn * cl5.y0 < limCL)) &&
    (if isCap5 then ((!need6 && !need7 && !need8) || decide (tn * p0.mMax.getD 5 0 < lim))
     else (!need6 || decide (tn * cl6.y0 < limCL)) && (!need7 || decide (tn * cl7.y0 < limCL)) &&
          (!need8 || decide (tn * cl8.y0 < limCL)))
  if !okArgs then none
  else
    let pws := if isSplit4 then ef.pw4 else ef.pw5
    let okSm := decide (0 ≤ ch.mSm) && smExNatOk p0 pws ch.sM tn td ch.mSm
    let ok4 := !need4 || (decide (0 ≤ ch.m4) && decide (clPosN p0.scDen cl4 ch.sM tn td * ch.m4.den ≤ ch.m4.num.toNat * S64))
    let ok5 := !need5 || (decide (0 ≤ ch.m6) && decide (clPosN p0.scDen cl5 ch.sM tn td * ch.m6.den ≤ ch.m6.num.toNat * S64))
    let ok678 := if isCap5 then
        let bCap := expUpN S64 S64m1 (tn * p0.mMax.getD 5 0) (td * S64) ch.sM
        (!need6 || (decide (0 ≤ ch.m7) && decide (bCap * ch.m7.den ≤ ch.m7.num.toNat * S64))) &&
        (!need7 || (decide (0 ≤ ch.m8) && decide (bCap * ch.m8.den ≤ ch.m8.num.toNat * S64))) &&
        (!need8 || (decide (0 ≤ ch.m9) && decide (bCap * ch.m9.den ≤ ch.m9.num.toNat * S64)))
      else
        (!need6 || (decide (0 ≤ ch.m7) && decide (clPosN p0.scDen cl6 ch.sM tn td * ch.m7.den ≤ ch.m7.num.toNat * S64))) &&
        (!need7 || (decide (0 ≤ ch.m8) && decide (clPosN p0.scDen cl7 ch.sM tn td * ch.m8.den ≤ ch.m8.num.toNat * S64))) &&
        (!need8 || (decide (0 ≤ ch.m9) && decide (clPosN p0.scDen cl8 ch.sM tn td * ch.m9.den ≤ ch.m9.num.toNat * S64)))
    if !(okSm && ok4 && ok5 && ok678) then none
    else
      let thrN := thr.num.toNat; let thrD := thr.den
      let argN := if isHinge then tn * thrN + td * thrD else tn * thrN
      let argN64 := (argN * S64) / (td * thrD)
      let expDen := expLowNat S64 argN64 S64 ch.jE
      let mSmN := qToN64Up ch.mSm
      some ⟨1, isCap5, isSplit4, need4, need5, need6, need7, need8,
        ch.t, ch.sM, ch.jE, ch.mSm, ch.m4, ch.m6, ch.m7, ch.m8, ch.m9, thr,
        expDen, mkPowSplit7 mSmN ((2 ^ b - 1) / 128), if need4 then qToN64Up ch.m4 else 0⟩

def buildSlot2 (p0 : Precomp0) (b : ℕ) (isCap5 isSplit4 need4 need5 need6 need7 need8 : Bool)
    (ef : EnvFast) (thr : ℚ) (ch : ChernoffLeaf) : Option SlotCache :=
  let tn := ch.t.num.toNat; let td := ch.t.den
  let thrN := thr.num.toNat; let thrD := thr.den
  let cl4 := p0.cl.getD 0 ⟨[], 0, 0, 1, [], 0, 0⟩
  let cl5 := p0.cl.getD 1 ⟨[], 0, 0, 1, [], 0, 0⟩
  let cl6 := p0.cl.getD 2 ⟨[], 0, 0, 1, [], 0, 0⟩
  let cl7 := p0.cl.getD 3 ⟨[], 0, 0, 1, [], 0, 0⟩
  let cl8 := p0.cl.getD 4 ⟨[], 0, 0, 1, [], 0, 0⟩
  if !(decide (0 < ch.t) && decide (0 ≤ thr) && decide (tn * thrN < td * thrD * 2 ^ ch.sM)) then none
  else
    let pwLos := if isSplit4 then ef.pwLo4 else ef.pwLo5
    let okSm := decide (0 ≤ ch.mSm) && smDefNatOk p0 pwLos tn td ch.mSm
    let ok4 := !need4 || (decide (0 ≤ ch.m4) && decide (clNegN p0.scDen cl4 ch.jE tn td * ch.m4.den ≤ ch.m4.num.toNat * S64))
    let ok5 := !need5 || (decide (0 ≤ ch.m6) && decide (clNegN p0.scDen cl5 ch.jE tn td * ch.m6.den ≤ ch.m6.num.toNat * S64))
    let ok678 := if isCap5 then
        (!need6 || decide (1 ≤ ch.m7)) && (!need7 || decide (1 ≤ ch.m8)) && (!need8 || decide (1 ≤ ch.m9))
      else
        (!need6 || (decide (0 ≤ ch.m7) && decide (clNegN p0.scDen cl6 ch.jE tn td * ch.m7.den ≤ ch.m7.num.toNat * S64))) &&
        (!need7 || (decide (0 ≤ ch.m8) && decide (clNegN p0.scDen cl7 ch.jE tn td * ch.m8.den ≤ ch.m8.num.toNat * S64))) &&
        (!need8 || (decide (0 ≤ ch.m9) && decide (clNegN p0.scDen cl8 ch.jE tn td * ch.m9.den ≤ ch.m9.num.toNat * S64)))
    if !(okSm && ok4 && ok5 && ok678) then none
    else
      let expU := expUpN S64 S64m1 (tn * thrN) (td * thrD) ch.sM
      let mSmN := qToN64Up ch.mSm
      some ⟨2, isCap5, isSplit4, need4, need5, need6, need7, need8,
        ch.t, ch.sM, ch.jE, ch.mSm, ch.m4, ch.m6, ch.m7, ch.m8, ch.m9, thr,
        expU, mkPowSplit7 mSmN ((2 ^ b - 1) / 128), if need4 then qToN64Up ch.m4 else 0⟩

def findSlot (mode : ℕ) (isCap5 isSplit4 n4 n5 n6 n7 n8 : Bool)
    (ch : ChernoffLeaf) (thr : ℚ) : List SlotCache → Option SlotCache
  | [] => none
  | e :: rest =>
      if matchSlot e mode isCap5 isSplit4 n4 n5 n6 n7 n8 ch thr then some e
      else findSlot mode isCap5 isSplit4 n4 n5 n6 n7 n8 ch thr rest

def insertSlot4 (e : SlotCache) : List SlotCache → List SlotCache
  | [a, b, c, _] => [e, a, b, c]
  | xs => e :: xs

def checkLeafSlotList (D H b k a : ℕ) (p0 : Precomp0) (isCap5 : Bool) (env : PoisEnvCert) (ef : EnvFast)
    (c : UCell) (thr : ℚ) (isHinge : Bool) (ch : ChernoffLeaf) (slots : List SlotCache) :
    Bool × List SlotCache :=
  if !(decide (0 ≤ ch.val)) then (false, slots)
  else if ch.mode == 0 then
    if isHinge then (decide (cellMeanHiFast p0 b isCap5 ef c ≤ ch.val), slots)
    else (decide (1 ≤ ch.val), slots)
  else if ch.mode == 1 then
    let n4 := n4OfQ c
    let need4 := n4 != 0
    let need5 := c.2.1 != 0
    let need6 := c.2.2.1 != 0
    let need7 := c.2.2.2.1 != 0
    let need8 := c.2.2.2.2 != 0
    let isSplit4 := c.1.isSome
    match findSlot 1 isCap5 isSplit4 need4 need5 need6 need7 need8 ch thr slots with
    | some e => (checkTail1 b c isHinge e ch, slots)
    | none =>
      match buildSlot1 p0 b isCap5 isSplit4 need4 need5 need6 need7 need8 ef thr isHinge ch with
      | none => (false, slots)
      | some e => (checkTail1 b c isHinge e ch, insertSlot4 e slots)
  else if ch.mode == 2 && isHinge then
    let n4 := n4OfQ c
    let need4 := n4 != 0
    let need5 := c.2.1 != 0
    let need6 := c.2.2.1 != 0
    let need7 := c.2.2.2.1 != 0
    let need8 := c.2.2.2.2 != 0
    let isSplit4 := c.1.isSome
    match findSlot 2 isCap5 isSplit4 need4 need5 need6 need7 need8 ch thr slots with
    | some e => (checkTail2 p0 b isCap5 ef c thr e ch, slots)
    | none =>
      match buildSlot2 p0 b isCap5 isSplit4 need4 need5 need6 need7 need8 ef thr ch with
      | none => (false, slots)
      | some e => (checkTail2 p0 b isCap5 ef c thr e ch, insertSlot4 e slots)
  else
    (checkChernoffLeaf D H b k a 0 isCap5 env c thr isHinge ch, slots)

def checkLeafSlot (D H b k a : ℕ) (p0 : Precomp0) (isCap5 : Bool) (env : PoisEnvCert) (ef : EnvFast)
    (c : UCell) (thr : ℚ) (isHinge : Bool) (ch : ChernoffLeaf) (slot : Option SlotCache) :
    Bool × Option SlotCache :=
  if !(decide (0 ≤ ch.val)) then (false, slot)
  else if ch.mode == 0 then
    if isHinge then (decide (cellMeanHiFast p0 b isCap5 ef c ≤ ch.val), slot)
    else (decide (1 ≤ ch.val), slot)
  else if ch.mode == 1 then
    let n4 := n4OfQ c
    let need4 := n4 != 0
    let need5 := c.2.1 != 0
    let need6 := c.2.2.1 != 0
    let need7 := c.2.2.2.1 != 0
    let need8 := c.2.2.2.2 != 0
    let isSplit4 := c.1.isSome
    let hit := match slot with
      | some e => if matchSlot e 1 isCap5 isSplit4 need4 need5 need6 need7 need8 ch thr then some e else none
      | none => none
    match hit with
    | some e => (checkTail1 b c isHinge e ch, slot)
    | none =>
      match buildSlot1 p0 b isCap5 isSplit4 need4 need5 need6 need7 need8 ef thr isHinge ch with
      | none => (false, slot)
      | some e => (checkTail1 b c isHinge e ch, some e)
  else if ch.mode == 2 && isHinge then
    let n4 := n4OfQ c
    let need4 := n4 != 0
    let need5 := c.2.1 != 0
    let need6 := c.2.2.1 != 0
    let need7 := c.2.2.2.1 != 0
    let need8 := c.2.2.2.2 != 0
    let isSplit4 := c.1.isSome
    let hit := match slot with
      | some e => if matchSlot e 2 isCap5 isSplit4 need4 need5 need6 need7 need8 ch thr then some e else none
      | none => none
    match hit with
    | some e => (checkTail2 p0 b isCap5 ef c thr e ch, slot)
    | none =>
      match buildSlot2 p0 b isCap5 isSplit4 need4 need5 need6 need7 need8 ef thr ch with
      | none => (false, slot)
      | some e => (checkTail2 p0 b isCap5 ef c thr e ch, some e)
  else
    (checkChernoffLeaf D H b k a 0 isCap5 env c thr isHinge ch, slot)

structure Cache5 where
  leaf : List SlotCache
  b0 : Option SlotCache
  b1 : Option SlotCache
  b2 : Option SlotCache
  b3 : Option SlotCache

def checkBucketFast5 (D H b k a : ℕ) (p0 : Precomp0) (env : PoisEnvCert) (ef : EnvFast)
    (c0 : UCell) (thr : ℚ) (isHinge : Bool) (leW : Bool) (yw thrW : ℚ)
    (sw : ChernoffLeaf) (sl : Option SlotCache) : Bool × Option SlotCache :=
  if !(decide (0 ≤ sw.val)) then (false, sl)
  else if leW then
    if isHinge then (decide ((yw - thr) + cellMeanHiFast p0 b false ef c0 ≤ sw.val), sl)
    else (decide (1 ≤ sw.val), sl)
  else checkLeafSlot D H b k a p0 false env ef c0 thrW isHinge sw sl

def checkCertFast5 (D H b k a : ℕ) (p0 : Precomp0) (isCap5 : Bool) (env : PoisEnvCert) (ef : EnvFast)
    (thr : ℚ) (le0 le1 le2 le3 : Bool) (y0 y1 y2 y3 thr0 thr1 thr2 thr3 : ℚ)
    (isHinge : Bool) (c : UCell) (cc : ChernoffCert) (ca : Cache5) : Bool × Cache5 :=
  match cc with
  | .leaf ch =>
      let (ok, sl) := checkLeafSlotList D H b k a p0 isCap5 env ef c thr isHinge ch ca.leaf
      (ok, { ca with leaf := sl })
  | .split5 s0 s1 s2 s3 val =>
      if !(decide (c.2.1 = 1) && decide (c.2.2.1 = 0) && decide (c.2.2.2.1 = 0) && decide (c.2.2.2.2 = 0) &&
           decide (0 ≤ thr) && decide (0 ≤ val)) then (false, ca)
      else
        let c0 : UCell := (c.1, 0, 0, 0, 0)
        let (ok0, b0) := checkBucketFast5 D H b k a p0 env ef c0 thr isHinge le0 y0 thr0 s0 ca.b0
        if !ok0 then (false, { ca with b0 := b0 }) else
        let (ok1, b1) := checkBucketFast5 D H b k a p0 env ef c0 thr isHinge le1 y1 thr1 s1 ca.b1
        if !ok1 then (false, { ca with b0 := b0, b1 := b1 }) else
        let (ok2, b2) := checkBucketFast5 D H b k a p0 env ef c0 thr isHinge le2 y2 thr2 s2 ca.b2
        if !ok2 then (false, { ca with b0 := b0, b1 := b1, b2 := b2 }) else
        let (ok3, b3) := checkBucketFast5 D H b k a p0 env ef c0 thr isHinge le3 y3 thr3 s3 ca.b3
        if !ok3 then (false, { ca with b0 := b0, b1 := b1, b2 := b2, b3 := b3 }) else
        let d0 := s0.val.den; let d1 := s1.val.den; let d2 := s2.val.den; let d3 := s3.val.den
        let sumN := p0.w5_0 * s0.val.num.toNat * (d1 * d2 * d3) +
                    p0.w5_1 * s1.val.num.toNat * (d0 * d2 * d3) +
                    p0.w5_2 * s2.val.num.toNat * (d0 * d1 * d3) +
                    p0.w5_3 * s3.val.num.toNat * (d0 * d1 * d2)
        let okSum := decide (sumN * val.den ≤ val.num.toNat * (p0.den5 * (d0 * d1 * d2 * d3)))
        (okSum, { ca with b0 := b0, b1 := b1, b2 := b2, b3 := b3 })

def checkTableFast5Go (D H b k a : ℕ) (p0 : Precomp0) (isCap5 : Bool) (env : PoisEnvCert) (ef : EnvFast)
    (thr : ℚ) (isHinge : Bool) (le0 le1 le2 le3 : Bool) (y0 y1 y2 y3 thr0 thr1 thr2 thr3 : ℚ) :
    List UCell → List ChernoffCert → Cache5 → Bool
  | [], [], _ => true
  | c :: cs, cc :: ccs, ca =>
      let (ok, ca2) := checkCertFast5 D H b k a p0 isCap5 env ef thr
        le0 le1 le2 le3 y0 y1 y2 y3 thr0 thr1 thr2 thr3 isHinge c cc ca
      ok && checkTableFast5Go D H b k a p0 isCap5 env ef thr isHinge
        le0 le1 le2 le3 y0 y1 y2 y3 thr0 thr1 thr2 thr3 cs ccs ca2
  | _, _, _ => false

def checkTableFast5 (D H b k a : ℕ) (p0 : Precomp0) (isCap5 : Bool) (env : PoisEnvCert)
    (tab : HingeTableCert) (isHinge : Bool) : Bool :=
  let ef := mkEnvFast p0 env
  if !(ef.okNonneg && decide (0 ≤ tab.thr) && decide (tab.certs.length = env.cells.length)) then false
  else
    let y0 : ℚ := (p0.y5_0_nat : ℚ) / (p0.scDen : ℚ)
    let y1 : ℚ := (p0.y5_1_nat : ℚ) / (p0.scDen : ℚ)
    let y2 : ℚ := (p0.y5_2_nat : ℚ) / (p0.scDen : ℚ)
    let y3 : ℚ := (p0.y5_3_nat : ℚ) / (p0.scDen : ℚ)
    let le0 := decide (tab.thr ≤ y0); let thr0 := tab.thr - y0
    let le1 := decide (tab.thr ≤ y1); let thr1 := tab.thr - y1
    let le2 := decide (tab.thr ≤ y2); let thr2 := tab.thr - y2
    let le3 := decide (tab.thr ≤ y3); let thr3 := tab.thr - y3
    checkTableFast5Go D H b k a p0 isCap5 env ef tab.thr isHinge
      le0 le1 le2 le3 y0 y1 y2 y3 thr0 thr1 thr2 thr3 env.cells tab.certs ⟨[], none, none, none, none⟩

def checkDeltaCandsFast5 (D H b k a : ℕ) (p0 : Precomp0) (envD : PoisEnvCert)
    (dcs : List DeltaCandCert) : Bool :=
  let ef := mkEnvFast p0 envD
  if !ef.okNonneg then false
  else
    let y0 : ℚ := (p0.y5_0_nat : ℚ) / (p0.scDen : ℚ)
    let y1 : ℚ := (p0.y5_1_nat : ℚ) / (p0.scDen : ℚ)
    let y2 : ℚ := (p0.y5_2_nat : ℚ) / (p0.scDen : ℚ)
    let y3 : ℚ := (p0.y5_3_nat : ℚ) / (p0.scDen : ℚ)
    let cellTree := BinTree.ofList envD.cells
    let nCells := envD.cells.length
    let rec go : List DeltaCandCert → Cache5 → Bool
      | [], _ => true
      | dc :: rest, ca =>
          let okHdr :=
            decide (dc.cellIdx < nCells) &&
            decide (1 / (2 : ℚ) ^ 100 ≤ dc.rEff) &&
            decide (dc.rEff ≤ 1) &&
            decide (((k + 1 : ℕ) : ℚ) * (2 - dc.rEff) ≤ 1561 * dc.rEff) &&
            decide (((k + 1 : ℕ) : ℚ) * 2 ≤ (2 : ℚ) ^ D) &&
            decide (1561 * dc.rEff ≤ (2 : ℚ) ^ D)
          if !okHdr then false
          else
            let c := cellTree.getD dc.cellIdx defUCell
            let thr := 2 - dc.rEff
            let (ok, ca2) := checkCertFast5 D H b k a p0 false envD ef thr
              (decide (thr ≤ y0)) (decide (thr ≤ y1)) (decide (thr ≤ y2)) (decide (thr ≤ y3))
              y0 y1 y2 y3 (thr - y0) (thr - y1) (thr - y2) (thr - y3) false c dc.pCut ca
            ok && go rest ca2
    go dcs ⟨[], none, none, none, none⟩

def checkTableFast6 (D H b k a : ℕ) (p0 : Precomp0) (isCap5 : Bool) (env : PoisEnvCert)
    (ef : EnvFast) (tab : HingeTableCert) (isHinge : Bool) : Bool :=
  if !(ef.okNonneg && decide (0 ≤ tab.thr) && decide (tab.certs.length = env.cells.length)) then false
  else
    let y0 : ℚ := (p0.y5_0_nat : ℚ) / (p0.scDen : ℚ)
    let y1 : ℚ := (p0.y5_1_nat : ℚ) / (p0.scDen : ℚ)
    let y2 : ℚ := (p0.y5_2_nat : ℚ) / (p0.scDen : ℚ)
    let y3 : ℚ := (p0.y5_3_nat : ℚ) / (p0.scDen : ℚ)
    let le0 := decide (tab.thr ≤ y0); let thr0 := tab.thr - y0
    let le1 := decide (tab.thr ≤ y1); let thr1 := tab.thr - y1
    let le2 := decide (tab.thr ≤ y2); let thr2 := tab.thr - y2
    let le3 := decide (tab.thr ≤ y3); let thr3 := tab.thr - y3
    checkTableFast5Go D H b k a p0 isCap5 env ef tab.thr isHinge
      le0 le1 le2 le3 y0 y1 y2 y3 thr0 thr1 thr2 thr3 env.cells tab.certs ⟨[], none, none, none, none⟩

def checkDeltaCandsFast6 (D H b k a : ℕ) (p0 : Precomp0) (envD : PoisEnvCert)
    (ef : EnvFast) (dcs : List DeltaCandCert) : Bool :=
  if !ef.okNonneg then false
  else
    let y0 : ℚ := (p0.y5_0_nat : ℚ) / (p0.scDen : ℚ)
    let y1 : ℚ := (p0.y5_1_nat : ℚ) / (p0.scDen : ℚ)
    let y2 : ℚ := (p0.y5_2_nat : ℚ) / (p0.scDen : ℚ)
    let y3 : ℚ := (p0.y5_3_nat : ℚ) / (p0.scDen : ℚ)
    let cellTree := BinTree.ofList envD.cells
    let nCells := envD.cells.length
    checkDeltaCandsFast5.go D H b k a p0 envD ef y0 y1 y2 y3 cellTree nCells dcs ⟨[], none, none, none, none⟩

/-! ### Section 2c: Soundness of fast Chernoff checkers -/

private theorem p1HiQ_nonneg (a n : ℕ) : 0 ≤ p1HiQ a n := by unfold p1HiQ; positivity
private theorem p2HiQ_nonneg (a n : ℕ) : 0 ≤ p2HiQ a n := by unfold p2HiQ; positivity
private theorem p1LoQ_nonneg (a n : ℕ) : 0 ≤ p1LoQ a n := by unfold p1LoQ; positivity

private theorem yM1Hi_nonneg (D H k a n : ℕ) : 0 ≤ yM1Hi D H k a n :=
  le_trans (mul_nonneg (pow_nonneg (p1HiQ_nonneg a n) k) (by positivity)) (le_rup _ _)

private theorem yM2Hi_nonneg (D H k a n : ℕ) : 0 ≤ yM2Hi D H k a n :=
  le_trans (mul_nonneg (pow_nonneg (p2HiQ_nonneg a n) k) (by positivity)) (le_rup _ _)

private theorem yMMax_nonneg (D H k a n : ℕ) : 0 ≤ yMMax D H k a n :=
  le_trans (mul_nonneg (pow_nonneg (by positivity) k) (by positivity)) (le_rup _ _)

private theorem mkPrecomp0_m1Hi_eq (D H k a n : ℕ) (hn : n < 9) :
    ((mkPrecomp0 D H k a).m1Hi.getD n 0 : ℚ) / (S64 : ℚ) = yM1Hi D H k a n := by
  have hget : (mkPrecomp0 D H k a).m1Hi.getD n 0 = qToN64Up (yM1Hi D H k a n) := by
    unfold mkPrecomp0
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hn, Option.map_some,
      Option.getD_some]
  rw [hget]
  exact (rup64_eq_qToN64Up (mul_nonneg (pow_nonneg (p1HiQ_nonneg a n) k) (by positivity))).symm

private theorem mkPrecomp0_m1Lo_eq (D H k a n : ℕ) (hn : n < 9) :
    ((mkPrecomp0 D H k a).m1Lo.getD n 0 : ℚ) / (S64 : ℚ) = yM1Lo D H k a n := by
  have hget : (mkPrecomp0 D H k a).m1Lo.getD n 0 = qToN64Lo (yM1Lo D H k a n) := by
    unfold mkPrecomp0
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hn, Option.map_some,
      Option.getD_some]
  rw [hget]
  exact (rdown64_eq_qToN64Lo (mul_nonneg (pow_nonneg (p1LoQ_nonneg a n) k) (by positivity))).symm

private theorem mkPrecomp0_m2Hi_eq (D H k a n : ℕ) (hn : n < 9) :
    ((mkPrecomp0 D H k a).m2Hi.getD n 0 : ℚ) / (S64 : ℚ) = yM2Hi D H k a n := by
  have hget : (mkPrecomp0 D H k a).m2Hi.getD n 0 = qToN64Up (yM2Hi D H k a n) := by
    unfold mkPrecomp0
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hn, Option.map_some,
      Option.getD_some]
  rw [hget]
  exact (rup64_eq_qToN64Up (mul_nonneg (pow_nonneg (p2HiQ_nonneg a n) k) (by positivity))).symm

private theorem mkPrecomp0_mMax_eq (D H k a n : ℕ) (hn : n < 9) :
    ((mkPrecomp0 D H k a).mMax.getD n 0 : ℚ) / (S64 : ℚ) = yMMax D H k a n := by
  have hget : (mkPrecomp0 D H k a).mMax.getD n 0 = qToN64Up (yMMax D H k a n) := by
    unfold mkPrecomp0
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hn, Option.map_some,
      Option.getD_some]
  rw [hget]
  exact (rup64_eq_qToN64Up (mul_nonneg (pow_nonneg (by positivity) k) (by positivity))).symm

private theorem cellMeanHiFast_eq {D H b k a : ℕ} {env : PoisEnvCert} (isCap5 : Bool) (c : UCell) :
    cellMeanHiFast (mkPrecomp0 D H k a) b isCap5 (mkEnvFast (mkPrecomp0 D H k a) env) c =
      cellMeanHiCap5 D H b k a 0 isCap5 env c := by
  unfold cellMeanHiFast cellMeanHiCap5 mkEnvFast
  dsimp only [decide_true, Bool.and_true, varM1Hi, ↓reduceIte]
  have hm4 := mkPrecomp0_m1Hi_eq D H k a 4 (by omega)
  have hm5 := mkPrecomp0_m1Hi_eq D H k a 5 (by omega)
  have hm6 := mkPrecomp0_m1Hi_eq D H k a 6 (by omega)
  have hm7 := mkPrecomp0_m1Hi_eq D H k a 7 (by omega)
  have hm8 := mkPrecomp0_m1Hi_eq D H k a 8 (by omega)
  have hmx5 := mkPrecomp0_mMax_eq D H k a 5 (by omega)
  have hsm : (if c.1.isSome then
      ((List.range 4).map fun n => (env.pW.getD n 0 / env.pSm3Lo) * (((mkPrecomp0 D H k a).m1Hi.getD n 0 : ℚ) / (S64 : ℚ))).sum
    else
      ((List.range 5).map fun n => (env.pW.getD n 0 / env.pSmLo) * (((mkPrecomp0 D H k a).m1Hi.getD n 0 : ℚ) / (S64 : ℚ))).sum) =
    ((List.range (smCutQ c)).map fun n => (env.pW.getD n 0 / envPSmLo env c) * yM1Hi D H k a n).sum := by
    unfold smCutQ envPSmLo
    cases c.1.isSome <;> simp only [↓reduceIte, Bool.false_eq_true]
    · congr 1; apply List.map_congr_left; intro n hn
      rw [List.mem_range] at hn; rw [mkPrecomp0_m1Hi_eq D H k a n (by omega)]
    · congr 1; apply List.map_congr_left; intro n hn
      rw [List.mem_range] at hn; rw [mkPrecomp0_m1Hi_eq D H k a n (by omega)]
  rw [hsm]
  cases isCap5 <;> simp only [Bool.false_eq_true, Bool.false_and, Bool.true_and, decide_true, ↓reduceIte]
  · rw [← hm4, ← hm5, ← hm6, ← hm7, ← hm8]
    congr 1; push_cast; ring
  · rw [← hm4, ← hm5, ← hmx5]
    congr 1; push_cast; ring

private theorem smExNatOk_go_spec {D H k a sM : ℕ} {t : ℚ} (ht : 0 ≤ t)
    (hlim : ∀ n, 1 ≤ n → n < 5 → t.num.toNat * (mkPrecomp0 D H k a).mMax.getD n 0 < t.den * S64 * 2 ^ sM)
    (wFn : ℕ → ℚ) (hwNN : ∀ n < 5, 0 ≤ wFn n) :
    ∀ (k0 : ℕ) (n0 : ℕ) (acc : ℕ), n0 + k0 ≤ 5 →
      ((List.range' n0 k0).map fun n => wFn n * quadPosExcess D H k a 0 n sM t).sum +
        (acc : ℚ) / (S128 : ℚ) ≤
      (smExNatOk.go (mkPrecomp0 D H k a) sM t.num.toNat t.den n0
        ((List.range' n0 k0).map fun n => ((wFn n).num.toNat, (wFn n).den)) acc : ℚ) / (S128 : ℚ)
  | 0, _, acc, _ => by simp [smExNatOk.go]
  | k0 + 1, n0, acc, hle => by
      simp only [List.range'_succ, List.map_cons, List.sum_cons, smExNatOk.go]
      by_cases hn0 : n0 = 0
      · subst hn0
        simp only [beq_self_eq_true, ↓reduceIte, quadPosExcess, mul_zero, zero_add]
        exact smExNatOk_go_spec ht hlim wFn hwNN k0 1 acc (by omega)
      · have hbeq : (n0 == 0) = false := beq_false_of_ne hn0
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        have hS64 : (0 : ℚ) < (S64 : ℚ) := by rw [S64_cast]; positivity
        have hS128 : (0 : ℚ) < (S128 : ℚ) := by rw [S128_cast]; positivity
        have hS128eq : (S128 : ℚ) = (S64 : ℚ) * (S64 : ℚ) := by rw [S128_cast, S64_cast]; ring
        have hqle := quadPosExcess_le_quadPosNat64 (D := D) (H := H) (k := k) (a := a) (n := n0) (sM := sM) ht
          (le_of_eq (mkPrecomp0_m1Hi_eq D H k a n0 (by omega)).symm)
          (le_of_eq (mkPrecomp0_m2Hi_eq D H k a n0 (by omega)).symm)
          (yM2Hi_nonneg D H k a n0)
          (mkPrecomp0_mMax_eq D H k a n0 (by omega)).symm
          (hlim n0 (by omega) (by omega))
        set qN := quadPosNat64 ((mkPrecomp0 D H k a).m1Hi.getD n0 0)
          ((mkPrecomp0 D H k a).m2Hi.getD n0 0) ((mkPrecomp0 D H k a).mMax.getD n0 0) sM t.num.toNat t.den
        set wn := (wFn n0).num.toNat
        set wd := (wFn n0).den
        have hterm : wFn n0 * quadPosExcess D H k a 0 n0 sM t ≤
            (((wn * qN * S64 + wd - 1) / wd : ℕ) : ℚ) / (S128 : ℚ) := by
          have h1 := mul_le_mul_of_nonneg_left hqle (hwNN n0 (by omega))
          have h2 : wFn n0 * ((qN : ℚ) / (S64 : ℚ)) = ((wn * qN * S64 : ℕ) : ℚ) / (wd : ℚ) / (S128 : ℚ) := by
            conv_lhs => rw [← rat_nonneg_eq_div (hwNN n0 (by omega))]
            simp only [wn, wd]; push_cast; rw [hS128eq]; field_simp
          have h3 := div_le_div_of_nonneg_right (div_le_cdiv_nat (wn * qN * S64) wd (wFn n0).den_pos) (le_of_lt hS128)
          linarith
        have ih := smExNatOk_go_spec ht hlim wFn hwNN k0 (n0 + 1) (acc + (wn * qN * S64 + wd - 1) / wd) (by omega)
        have hadd : (acc : ℚ) / (S128 : ℚ) + (((wn * qN * S64 + wd - 1) / wd : ℕ) : ℚ) / (S128 : ℚ) =
            ((acc + (wn * qN * S64 + wd - 1) / wd : ℕ) : ℚ) / (S128 : ℚ) := by
          push_cast; ring
        linarith

private theorem smExNatOk_sound {D H k a sM Ksm : ℕ} {t mSm pSmLo : ℚ} {env : PoisEnvCert}
    (hK : Ksm ≤ 5) (ht : 0 ≤ t) (hmSm : 0 ≤ mSm)
    (hpSm : 0 < pSmLo) (hpW : ∀ n < Ksm, 0 ≤ env.pW.getD n 0)
    (hlim : ∀ n, 1 ≤ n → n < 5 → t.num.toNat * (mkPrecomp0 D H k a).mMax.getD n 0 < t.den * S64 * 2 ^ sM)
    (hok : smExNatOk (mkPrecomp0 D H k a)
      ((List.range Ksm).map fun n => ((env.pW.getD n 0 / pSmLo).num.toNat, (env.pW.getD n 0 / pSmLo).den))
      sM t.num.toNat t.den mSm = true) :
    1 + ((List.range Ksm).map fun n => (env.pW.getD n 0 / pSmLo) * quadPosExcess D H k a 0 n sM t).sum ≤ mSm := by
  unfold smExNatOk at hok
  rw [decide_eq_true_eq] at hok
  have hwNN : ∀ n < 5, 0 ≤ if n < Ksm then env.pW.getD n 0 / pSmLo else 0 := by
    intro n _
    split_ifs with h
    · exact div_nonneg (hpW n h) (le_of_lt hpSm)
    · exact le_rfl
  have hgo := smExNatOk_go_spec ht hlim (fun n => if n < Ksm then env.pW.getD n 0 / pSmLo else 0) hwNN Ksm 0 0 (by omega)
  simp only [Nat.cast_zero, zero_div, add_zero, ← List.range_eq_range'] at hgo
  have hmap1 : ((List.range Ksm).map fun n => (if n < Ksm then env.pW.getD n 0 / pSmLo else 0) * quadPosExcess D H k a 0 n sM t) =
      ((List.range Ksm).map fun n => (env.pW.getD n 0 / pSmLo) * quadPosExcess D H k a 0 n sM t) := by
    apply List.map_congr_left; intro n hn; rw [List.mem_range] at hn; simp [hn]
  have hmap2 : ((List.range Ksm).map fun n =>
        ((if n < Ksm then env.pW.getD n 0 / pSmLo else 0).num.toNat,
         (if n < Ksm then env.pW.getD n 0 / pSmLo else 0).den)) =
      ((List.range Ksm).map fun n => ((env.pW.getD n 0 / pSmLo).num.toNat, (env.pW.getD n 0 / pSmLo).den)) := by
    apply List.map_congr_left; intro n hn; rw [List.mem_range] at hn; simp [hn]
  rw [hmap1, hmap2] at hgo
  have hS128 : (0 : ℚ) < (S128 : ℚ) := by rw [S128_cast]; positivity
  have hd : (0 : ℚ) < (mSm.den : ℚ) := by exact_mod_cast mSm.den_pos
  have hle : 1 + (smExNatOk.go (mkPrecomp0 D H k a) sM t.num.toNat t.den 0
      ((List.range Ksm).map fun n => ((env.pW.getD n 0 / pSmLo).num.toNat, (env.pW.getD n 0 / pSmLo).den)) 0 : ℚ) /
      (S128 : ℚ) ≤ mSm := by
    rw [← rat_nonneg_eq_div hmSm]
    have hokQ : (((S128 + smExNatOk.go (mkPrecomp0 D H k a) sM t.num.toNat t.den 0
        ((List.range Ksm).map fun n => ((env.pW.getD n 0 / pSmLo).num.toNat, (env.pW.getD n 0 / pSmLo).den)) 0) *
        mSm.den : ℕ) : ℚ) ≤ ((mSm.num.toNat * S128 : ℕ) : ℚ) := by exact_mod_cast hok
    push_cast at hokQ
    rw [le_div_iff₀ hd]
    have hmul : (1 + (smExNatOk.go (mkPrecomp0 D H k a) sM t.num.toNat t.den 0
        ((List.range Ksm).map fun n => ((env.pW.getD n 0 / pSmLo).num.toNat, (env.pW.getD n 0 / pSmLo).den)) 0 : ℚ) /
        (S128 : ℚ)) * (mSm.den : ℚ) * (S128 : ℚ) ≤ (mSm.num.toNat : ℚ) * (S128 : ℚ) := by
      have heq : (1 + (smExNatOk.go (mkPrecomp0 D H k a) sM t.num.toNat t.den 0
          ((List.range Ksm).map fun n => ((env.pW.getD n 0 / pSmLo).num.toNat, (env.pW.getD n 0 / pSmLo).den)) 0 : ℚ) /
          (S128 : ℚ)) * (mSm.den : ℚ) * (S128 : ℚ) =
          ((S128 : ℚ) + (smExNatOk.go (mkPrecomp0 D H k a) sM t.num.toNat t.den 0
          ((List.range Ksm).map fun n => ((env.pW.getD n 0 / pSmLo).num.toNat, (env.pW.getD n 0 / pSmLo).den)) 0 : ℚ)) *
          (mSm.den : ℚ) := by field_simp
      linarith
    exact le_of_mul_le_mul_right hmul hS128
  linarith

private theorem smDefNatOk_go_spec {D H k a : ℕ} {t : ℚ} (ht : 0 ≤ t)
    (wFn : ℕ → ℚ) (hwNN : ∀ n < 5, 0 ≤ wFn n) :
    ∀ (k0 : ℕ) (n0 : ℕ) (acc : ℕ), n0 + k0 ≤ 5 →
      (smDefNatOk.go (mkPrecomp0 D H k a) t.num.toNat t.den n0
        ((List.range' n0 k0).map fun n => ((wFn n).num.toNat, (wFn n).den)) acc : ℚ) / (S128 : ℚ) ≤
      ((List.range' n0 k0).map fun n => wFn n * quadNegDeficit D H k a 0 n t).sum +
        (acc : ℚ) / (S128 : ℚ)
  | 0, _, acc, _ => by simp [smDefNatOk.go]
  | k0 + 1, n0, acc, hle => by
      simp only [List.range'_succ, List.map_cons, List.sum_cons, smDefNatOk.go]
      by_cases hn0 : n0 = 0
      · subst hn0
        simp only [beq_self_eq_true, ↓reduceIte, quadNegDeficit, mul_zero, zero_add]
        exact smDefNatOk_go_spec ht wFn hwNN k0 1 acc (by omega)
      · have hbeq : (n0 == 0) = false := beq_false_of_ne hn0
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        have hS64 : (0 : ℚ) < (S64 : ℚ) := by rw [S64_cast]; positivity
        have hS128 : (0 : ℚ) < (S128 : ℚ) := by rw [S128_cast]; positivity
        have hS128eq : (S128 : ℚ) = (S64 : ℚ) * (S64 : ℚ) := by rw [S128_cast, S64_cast]; ring
        have hqle := quadNegNat64_le_quadNegDeficit (D := D) (H := H) (k := k) (a := a) (n := n0) ht
          (le_of_eq (mkPrecomp0_m1Lo_eq D H k a n0 (by omega)))
          (le_of_eq (mkPrecomp0_m2Hi_eq D H k a n0 (by omega)).symm) hn0
        set qN := quadNegNat64 ((mkPrecomp0 D H k a).m1Lo.getD n0 0)
          ((mkPrecomp0 D H k a).m2Hi.getD n0 0) t.num.toNat t.den
        set wn := (wFn n0).num.toNat
        set wd := (wFn n0).den
        have hterm : (((wn * qN * S64) / wd : ℕ) : ℚ) / (S128 : ℚ) ≤
            wFn n0 * quadNegDeficit D H k a 0 n0 t := by
          have h1 := mul_le_mul_of_nonneg_left hqle (hwNN n0 (by omega))
          have h2 : wFn n0 * ((qN : ℚ) / (S64 : ℚ)) = ((wn * qN * S64 : ℕ) : ℚ) / (wd : ℚ) / (S128 : ℚ) := by
            conv_lhs => rw [← rat_nonneg_eq_div (hwNN n0 (by omega))]
            simp only [wn, wd]; push_cast; rw [hS128eq]; field_simp
          have h3 := div_le_div_of_nonneg_right (nat_div_le_div (wn * qN * S64) wd (wFn n0).den_pos) (le_of_lt hS128)
          linarith
        have ih := smDefNatOk_go_spec (D := D) (H := H) (k := k) (a := a) ht wFn hwNN k0 (n0 + 1) (acc + (wn * qN * S64) / wd) (by omega)
        have hadd : (acc : ℚ) / (S128 : ℚ) + (((wn * qN * S64) / wd : ℕ) : ℚ) / (S128 : ℚ) =
            ((acc + (wn * qN * S64) / wd : ℕ) : ℚ) / (S128 : ℚ) := by
          push_cast; ring
        linarith

private theorem smDefNatOk_sound {D H k a Ksm : ℕ} {t mSm pSmHi : ℚ} {env : PoisEnvCert}
    (hK : Ksm ≤ 5) (ht : 0 ≤ t) (hmSm : 0 ≤ mSm)
    (hpSm : 0 < pSmHi) (hpW : ∀ n < Ksm, 0 ≤ env.pWLo.getD n 0)
    (hok : smDefNatOk (mkPrecomp0 D H k a)
      ((List.range Ksm).map fun n => ((env.pWLo.getD n 0 / pSmHi).num.toNat, (env.pWLo.getD n 0 / pSmHi).den))
      t.num.toNat t.den mSm = true) :
    1 - ((List.range Ksm).map fun n => (env.pWLo.getD n 0 / pSmHi) * quadNegDeficit D H k a 0 n t).sum ≤ mSm := by
  unfold smDefNatOk at hok
  rw [decide_eq_true_eq] at hok
  have hwNN : ∀ n < 5, 0 ≤ if n < Ksm then env.pWLo.getD n 0 / pSmHi else 0 := by
    intro n _
    split_ifs with h
    · exact div_nonneg (hpW n h) (le_of_lt hpSm)
    · exact le_rfl
  have hgo := smDefNatOk_go_spec (D := D) (H := H) (k := k) (a := a) ht (fun n => if n < Ksm then env.pWLo.getD n 0 / pSmHi else 0) hwNN Ksm 0 0 (by omega)
  simp only [Nat.cast_zero, zero_div, add_zero, ← List.range_eq_range'] at hgo
  have hmap1 : ((List.range Ksm).map fun n => (if n < Ksm then env.pWLo.getD n 0 / pSmHi else 0) * quadNegDeficit D H k a 0 n t) =
      ((List.range Ksm).map fun n => (env.pWLo.getD n 0 / pSmHi) * quadNegDeficit D H k a 0 n t) := by
    apply List.map_congr_left; intro n hn; rw [List.mem_range] at hn; simp [hn]
  have hmap2 : ((List.range Ksm).map fun n =>
        ((if n < Ksm then env.pWLo.getD n 0 / pSmHi else 0).num.toNat,
         (if n < Ksm then env.pWLo.getD n 0 / pSmHi else 0).den)) =
      ((List.range Ksm).map fun n => ((env.pWLo.getD n 0 / pSmHi).num.toNat, (env.pWLo.getD n 0 / pSmHi).den)) := by
    apply List.map_congr_left; intro n hn; rw [List.mem_range] at hn; simp [hn]
  rw [hmap1, hmap2] at hgo
  have hS128 : (0 : ℚ) < (S128 : ℚ) := by rw [S128_cast]; positivity
  have hd : (0 : ℚ) < (mSm.den : ℚ) := by exact_mod_cast mSm.den_pos
  set s128 := smDefNatOk.go (mkPrecomp0 D H k a) t.num.toNat t.den 0
      ((List.range Ksm).map fun n => ((env.pWLo.getD n 0 / pSmHi).num.toNat, (env.pWLo.getD n 0 / pSmHi).den)) 0
  have hle : 1 - (s128 : ℚ) / (S128 : ℚ) ≤ mSm := by
    rw [← rat_nonneg_eq_div hmSm]
    have hokQ : ((S128 * mSm.den : ℕ) : ℚ) ≤ ((mSm.num.toNat * S128 + s128 * mSm.den : ℕ) : ℚ) := by
      exact_mod_cast hok
    push_cast at hokQ
    rw [le_div_iff₀ hd]
    have hmul : (1 - (s128 : ℚ) / (S128 : ℚ)) * (mSm.den : ℚ) * (S128 : ℚ) ≤ (mSm.num.toNat : ℚ) * (S128 : ℚ) := by
      have heq : (1 - (s128 : ℚ) / (S128 : ℚ)) * (mSm.den : ℚ) * (S128 : ℚ) =
          (S128 : ℚ) * (mSm.den : ℚ) - (s128 : ℚ) * (mSm.den : ℚ) := by field_simp
      linarith
    exact le_of_mul_le_mul_right hmul hS128
  linarith

private theorem mgfProdPair_spec {b : ℕ} {c : UCell} {e : SlotCache} {ch : ChernoffLeaf}
    (hmSm0 : 0 ≤ ch.mSm) (hmSmEq : e.mSmSplit = mkPowSplit7 (qToN64Up ch.mSm) ((2 ^ b - 1) / 128))
    (hm40 : n4OfQ c = 0 ∨ (0 ≤ ch.m4 ∧ e.m4N = qToN64Up ch.m4))
    (hm60 : c.2.1 = 0 ∨ 0 ≤ ch.m6) (hm70 : c.2.2.1 = 0 ∨ 0 ≤ ch.m7)
    (hm80 : c.2.2.2.1 = 0 ∨ 0 ≤ ch.m8) (hm90 : c.2.2.2.2 = 0 ∨ 0 ≤ ch.m9) :
    let (mpN, mpD) := mgfProdPair b c e ch
    0 < mpD ∧
    (if n4OfQ c = 0 then 1 else powUpQ 64 ch.m4 (n4OfQ c)) *
      (if c.2.1 = 0 then 1 else ch.m6 ^ c.2.1) *
      (if c.2.2.1 = 0 then 1 else ch.m7 ^ c.2.2.1) *
      (if c.2.2.2.1 = 0 then 1 else ch.m8 ^ c.2.2.2.1) *
      (if c.2.2.2.2 = 0 then 1 else ch.m9 ^ c.2.2.2.2) *
      powUpQ 64 ch.mSm (2 ^ b - cellSumQ c) ≤ (mpN : ℚ) / (mpD : ℚ) := by
  dsimp only [mgfProdPair]
  have hS64Pos : 0 < S64 := by rw [S64_eq]; positivity
  have hpSmEq : (if 128 ≤ 2 ^ b - cellSumQ c then evalPowSplit7 e.mSmSplit (2 ^ b - cellSumQ c)
      else powUpN64 e.mSmSplit.m0 (2 ^ b - cellSumQ c)) = powUpN64 (qToN64Up ch.mSm) (2 ^ b - cellSumQ c) := by
    rw [hmSmEq]
    split_ifs with h128
    · exact evalPowSplit7_eq _ _ _ h128
    · rfl
  rw [hpSmEq]
  have hSm : powUpQ 64 ch.mSm (2 ^ b - cellSumQ c) ≤
      (powUpN64 (qToN64Up ch.mSm) (2 ^ b - cellSumQ c) : ℚ) / (S64 : ℚ) :=
    powUpQ_le_powUpN64 _ hmSm0 (le_qToN64Up hmSm0)
  have hSm0 : 0 ≤ powUpQ 64 ch.mSm (2 ^ b - cellSumQ c) := powUpGo_nonneg 64 32 _ hmSm0
  -- Helper for multiplying rational upper bounds represented as `(a, b)` with `0 < b`
  have hstep : ∀ (x y : ℚ) (ax bx ay by_ : ℕ), 0 < bx → 0 < by_ → 0 ≤ x → 0 ≤ y →
      x ≤ (ax : ℚ) / (bx : ℚ) → y ≤ (ay : ℚ) / (by_ : ℚ) →
      0 < bx * by_ ∧ x * y ≤ ((ax * ay : ℕ) : ℚ) / ((bx * by_ : ℕ) : ℚ) := by
    intro x y ax bx ay by_ hbx hby hx hy h1 h2
    refine ⟨Nat.mul_pos hbx hby, ?_⟩
    have hm := mul_le_mul h1 h2 hy (by positivity)
    have heq : (ax : ℚ) / (bx : ℚ) * ((ay : ℚ) / (by_ : ℚ)) = ((ax * ay : ℕ) : ℚ) / ((bx * by_ : ℕ) : ℚ) := by
      push_cast; ring
    rwa [heq] at hm
  have hpow : ∀ (q : ℚ) (k : ℕ), 0 ≤ q →
      0 < (powPair q k).2 ∧ q ^ k = ((powPair q k).1 : ℚ) / ((powPair q k).2 : ℚ) := by
    intro q k hq
    refine ⟨Nat.pow_pos q.den_pos, ?_⟩
    unfold powPair
    conv_lhs => rw [← rat_nonneg_eq_div hq]
    rw [div_pow]; push_cast; rfl
  -- Step 1: acc0 = (pSm, S64)
  set a0 := (powUpN64 (qToN64Up ch.mSm) (2 ^ b - cellSumQ c), S64)
  -- Step 2: acc1 includes m4
  have h1 : 0 < (if (n4OfQ c == 0) = true then a0 else (a0.1 * powUpN64 e.m4N (n4OfQ c), a0.2 * S64)).2 ∧
      (if n4OfQ c = 0 then 1 else powUpQ 64 ch.m4 (n4OfQ c)) * powUpQ 64 ch.mSm (2 ^ b - cellSumQ c) ≤
      ((if (n4OfQ c == 0) = true then a0 else (a0.1 * powUpN64 e.m4N (n4OfQ c), a0.2 * S64)).1 : ℚ) /
      ((if (n4OfQ c == 0) = true then a0 else (a0.1 * powUpN64 e.m4N (n4OfQ c), a0.2 * S64)).2 : ℚ) := by
    by_cases h : n4OfQ c = 0
    · simp [h, a0, hS64Pos, hSm]
    · have hb : (n4OfQ c == 0) = false := beq_false_of_ne h
      simp only [h, ↓reduceIte, hb, Bool.false_eq_true]
      rcases hm40 with h0 | ⟨hm4nn, hm4eq⟩
      · exact absurd h0 h
      · rw [hm4eq]
        have hm4 := powUpQ_le_powUpN64 (n4OfQ c) hm4nn (le_qToN64Up hm4nn)
        have hm4p := powUpGo_nonneg 64 32 (n4OfQ c) hm4nn
        have hs := hstep _ _ _ _ _ _ hS64Pos hS64Pos hSm0 hm4p hSm hm4
        exact ⟨hs.1, by rw [mul_comm]; exact hs.2⟩
  set a1 := if (n4OfQ c == 0) = true then a0 else (a0.1 * powUpN64 e.m4N (n4OfQ c), a0.2 * S64)
  set v1 := (if n4OfQ c = 0 then 1 else powUpQ 64 ch.m4 (n4OfQ c)) * powUpQ 64 ch.mSm (2 ^ b - cellSumQ c)
  have hv1nn : 0 ≤ v1 := by
    apply mul_nonneg _ hSm0
    by_cases h : n4OfQ c = 0
    · simp [h]
    · simp only [h, ↓reduceIte]
      rcases hm40 with h0 | ⟨hm4nn, _⟩
      · exact absurd h0 h
      · exact powUpGo_nonneg 64 32 _ hm4nn
  have hmulPair : ∀ (v : ℚ) (acc : ℕ × ℕ) (q : ℚ) (k : ℕ),
      0 < acc.2 → 0 ≤ v → v ≤ (acc.1 : ℚ) / (acc.2 : ℚ) → (k = 0 ∨ 0 ≤ q) →
      let acc' := if (k == 0) = true then acc else mulUpN acc (powPair q k)
      0 < acc'.2 ∧ 0 ≤ v * (if k = 0 then 1 else q ^ k) ∧
      v * (if k = 0 then 1 else q ^ k) ≤ (acc'.1 : ℚ) / (acc'.2 : ℚ) := by
    intro v acc q k hacc hv hle hq
    by_cases hk : k = 0
    · simp [hk, hacc, hv, hle]
    · have hb : (k == 0) = false := beq_false_of_ne hk
      simp only [hk, ↓reduceIte, hb, Bool.false_eq_true, mulUpN]
      rcases hq with h0 | hqnn
      · exact absurd h0 hk
      · have ⟨hp2, hpeq⟩ := hpow q k hqnn
        have hs := hstep v (q ^ k) acc.1 acc.2 (powPair q k).1 (powPair q k).2 hacc hp2 hv (pow_nonneg hqnn k) hle (le_of_eq hpeq)
        exact ⟨hs.1, mul_nonneg hv (pow_nonneg hqnn k), hs.2⟩
  have h2 := hmulPair v1 a1 ch.m6 c.2.1 h1.1 hv1nn h1.2 hm60
  set a2 := if (c.2.1 == 0) = true then a1 else mulUpN a1 (powPair ch.m6 c.2.1)
  have h3 := hmulPair _ a2 ch.m7 c.2.2.1 h2.1 h2.2.1 h2.2.2 hm70
  set a3 := if (c.2.2.1 == 0) = true then a2 else mulUpN a2 (powPair ch.m7 c.2.2.1)
  have h4 := hmulPair _ a3 ch.m8 c.2.2.2.1 h3.1 h3.2.1 h3.2.2 hm80
  set a4 := if (c.2.2.2.1 == 0) = true then a3 else mulUpN a3 (powPair ch.m8 c.2.2.2.1)
  have h5 := hmulPair _ a4 ch.m9 c.2.2.2.2 h4.1 h4.2.1 h4.2.2 hm90
  refine ⟨h5.1, ?_⟩
  have hreord : (if n4OfQ c = 0 then 1 else powUpQ 64 ch.m4 (n4OfQ c)) *
      (if c.2.1 = 0 then 1 else ch.m6 ^ c.2.1) *
      (if c.2.2.1 = 0 then 1 else ch.m7 ^ c.2.2.1) *
      (if c.2.2.2.1 = 0 then 1 else ch.m8 ^ c.2.2.2.1) *
      (if c.2.2.2.2 = 0 then 1 else ch.m9 ^ c.2.2.2.2) *
      powUpQ 64 ch.mSm (2 ^ b - cellSumQ c) =
      v1 * (if c.2.1 = 0 then 1 else ch.m6 ^ c.2.1) *
      (if c.2.2.1 = 0 then 1 else ch.m7 ^ c.2.2.1) *
      (if c.2.2.2.1 = 0 then 1 else ch.m8 ^ c.2.2.2.1) *
      (if c.2.2.2.2 = 0 then 1 else ch.m9 ^ c.2.2.2.2) := by
    simp only [v1]; ring
  rw [hreord]
  exact h5.2.2

/-- Soundness invariant carried by every cached `SlotCache` entry. -/
def SlotValid (D H b k a : ℕ) (env : PoisEnvCert) (isHinge : Bool) (e : SlotCache) : Prop :=
  e.mSmSplit = mkPowSplit7 (qToN64Up e.mSm) ((2 ^ b - 1) / 128) ∧
  (e.need4 = false ∨ e.m4N = qToN64Up e.m4) ∧
  0 < e.t ∧ 0 ≤ e.thr ∧ 0 ≤ e.mSm ∧
  (if e.mode = 1 then
    ((List.range 5).all fun n => decide (e.t * varMax D H k a 0 n < (2 : ℚ) ^ e.sM)) = true ∧
    (e.need4 = false ∨ e.t * (lawY k 4 0 0 : ℚ) * ((2 : ℚ) ^ (D - H) / (2 ^ a : ℚ) ^ k) < (2 : ℚ) ^ e.sM) ∧
    (e.need5 = false ∨ e.t * (lawY k 5 0 0 : ℚ) * ((2 : ℚ) ^ (D - H) / (2 ^ a : ℚ) ^ k) < (2 : ℚ) ^ e.sM) ∧
    (if e.isCap5 then
      ((e.need6 = false ∧ e.need7 = false ∧ e.need8 = false) ∨ e.t * yMMax D H k a 5 < (2 : ℚ) ^ e.sM)
     else
      (e.need6 = false ∨ e.t * (lawY k 6 0 0 : ℚ) * ((2 : ℚ) ^ (D - H) / (2 ^ a : ℚ) ^ k) < (2 : ℚ) ^ e.sM) ∧
      (e.need7 = false ∨ e.t * (lawY k 7 0 0 : ℚ) * ((2 : ℚ) ^ (D - H) / (2 ^ a : ℚ) ^ k) < (2 : ℚ) ^ e.sM) ∧
      (e.need8 = false ∨ e.t * (lawY k 8 0 0 : ℚ) * ((2 : ℚ) ^ (D - H) / (2 ^ a : ℚ) ^ k) < (2 : ℚ) ^ e.sM)) ∧
    (1 + ((List.range (if e.isSplit4 then 4 else 5)).map fun n =>
      (env.pW.getD n 0 / (if e.isSplit4 then env.pSm3Lo else env.pSmLo)) *
        quadPosExcess D H k a 0 n e.sM e.t).sum ≤ e.mSm) ∧
    (e.need4 = false ∨ (0 ≤ e.m4 ∧ classLawPosMGF D H k a 4 e.sM e.t ≤ e.m4)) ∧
    (e.need5 = false ∨ (0 ≤ e.m6 ∧ classLawPosMGF D H k a 5 e.sM e.t ≤ e.m6)) ∧
    (e.need6 = false ∨ (0 ≤ e.m7 ∧ (if e.isCap5 then expUp (e.t * yMMax D H k a 5) e.sM 64 else classLawPosMGF D H k a 6 e.sM e.t) ≤ e.m7)) ∧
    (e.need7 = false ∨ (0 ≤ e.m8 ∧ (if e.isCap5 then expUp (e.t * yMMax D H k a 5) e.sM 64 else classLawPosMGF D H k a 7 e.sM e.t) ≤ e.m8)) ∧
    (e.need8 = false ∨ (0 ≤ e.m9 ∧ (if e.isCap5 then expUp (e.t * yMMax D H k a 5) e.sM 64 else classLawPosMGF D H k a 8 e.sM e.t) ≤ e.m9)) ∧
    ((e.expVal : ℚ) / (S64 : ℚ) ≤ expLow (if isHinge then e.t * e.thr + 1 else e.t * e.thr) e.jE 64)
  else if e.mode = 2 then
    e.t * e.thr < (2 : ℚ) ^ e.sM ∧
    (1 - ((List.range (if e.isSplit4 then 4 else 5)).map fun n =>
      (env.pWLo.getD n 0 / (if e.isSplit4 then env.pSm3Hi else env.pSmHi)) *
        quadNegDeficit D H k a 0 n e.t).sum ≤ e.mSm) ∧
    (e.need4 = false ∨ (0 ≤ e.m4 ∧ classLawNegMGF D H k a 4 e.jE e.t ≤ e.m4)) ∧
    (e.need5 = false ∨ (0 ≤ e.m6 ∧ classLawNegMGF D H k a 5 e.jE e.t ≤ e.m6)) ∧
    (e.need6 = false ∨ (0 ≤ e.m7 ∧ (if e.isCap5 then 1 else classLawNegMGF D H k a 6 e.jE e.t) ≤ e.m7)) ∧
    (e.need7 = false ∨ (0 ≤ e.m8 ∧ (if e.isCap5 then 1 else classLawNegMGF D H k a 7 e.jE e.t) ≤ e.m8)) ∧
    (e.need8 = false ∨ (0 ≤ e.m9 ∧ (if e.isCap5 then 1 else classLawNegMGF D H k a 8 e.jE e.t) ≤ e.m9)) ∧
    (expUp (e.t * e.thr) e.sM 64 ≤ (e.expVal : ℚ) / (S64 : ℚ))
  else False)

private theorem nat_mul_le_of_div64 {x q : ℚ} {n : ℕ}
    (hq : 0 ≤ q) (hx : x ≤ (n : ℚ) / (S64 : ℚ)) (h : n * q.den ≤ q.num.toNat * S64) :
    x ≤ q := by
  have hS64 : (0 : ℚ) < (S64 : ℚ) := by rw [S64_cast]; positivity
  have hd : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast q.den_pos
  have hle : (n : ℚ) / (S64 : ℚ) ≤ q := by
    rw [← rat_nonneg_eq_div hq, div_le_div_iff₀ hS64 hd]
    exact_mod_cast h
  exact le_trans hx hle

theorem ite_not_none_eq_some {α : Type} {b : Bool} {x : Option α} {v : α}
    (h : (if !b then none else x) = some v) : b = true ∧ x = some v := by
  cases b
  · simp at h
  · simp at h; exact ⟨rfl, h⟩

private theorem ite_not_false_pair {α : Type} {b : Bool} {a v : α} {x : Bool × α}
    (h : (if !b then (false, a) else x) = (true, v)) : b = true ∧ x = (true, v) := by
  cases b
  · simp at h
  · simp at h; exact ⟨rfl, h⟩

private theorem buildSlot1_valid {D H b k a : ℕ} {isCap5 isSplit4 need4 need5 need6 need7 need8 isHinge : Bool}
    {env : PoisEnvCert} {thr : ℚ} {ch : ChernoffLeaf} {e : SlotCache}
    (hH : D - H ≤ a * k) (hk4 : 4 ≤ k)
    (hokNN : (mkEnvFast (mkPrecomp0 D H k a) env).okNonneg = true)
    (hbuild : buildSlot1 (mkPrecomp0 D H k a) b isCap5 isSplit4 need4 need5 need6 need7 need8
      (mkEnvFast (mkPrecomp0 D H k a) env) thr isHinge ch = some e) :
    SlotValid D H b k a env isHinge e ∧
    matchSlot e 1 isCap5 isSplit4 need4 need5 need6 need7 need8 ch thr = true := by
  unfold buildSlot1 at hbuild
  dsimp only at hbuild
  have ⟨hargs, hbuild⟩ := ite_not_none_eq_some hbuild
  have ⟨hmgf, hbuild⟩ := ite_not_none_eq_some hbuild
  injection hbuild with he; subst he
  -- Unpack okNonneg
  unfold mkEnvFast at hokNN
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hokNN
  rcases hokNN with ⟨⟨⟨⟨hpSm3Lo, hpW4⟩, ⟨hpSmLo, hpW5⟩⟩, _⟩, _⟩
  -- Unpack hargs
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hargs
  rcases hargs with ⟨⟨⟨⟨⟨⟨⟨⟨htPos, hthrNN⟩, hlim1⟩, hlim2⟩, hlim3⟩, hlim4⟩, hcl4⟩, hcl5⟩, hcl678⟩
  -- Unpack hmgf
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hmgf
  rcases hmgf with ⟨⟨⟨⟨hmSmNN, hsmEx⟩, hok4⟩, hok5⟩, hok678⟩
  have hS64 : (0 : ℚ) < (S64 : ℚ) := by rw [S64_cast]; positivity
  have htdQ : (0 : ℚ) < (ch.t.den : ℚ) := by exact_mod_cast ch.t.den_pos
  have hsc : (2 : ℚ) ^ (D - H) / (2 ^ a : ℚ) ^ k = 1 / ((2 ^ (a * k - (D - H)) : ℕ) : ℚ) := sc_eq_inv_scDen hH
  have hscPos : (0 : ℚ) < ((2 ^ (a * k - (D - H)) : ℕ) : ℚ) := by positivity
  -- Show matchSlot
  refine ⟨?_, by unfold matchSlot; simp only [beq_self_eq_true, Bool.or_true, Bool.and_true]⟩
  refine ⟨rfl, ?_, htPos, hthrNN, hmSmNN, ?_⟩
  · cases need4 <;> simp
  simp only [↓reduceIte]
  have hlimAll : ∀ n, 1 ≤ n → n < 5 →
      ch.t.num.toNat * (mkPrecomp0 D H k a).mMax.getD n 0 < ch.t.den * S64 * 2 ^ ch.sM := by
    intro n h1 h5
    match n, h1, h5 with
    | 1, _, _ => exact hlim1
    | 2, _, _ => exact hlim2
    | 3, _, _ => exact hlim3
    | 4, _, _ => exact hlim4
  have hmaxLt : ∀ n < 5, ch.t * varMax D H k a 0 n < (2 : ℚ) ^ ch.sM := by
    intro n hn
    simp only [varMax, ↓reduceIte]
    by_cases hn0 : n = 0
    · subst hn0
      have h0 : yMMax D H k a 0 = 0 := by
        unfold yMMax rup
        have hk0 : k ≠ 0 := by omega
        simp [zero_pow hk0]
      rw [h0, mul_zero]; positivity
    · have hl := hlimAll n (by omega) hn
      rw [← mkPrecomp0_mMax_eq D H k a n (by omega), ← rat_nonneg_eq_div (le_of_lt htPos)]
      have hlQ : ((ch.t.num.toNat * (mkPrecomp0 D H k a).mMax.getD n 0 : ℕ) : ℚ) <
          ((ch.t.den * S64 * 2 ^ ch.sM : ℕ) : ℚ) := by exact_mod_cast hl
      push_cast at hlQ
      have hmul : ch.t.num.toNat / (ch.t.den : ℚ) * (((mkPrecomp0 D H k a).mMax.getD n 0 : ℚ) / (S64 : ℚ)) =
          (ch.t.num.toNat : ℚ) * ((mkPrecomp0 D H k a).mMax.getD n 0 : ℚ) / ((ch.t.den : ℚ) * (S64 : ℚ)) := by ring
      rw [hmul, div_lt_iff₀ (mul_pos htdQ hS64)]
      linarith
  have hclLt : ∀ {n : ℕ}, ch.t.num.toNat * lawY k n 0 0 < ch.t.den * 2 ^ (a * k - (D - H)) * 2 ^ ch.sM →
      ch.t * (lawY k n 0 0 : ℚ) * ((2 : ℚ) ^ (D - H) / (2 ^ a : ℚ) ^ k) < (2 : ℚ) ^ ch.sM := by
    intro n hl
    rw [hsc, ← rat_nonneg_eq_div (le_of_lt htPos)]
    have hlQ : ((ch.t.num.toNat * lawY k n 0 0 : ℕ) : ℚ) <
        ((ch.t.den * 2 ^ (a * k - (D - H)) * 2 ^ ch.sM : ℕ) : ℚ) := by exact_mod_cast hl
    push_cast at hlQ
    have hmul : (ch.t.num.toNat : ℚ) / (ch.t.den : ℚ) * (lawY k n 0 0 : ℚ) * (1 / ((2 ^ (a * k - (D - H)) : ℕ) : ℚ)) =
        (ch.t.num.toNat : ℚ) * (lawY k n 0 0 : ℚ) / ((ch.t.den : ℚ) * ((2 ^ (a * k - (D - H)) : ℕ) : ℚ)) := by ring
    rw [hmul, div_lt_iff₀ (mul_pos htdQ hscPos)]
    push_cast; linarith
  have hcl4_y0 : ((mkPrecomp0 D H k a).cl.getD 0 ⟨[], 0, 0, 1, [], 0, 0⟩) = mkCL k a 4 := rfl
  have hcl5_y0 : ((mkPrecomp0 D H k a).cl.getD 1 ⟨[], 0, 0, 1, [], 0, 0⟩) = mkCL k a 5 := rfl
  have hcl6_y0 : ((mkPrecomp0 D H k a).cl.getD 2 ⟨[], 0, 0, 1, [], 0, 0⟩) = mkCL k a 6 := rfl
  have hcl7_y0 : ((mkPrecomp0 D H k a).cl.getD 3 ⟨[], 0, 0, 1, [], 0, 0⟩) = mkCL k a 7 := rfl
  have hcl8_y0 : ((mkPrecomp0 D H k a).cl.getD 4 ⟨[], 0, 0, 1, [], 0, 0⟩) = mkCL k a 8 := rfl
  rw [hcl4_y0] at hcl4 hok4
  rw [hcl5_y0] at hcl5 hok5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.all_eq_true]; intro n hn; rw [List.mem_range] at hn; exact decide_eq_true (hmaxLt n hn)
  · rcases hcl4 with h | h; · exact Or.inl h
    · exact Or.inr (hclLt h)
  · rcases hcl5 with h | h; · exact Or.inl h
    · exact Or.inr (hclLt h)
  · cases isCap5
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_true_eq] at hcl678 ⊢
      rw [hcl6_y0, hcl7_y0, hcl8_y0] at hcl678
      rcases hcl678 with ⟨⟨h6, h7⟩, h8⟩
      exact ⟨h6.imp id hclLt, h7.imp id hclLt, h8.imp id hclLt⟩
    · simp only [↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_true_eq] at hcl678 ⊢
      rcases hcl678 with ⟨⟨h6, h7⟩, h8⟩ | h5
      · exact Or.inl ⟨h6, h7, h8⟩
      · right
        rw [← mkPrecomp0_mMax_eq D H k a 5 (by omega), ← rat_nonneg_eq_div (le_of_lt htPos)]
        have hlQ : ((ch.t.num.toNat * (mkPrecomp0 D H k a).mMax.getD 5 0 : ℕ) : ℚ) <
            ((ch.t.den * S64 * 2 ^ ch.sM : ℕ) : ℚ) := by exact_mod_cast h5
        push_cast at hlQ
        have hmul : (ch.t.num.toNat : ℚ) / (ch.t.den : ℚ) * (((mkPrecomp0 D H k a).mMax.getD 5 0 : ℚ) / (S64 : ℚ)) =
            (ch.t.num.toNat : ℚ) * ((mkPrecomp0 D H k a).mMax.getD 5 0 : ℚ) / ((ch.t.den : ℚ) * (S64 : ℚ)) := by ring
        rw [hmul, div_lt_iff₀ (mul_pos htdQ hS64)]; linarith
  · cases isSplit4 <;> simp only [↓reduceIte, Bool.false_eq_true] at hsmEx ⊢
    · exact smExNatOk_sound (by omega) (le_of_lt htPos) hmSmNN hpSmLo hpW5 hlimAll hsmEx
    · exact smExNatOk_sound (by omega) (le_of_lt htPos) hmSmNN hpSm3Lo hpW4 hlimAll hsmEx
  · rcases hok4 with h | ⟨hm4nn, hle⟩; · exact Or.inl h
    · rcases hcl4 with h0 | hlt4; · exact Or.inl h0
      · exact Or.inr ⟨hm4nn, nat_mul_le_of_div64 hm4nn (classLawPosMGF_le_clPosN hH hk4 (le_of_lt htPos) hlt4) hle⟩
  · rcases hok5 with h | ⟨hm6nn, hle⟩; · exact Or.inl h
    · rcases hcl5 with h0 | hlt5; · exact Or.inl h0
      · exact Or.inr ⟨hm6nn, nat_mul_le_of_div64 hm6nn (classLawPosMGF_le_clPosN hH hk4 (le_of_lt htPos) hlt5) hle⟩
  · cases isCap5
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_true_eq] at hcl678 hok678 ⊢
      rw [hcl6_y0, hcl7_y0, hcl8_y0] at hcl678 hok678
      rcases hok678.1.1 with h | ⟨hm7nn, hle⟩; · exact Or.inl h
      · rcases hcl678.1.1 with h0 | hlt6; · exact Or.inl h0
        · exact Or.inr ⟨hm7nn, nat_mul_le_of_div64 hm7nn (classLawPosMGF_le_clPosN hH hk4 (le_of_lt htPos) hlt6) hle⟩
    · simp only [↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_true_eq] at hcl678 hok678 ⊢
      rcases hok678.1.1 with h | ⟨hm7nn, hle⟩; · exact Or.inl h
      · rcases hcl678 with ⟨⟨h6, _⟩, _⟩ | hlt5; · exact Or.inl h6
        · have heq : ch.t * yMMax D H k a 5 =
              ((ch.t.num.toNat * (mkPrecomp0 D H k a).mMax.getD 5 0 : ℕ) : ℚ) / ((ch.t.den * S64 : ℕ) : ℚ) := by
            conv_lhs => rw [← mkPrecomp0_mMax_eq D H k a 5 (by omega), ← rat_nonneg_eq_div (le_of_lt htPos)]
            push_cast; ring
          have hexp := expUp_le_expUpN 64 (Nat.mul_pos ch.t.den_pos (by rw [S64_eq]; positivity)) (le_of_eq heq) hlt5
          rw [← S64m1_eq, ← S64_eq, ← S64_cast] at hexp
          exact Or.inr ⟨hm7nn, nat_mul_le_of_div64 hm7nn hexp hle⟩
  · cases isCap5
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_true_eq] at hcl678 hok678 ⊢
      rw [hcl6_y0, hcl7_y0, hcl8_y0] at hcl678 hok678
      rcases hok678.1.2 with h | ⟨hm8nn, hle⟩; · exact Or.inl h
      · rcases hcl678.1.2 with h0 | hlt7; · exact Or.inl h0
        · exact Or.inr ⟨hm8nn, nat_mul_le_of_div64 hm8nn (classLawPosMGF_le_clPosN hH hk4 (le_of_lt htPos) hlt7) hle⟩
    · simp only [↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_true_eq] at hcl678 hok678 ⊢
      rcases hok678.1.2 with h | ⟨hm8nn, hle⟩; · exact Or.inl h
      · rcases hcl678 with ⟨⟨_, h7⟩, _⟩ | hlt5; · exact Or.inl h7
        · have heq : ch.t * yMMax D H k a 5 =
              ((ch.t.num.toNat * (mkPrecomp0 D H k a).mMax.getD 5 0 : ℕ) : ℚ) / ((ch.t.den * S64 : ℕ) : ℚ) := by
            conv_lhs => rw [← mkPrecomp0_mMax_eq D H k a 5 (by omega), ← rat_nonneg_eq_div (le_of_lt htPos)]
            push_cast; ring
          have hexp := expUp_le_expUpN 64 (Nat.mul_pos ch.t.den_pos (by rw [S64_eq]; positivity)) (le_of_eq heq) hlt5
          rw [← S64m1_eq, ← S64_eq, ← S64_cast] at hexp
          exact Or.inr ⟨hm8nn, nat_mul_le_of_div64 hm8nn hexp hle⟩
  · cases isCap5
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_true_eq] at hcl678 hok678 ⊢
      rw [hcl6_y0, hcl7_y0, hcl8_y0] at hcl678 hok678
      rcases hok678.2 with h | ⟨hm9nn, hle⟩; · exact Or.inl h
      · rcases hcl678.2 with h0 | hlt8; · exact Or.inl h0
        · exact Or.inr ⟨hm9nn, nat_mul_le_of_div64 hm9nn (classLawPosMGF_le_clPosN hH hk4 (le_of_lt htPos) hlt8) hle⟩
    · simp only [↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_true_eq] at hcl678 hok678 ⊢
      rcases hok678.2 with h | ⟨hm9nn, hle⟩; · exact Or.inl h
      · rcases hcl678 with ⟨_, h8⟩ | hlt5; · exact Or.inl h8
        · have heq : ch.t * yMMax D H k a 5 =
              ((ch.t.num.toNat * (mkPrecomp0 D H k a).mMax.getD 5 0 : ℕ) : ℚ) / ((ch.t.den * S64 : ℕ) : ℚ) := by
            conv_lhs => rw [← mkPrecomp0_mMax_eq D H k a 5 (by omega), ← rat_nonneg_eq_div (le_of_lt htPos)]
            push_cast; ring
          have hexp := expUp_le_expUpN 64 (Nat.mul_pos ch.t.den_pos (by rw [S64_eq]; positivity)) (le_of_eq heq) hlt5
          rw [← S64m1_eq, ← S64_eq, ← S64_cast] at hexp
          exact Or.inr ⟨hm9nn, nat_mul_le_of_div64 hm9nn hexp hle⟩
  · have hargEq : (if isHinge then ch.t * thr + 1 else ch.t * thr) =
        ((if isHinge then ch.t.num.toNat * thr.num.toNat + ch.t.den * thr.den else ch.t.num.toNat * thr.num.toNat : ℕ) : ℚ) /
        ((ch.t.den * thr.den : ℕ) : ℚ) := by
      have htd : (0 : ℚ) < (ch.t.den : ℚ) := by exact_mod_cast ch.t.den_pos
      have hthrd : (0 : ℚ) < (thr.den : ℚ) := by exact_mod_cast thr.den_pos
      cases isHinge <;> simp only [↓reduceIte, Bool.false_eq_true]
      · conv_lhs => rw [← rat_nonneg_eq_div (le_of_lt htPos), ← rat_nonneg_eq_div hthrNN]
        push_cast; ring
      · conv_lhs => rw [← rat_nonneg_eq_div (le_of_lt htPos), ← rat_nonneg_eq_div hthrNN]
        push_cast; field_simp
    have hleArg :
        (((if isHinge then ch.t.num.toNat * thr.num.toNat + ch.t.den * thr.den else ch.t.num.toNat * thr.num.toNat) * S64 / (ch.t.den * thr.den) : ℕ) : ℚ) / (S64 : ℚ) ≤
        (if isHinge then ch.t * thr + 1 else ch.t * thr) := by
      rw [hargEq]
      have h1 := nat_div_le_div
        ((if isHinge then ch.t.num.toNat * thr.num.toNat + ch.t.den * thr.den else ch.t.num.toNat * thr.num.toNat) * S64)
        (ch.t.den * thr.den) (Nat.mul_pos ch.t.den_pos thr.den_pos)
      have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hS64)
      have heq : (((if isHinge then ch.t.num.toNat * thr.num.toNat + ch.t.den * thr.den else ch.t.num.toNat * thr.num.toNat) * S64 : ℕ) : ℚ) / ((ch.t.den * thr.den : ℕ) : ℚ) / (S64 : ℚ) =
          ((if isHinge then ch.t.num.toNat * thr.num.toNat + ch.t.den * thr.den else ch.t.num.toNat * thr.num.toNat : ℕ) : ℚ) / ((ch.t.den * thr.den : ℕ) : ℚ) := by
        push_cast; field_simp
      rwa [heq] at h2
    have hS64Pos : 0 < S64 := by rw [S64_eq]; positivity
    have h := expLowNat_le_expLow 64 (q := S64) hleArg hS64Pos ch.jE
    rw [← S64_eq, ← S64_cast] at h
    exact h

private theorem buildSlot2_valid {D H b k a : ℕ} {isCap5 isSplit4 need4 need5 need6 need7 need8 isHinge : Bool}
    {env : PoisEnvCert} {thr : ℚ} {ch : ChernoffLeaf} {e : SlotCache}
    (hH : D - H ≤ a * k)
    (hokNN : (mkEnvFast (mkPrecomp0 D H k a) env).okNonneg = true)
    (hbuild : buildSlot2 (mkPrecomp0 D H k a) b isCap5 isSplit4 need4 need5 need6 need7 need8
      (mkEnvFast (mkPrecomp0 D H k a) env) thr ch = some e) :
    SlotValid D H b k a env isHinge e ∧
    matchSlot e 2 isCap5 isSplit4 need4 need5 need6 need7 need8 ch thr = true := by
  unfold buildSlot2 at hbuild
  dsimp only at hbuild
  have ⟨hargs, hbuild⟩ := ite_not_none_eq_some hbuild
  have ⟨hmgf, hbuild⟩ := ite_not_none_eq_some hbuild
  injection hbuild with he; subst he
  unfold mkEnvFast at hokNN
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hokNN
  rcases hokNN with ⟨⟨_, ⟨hpSm3Hi, hpWLo4⟩⟩, ⟨hpSmHi, hpWLo5⟩⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hargs
  rcases hargs with ⟨⟨htPos, hthrNN⟩, htthrLt⟩
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hmgf
  rcases hmgf with ⟨⟨⟨⟨hmSmNN, hsmDef⟩, hok4⟩, hok5⟩, hok678⟩
  refine ⟨?_, by unfold matchSlot; simp only [beq_self_eq_true, Bool.or_true, Bool.and_true]⟩
  refine ⟨rfl, ?_, htPos, hthrNN, hmSmNN, ?_⟩
  · cases need4 <;> simp
  simp only [OfNat.ofNat_ne_one, ↓reduceIte]
  have hcl4 : ((mkPrecomp0 D H k a).cl.getD 0 ⟨[], 0, 0, 1, [], 0, 0⟩) = mkCL k a 4 := rfl
  have hcl5 : ((mkPrecomp0 D H k a).cl.getD 1 ⟨[], 0, 0, 1, [], 0, 0⟩) = mkCL k a 5 := rfl
  have hcl6 : ((mkPrecomp0 D H k a).cl.getD 2 ⟨[], 0, 0, 1, [], 0, 0⟩) = mkCL k a 6 := rfl
  have hcl7 : ((mkPrecomp0 D H k a).cl.getD 3 ⟨[], 0, 0, 1, [], 0, 0⟩) = mkCL k a 7 := rfl
  have hcl8 : ((mkPrecomp0 D H k a).cl.getD 4 ⟨[], 0, 0, 1, [], 0, 0⟩) = mkCL k a 8 := rfl
  rw [hcl4] at hok4
  rw [hcl5] at hok5
  have htdQ : (0 : ℚ) < (ch.t.den : ℚ) := by exact_mod_cast ch.t.den_pos
  have hthrdQ : (0 : ℚ) < (thr.den : ℚ) := by exact_mod_cast thr.den_pos
  have hargEq : ch.t * thr = ((ch.t.num.toNat * thr.num.toNat : ℕ) : ℚ) / ((ch.t.den * thr.den : ℕ) : ℚ) := by
    conv_lhs => rw [← rat_nonneg_eq_div (le_of_lt htPos), ← rat_nonneg_eq_div hthrNN]
    push_cast; ring
  have htthrLtQ : ch.t * thr < (2 : ℚ) ^ ch.sM := by
    rw [hargEq, div_lt_iff₀ (by positivity)]
    have hq : ((ch.t.num.toNat * thr.num.toNat : ℕ) : ℚ) < ((ch.t.den * thr.den * 2 ^ ch.sM : ℕ) : ℚ) := by
      exact_mod_cast htthrLt
    push_cast at hq ⊢
    linarith
  refine ⟨htthrLtQ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases isSplit4 <;> simp only [↓reduceIte, Bool.false_eq_true] at hsmDef ⊢
    · exact smDefNatOk_sound (by omega) (le_of_lt htPos) hmSmNN hpSmHi hpWLo5 hsmDef
    · exact smDefNatOk_sound (by omega) (le_of_lt htPos) hmSmNN hpSm3Hi hpWLo4 hsmDef
  · rcases hok4 with h | ⟨hm4nn, hle⟩; · exact Or.inl h
    · exact Or.inr ⟨hm4nn, nat_mul_le_of_div64 hm4nn (classLawNegMGF_le_clNegN hH (le_of_lt htPos)) hle⟩
  · rcases hok5 with h | ⟨hm6nn, hle⟩; · exact Or.inl h
    · exact Or.inr ⟨hm6nn, nat_mul_le_of_div64 hm6nn (classLawNegMGF_le_clNegN hH (le_of_lt htPos)) hle⟩
  · cases isCap5
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_true_eq] at hok678 ⊢
      rw [hcl6] at hok678
      rcases hok678.1.1 with h | ⟨hm7nn, hle⟩; · exact Or.inl h
      · exact Or.inr ⟨hm7nn, nat_mul_le_of_div64 hm7nn (classLawNegMGF_le_clNegN hH (le_of_lt htPos)) hle⟩
    · simp only [↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_true_eq] at hok678 ⊢
      rcases hok678.1.1 with h | hle; · exact Or.inl h
      · exact Or.inr ⟨by linarith, hle⟩
  · cases isCap5
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_true_eq] at hok678 ⊢
      rw [hcl7] at hok678
      rcases hok678.1.2 with h | ⟨hm8nn, hle⟩; · exact Or.inl h
      · exact Or.inr ⟨hm8nn, nat_mul_le_of_div64 hm8nn (classLawNegMGF_le_clNegN hH (le_of_lt htPos)) hle⟩
    · simp only [↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_true_eq] at hok678 ⊢
      rcases hok678.1.2 with h | hle; · exact Or.inl h
      · exact Or.inr ⟨by linarith, hle⟩
  · cases isCap5
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_true_eq] at hok678 ⊢
      rw [hcl8] at hok678
      rcases hok678.2 with h | ⟨hm9nn, hle⟩; · exact Or.inl h
      · exact Or.inr ⟨hm9nn, nat_mul_le_of_div64 hm9nn (classLawNegMGF_le_clNegN hH (le_of_lt htPos)) hle⟩
    · simp only [↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_true_eq] at hok678 ⊢
      rcases hok678.2 with h | hle; · exact Or.inl h
      · exact Or.inr ⟨by linarith, hle⟩
  · have hexp := expUp_le_expUpN 64 (Nat.mul_pos ch.t.den_pos thr.den_pos) (le_of_eq hargEq) htthrLt
    rw [← S64m1_eq, ← S64_eq, ← S64_cast] at hexp
    exact hexp

private theorem checkTail1_sound {D H b k a : ℕ} {isCap5 isHinge : Bool}
    {env : PoisEnvCert} {c : UCell} {thr : ℚ} {e : SlotCache} {ch : ChernoffLeaf}
    (hval : 0 ≤ ch.val) (hmode : ch.mode = 1)
    (hvalid : SlotValid D H b k a env isHinge e)
    (hmatch : matchSlot e 1 isCap5 c.1.isSome (n4OfQ c != 0) (c.2.1 != 0) (c.2.2.1 != 0) (c.2.2.2.1 != 0) (c.2.2.2.2 != 0) ch thr = true)
    (htail : checkTail1 b c isHinge e ch = true) :
    checkChernoffLeaf D H b k a 0 isCap5 env c thr isHinge ch = true := by
  unfold matchSlot at hmatch
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hmatch
  rcases hmatch with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hmodE, hcapE⟩, hspE⟩, hn4E⟩, hn5E⟩, hn6E⟩, hn7E⟩, hn8E⟩,
    hsME⟩, hjEE⟩, htE⟩, hthrE⟩, hmSmE⟩, hm4E⟩, hm6E⟩, hm7E⟩, hm8E⟩, hm9E⟩
  rcases hvalid with ⟨hmSmSp, hm4N, htPos, hthrNN, hmSmNN, hrest⟩
  simp only [hmodE, ↓reduceIte] at hrest
  rcases hrest with ⟨hmaxAll, hcl4, hcl5, hcl678, hsmEx, hok4, hok5, hok6, hok7, hok8, hexpEq⟩
  -- Rewrite SlotCache fields into ch / c fields
  rw [htE] at htPos hmaxAll hcl4 hcl5 hcl678 hsmEx hok4 hok5 hok6 hok7 hok8 hexpEq
  rw [hthrE] at hthrNN hexpEq
  rw [hmSmE] at hmSmSp hmSmNN hsmEx
  rw [hcapE] at hcl678 hok6 hok7 hok8
  rw [hspE] at hsmEx
  rw [hsME] at hmaxAll hcl4 hcl5 hcl678 hsmEx hok4 hok5 hok6 hok7 hok8
  rw [hjEE] at hexpEq
  have hm4_0 : n4OfQ c = 0 ∨ (0 ≤ ch.m4 ∧ e.m4N = qToN64Up ch.m4 ∧ classLawPosMGF D H k a 4 ch.sM ch.t ≤ ch.m4) := by
    by_cases h : n4OfQ c = 0
    · exact Or.inl h
    · right
      have hne : (n4OfQ c != 0) = true := bne_iff_ne.mpr h
      rw [hn4E, hne] at hm4N hok4
      have hmeq : e.m4 = ch.m4 := by simpa [hne] using hm4E
      rw [hmeq] at hm4N hok4
      exact ⟨(hok4.resolve_left (by decide)).1, hm4N.resolve_left (by decide), (hok4.resolve_left (by decide)).2⟩
  have hm6_0 : c.2.1 = 0 ∨ (0 ≤ ch.m6 ∧ classLawPosMGF D H k a 5 ch.sM ch.t ≤ ch.m6) := by
    by_cases h : c.2.1 = 0
    · exact Or.inl h
    · right
      have hne : (c.2.1 != 0) = true := bne_iff_ne.mpr h
      rw [hn5E, hne] at hok5
      have hmeq : e.m6 = ch.m6 := by simpa [hne] using hm6E
      rw [hmeq] at hok5
      exact hok5.resolve_left (by decide)
  have hm7_0 : c.2.2.1 = 0 ∨ (0 ≤ ch.m7 ∧ (if isCap5 then expUp (ch.t * yMMax D H k a 5) ch.sM 64 else classLawPosMGF D H k a 6 ch.sM ch.t) ≤ ch.m7) := by
    by_cases h : c.2.2.1 = 0
    · exact Or.inl h
    · right
      have hne : (c.2.2.1 != 0) = true := bne_iff_ne.mpr h
      rw [hn6E, hne] at hok6
      have hmeq : e.m7 = ch.m7 := by simpa [hne] using hm7E
      rw [hmeq] at hok6
      exact hok6.resolve_left (by decide)
  have hm8_0 : c.2.2.2.1 = 0 ∨ (0 ≤ ch.m8 ∧ (if isCap5 then expUp (ch.t * yMMax D H k a 5) ch.sM 64 else classLawPosMGF D H k a 7 ch.sM ch.t) ≤ ch.m8) := by
    by_cases h : c.2.2.2.1 = 0
    · exact Or.inl h
    · right
      have hne : (c.2.2.2.1 != 0) = true := bne_iff_ne.mpr h
      rw [hn7E, hne] at hok7
      have hmeq : e.m8 = ch.m8 := by simpa [hne] using hm8E
      rw [hmeq] at hok7
      exact hok7.resolve_left (by decide)
  have hm9_0 : c.2.2.2.2 = 0 ∨ (0 ≤ ch.m9 ∧ (if isCap5 then expUp (ch.t * yMMax D H k a 5) ch.sM 64 else classLawPosMGF D H k a 8 ch.sM ch.t) ≤ ch.m9) := by
    by_cases h : c.2.2.2.2 = 0
    · exact Or.inl h
    · right
      have hne : (c.2.2.2.2 != 0) = true := bne_iff_ne.mpr h
      rw [hn8E, hne] at hok8
      have hmeq : e.m9 = ch.m9 := by simpa [hne] using hm9E
      rw [hmeq] at hok8
      exact hok8.resolve_left (by decide)
  -- Bound mgfProd
  have hmp := mgfProdPair_spec hmSmNN hmSmSp
    (hm4_0.imp id fun h => ⟨h.1, h.2.1⟩)
    (hm6_0.imp id fun h => h.1) (hm7_0.imp id fun h => h.1)
    (hm8_0.imp id fun h => h.1) (hm9_0.imp id fun h => h.1)
  unfold checkTail1 at htail
  dsimp only at htail hmp
  set rhs := if isHinge then ch.val * ch.t else ch.val
  have hrhsNN : 0 ≤ rhs := by
    cases isHinge <;> simp only [rhs, ↓reduceIte, Bool.false_eq_true]
    · exact hval
    · exact mul_nonneg hval (le_of_lt htPos)
  have hS64 : (0 : ℚ) < (S64 : ℚ) := by rw [S64_cast]; positivity
  have hmpD : (0 : ℚ) < ((mgfProdPair b c e ch).2 : ℚ) := by exact_mod_cast hmp.1
  have hvd : (0 : ℚ) < (ch.val.den : ℚ) := by exact_mod_cast ch.val.den_pos
  have htd : (0 : ℚ) < (ch.t.den : ℚ) := by exact_mod_cast ch.t.den_pos
  have hmgfLe : ((mgfProdPair b c e ch).1 : ℚ) / ((mgfProdPair b c e ch).2 : ℚ) ≤
      rhs * expLow (if isHinge then ch.t * thr + 1 else ch.t * thr) ch.jE 64 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hexpEq hrhsNN)
    cases isHinge
    · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at htail
      simp only [rhs, Bool.false_eq_true, ↓reduceIte]
      rw [← rat_nonneg_eq_div hval]
      have htailQ : (((mgfProdPair b c e ch).1 * ch.val.den * S64 : ℕ) : ℚ) ≤
          ((ch.val.num.toNat * e.expVal * (mgfProdPair b c e ch).2 : ℕ) : ℚ) := by exact_mod_cast htail
      push_cast at htailQ
      rw [div_le_iff₀ hmpD]
      have hmul : ((mgfProdPair b c e ch).1 : ℚ) * (ch.val.den : ℚ) * (S64 : ℚ) ≤
          (ch.val.num.toNat : ℚ) / (ch.val.den : ℚ) * ((e.expVal : ℚ) / (S64 : ℚ)) * ((mgfProdPair b c e ch).2 : ℚ) *
            (ch.val.den : ℚ) * (S64 : ℚ) := by
        have heq : (ch.val.num.toNat : ℚ) / (ch.val.den : ℚ) * ((e.expVal : ℚ) / (S64 : ℚ)) * ((mgfProdPair b c e ch).2 : ℚ) *
            (ch.val.den : ℚ) * (S64 : ℚ) = (ch.val.num.toNat : ℚ) * (e.expVal : ℚ) * ((mgfProdPair b c e ch).2 : ℚ) := by
          field_simp
        linarith
      exact le_of_mul_le_mul_right (le_of_mul_le_mul_right hmul hS64) hvd
    · simp only [↓reduceIte, decide_eq_true_eq] at htail
      simp only [rhs, ↓reduceIte]
      rw [← rat_nonneg_eq_div hval, ← rat_nonneg_eq_div (le_of_lt htPos)]
      have htailQ : (((mgfProdPair b c e ch).1 * ch.val.den * ch.t.den * S64 : ℕ) : ℚ) ≤
          ((ch.val.num.toNat * ch.t.num.toNat * e.expVal * (mgfProdPair b c e ch).2 : ℕ) : ℚ) := by exact_mod_cast htail
      push_cast at htailQ
      rw [div_le_iff₀ hmpD]
      have hmul : ((mgfProdPair b c e ch).1 : ℚ) * (ch.val.den : ℚ) * (ch.t.den : ℚ) * (S64 : ℚ) ≤
          (ch.val.num.toNat : ℚ) / (ch.val.den : ℚ) * ((ch.t.num.toNat : ℚ) / (ch.t.den : ℚ)) *
            ((e.expVal : ℚ) / (S64 : ℚ)) * ((mgfProdPair b c e ch).2 : ℚ) *
            (ch.val.den : ℚ) * (ch.t.den : ℚ) * (S64 : ℚ) := by
        have heq : (ch.val.num.toNat : ℚ) / (ch.val.den : ℚ) * ((ch.t.num.toNat : ℚ) / (ch.t.den : ℚ)) *
            ((e.expVal : ℚ) / (S64 : ℚ)) * ((mgfProdPair b c e ch).2 : ℚ) *
            (ch.val.den : ℚ) * (ch.t.den : ℚ) * (S64 : ℚ) =
            (ch.val.num.toNat : ℚ) * (ch.t.num.toNat : ℚ) * (e.expVal : ℚ) * ((mgfProdPair b c e ch).2 : ℚ) := by
          field_simp
        linarith
      exact le_of_mul_le_mul_right (le_of_mul_le_mul_right (le_of_mul_le_mul_right hmul hS64) htd) hvd
  have hfinal := le_trans hmp.2 hmgfLe
  -- Assemble checkChernoffLeaf
  unfold checkChernoffLeaf
  dsimp only
  simp only [hmode, one_ne_zero, ↓reduceIte, decide_true, Bool.and_true,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, smCutQ, envPSmLo]
  refine ⟨hval, ⟨⟨⟨⟨⟨⟨⟨⟨?_, hmSmNN⟩, decide_eq_true hsmEx⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩⟩
  · refine ⟨⟨⟨htPos, hthrNN⟩, hmaxAll⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩
    · by_cases h : n4OfQ c = 0
      · exact Or.inl h
      · rw [hn4E, bne_iff_ne.mpr h] at hcl4; exact Or.inr (hcl4.resolve_left (by decide))
    · by_cases h : c.2.1 = 0
      · exact Or.inl h
      · rw [hn5E, bne_iff_ne.mpr h] at hcl5; exact Or.inr (hcl5.resolve_left (by decide))
    · cases isCap5
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcl678 ⊢
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · by_cases h : c.2.2.1 = 0
          · exact Or.inl h
          · rw [hn6E, bne_iff_ne.mpr h] at hcl678; exact Or.inr (hcl678.1.resolve_left (by decide))
        · by_cases h : c.2.2.2.1 = 0
          · exact Or.inl h
          · rw [hn7E, bne_iff_ne.mpr h] at hcl678; exact Or.inr (hcl678.2.1.resolve_left (by decide))
        · by_cases h : c.2.2.2.2 = 0
          · exact Or.inl h
          · rw [hn8E, bne_iff_ne.mpr h] at hcl678; exact Or.inr (hcl678.2.2.resolve_left (by decide))
      · simp only [↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcl678 ⊢
        rcases hcl678 with ⟨h6, h7, h8⟩ | hlt5
        · rw [hn6E] at h6; rw [hn7E] at h7; rw [hn8E] at h8
          simp only [bne_eq_false_iff_eq] at h6 h7 h8
          exact Or.inl ⟨⟨h6, h7⟩, h8⟩
        · exact Or.inr hlt5
  · exact hm4_0.imp id fun h => ⟨h.1, h.2.2⟩
  · exact hm6_0
  · exact hm7_0
  · exact hm8_0
  · exact hm9_0
  · cases isHinge <;> simp only [rhs, ↓reduceIte, Bool.false_eq_true] at hfinal ⊢
    · exact decide_eq_true hfinal
    · exact decide_eq_true hfinal

private theorem checkTail2_sound {D H b k a : ℕ} {isCap5 : Bool}
    {env : PoisEnvCert} {c : UCell} {thr : ℚ} {e : SlotCache} {ch : ChernoffLeaf}
    (hval : 0 ≤ ch.val) (hmode : ch.mode = 2)
    (hvalid : SlotValid D H b k a env true e)
    (hmatch : matchSlot e 2 isCap5 c.1.isSome (n4OfQ c != 0) (c.2.1 != 0) (c.2.2.1 != 0) (c.2.2.2.1 != 0) (c.2.2.2.2 != 0) ch thr = true)
    (htail : checkTail2 (mkPrecomp0 D H k a) b isCap5 (mkEnvFast (mkPrecomp0 D H k a) env) c thr e ch = true) :
    checkChernoffLeaf D H b k a 0 isCap5 env c thr true ch = true := by
  unfold matchSlot at hmatch
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hmatch
  rcases hmatch with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hmodE, hcapE⟩, hspE⟩, hn4E⟩, hn5E⟩, hn6E⟩, hn7E⟩, hn8E⟩,
    hsME⟩, hjEE⟩, htE⟩, hthrE⟩, hmSmE⟩, hm4E⟩, hm6E⟩, hm7E⟩, hm8E⟩, hm9E⟩
  rcases hvalid with ⟨hmSmSp, hm4N, htPos, hthrNN, hmSmNN, hrest⟩
  simp only [hmodE, OfNat.ofNat_ne_one, ↓reduceIte] at hrest
  rcases hrest with ⟨htthrLt, hsmDef, hok4, hok5, hok6, hok7, hok8, hexpLe⟩
  rw [htE] at htPos htthrLt hsmDef hok4 hok5 hok6 hok7 hok8 hexpLe
  rw [hthrE] at hthrNN htthrLt hexpLe
  rw [hmSmE] at hmSmSp hmSmNN hsmDef
  rw [hcapE] at hok6 hok7 hok8
  rw [hspE] at hsmDef
  rw [hsME] at htthrLt hexpLe
  rw [hjEE] at hok4 hok5 hok6 hok7 hok8
  have hm4_0 : n4OfQ c = 0 ∨ (0 ≤ ch.m4 ∧ e.m4N = qToN64Up ch.m4 ∧ classLawNegMGF D H k a 4 ch.jE ch.t ≤ ch.m4) := by
    by_cases h : n4OfQ c = 0
    · exact Or.inl h
    · right
      have hne : (n4OfQ c != 0) = true := bne_iff_ne.mpr h
      rw [hn4E, hne] at hm4N hok4
      have hmeq : e.m4 = ch.m4 := by simpa [hne] using hm4E
      rw [hmeq] at hm4N hok4
      exact ⟨(hok4.resolve_left (by decide)).1, hm4N.resolve_left (by decide), (hok4.resolve_left (by decide)).2⟩
  have hm6_0 : c.2.1 = 0 ∨ (0 ≤ ch.m6 ∧ classLawNegMGF D H k a 5 ch.jE ch.t ≤ ch.m6) := by
    by_cases h : c.2.1 = 0
    · exact Or.inl h
    · right
      have hne : (c.2.1 != 0) = true := bne_iff_ne.mpr h
      rw [hn5E, hne] at hok5
      have hmeq : e.m6 = ch.m6 := by simpa [hne] using hm6E
      rw [hmeq] at hok5
      exact hok5.resolve_left (by decide)
  have hm7_0 : c.2.2.1 = 0 ∨ (0 ≤ ch.m7 ∧ (if isCap5 then 1 else classLawNegMGF D H k a 6 ch.jE ch.t) ≤ ch.m7) := by
    by_cases h : c.2.2.1 = 0
    · exact Or.inl h
    · right
      have hne : (c.2.2.1 != 0) = true := bne_iff_ne.mpr h
      rw [hn6E, hne] at hok6
      have hmeq : e.m7 = ch.m7 := by simpa [hne] using hm7E
      rw [hmeq] at hok6
      exact hok6.resolve_left (by decide)
  have hm8_0 : c.2.2.2.1 = 0 ∨ (0 ≤ ch.m8 ∧ (if isCap5 then 1 else classLawNegMGF D H k a 7 ch.jE ch.t) ≤ ch.m8) := by
    by_cases h : c.2.2.2.1 = 0
    · exact Or.inl h
    · right
      have hne : (c.2.2.2.1 != 0) = true := bne_iff_ne.mpr h
      rw [hn7E, hne] at hok7
      have hmeq : e.m8 = ch.m8 := by simpa [hne] using hm8E
      rw [hmeq] at hok7
      exact hok7.resolve_left (by decide)
  have hm9_0 : c.2.2.2.2 = 0 ∨ (0 ≤ ch.m9 ∧ (if isCap5 then 1 else classLawNegMGF D H k a 8 ch.jE ch.t) ≤ ch.m9) := by
    by_cases h : c.2.2.2.2 = 0
    · exact Or.inl h
    · right
      have hne : (c.2.2.2.2 != 0) = true := bne_iff_ne.mpr h
      rw [hn8E, hne] at hok8
      have hmeq : e.m9 = ch.m9 := by simpa [hne] using hm9E
      rw [hmeq] at hok8
      exact hok8.resolve_left (by decide)
  have hmp := mgfProdPair_spec hmSmNN hmSmSp
    (hm4_0.imp id fun h => ⟨h.1, h.2.1⟩)
    (hm6_0.imp id fun h => h.1) (hm7_0.imp id fun h => h.1)
    (hm8_0.imp id fun h => h.1) (hm9_0.imp id fun h => h.1)
  unfold checkTail2 at htail
  simp only [Bool.and_eq_true, decide_eq_true_eq] at htail
  rcases htail with ⟨⟨hnegNN, htailIneq⟩, hvalIneq⟩
  rw [cellMeanHiFast_eq] at hvalIneq
  set rhs := ch.negVal * ch.t * eLowQ
  have hrhsNN : 0 ≤ rhs := mul_nonneg (mul_nonneg hnegNN (le_of_lt htPos)) (by unfold eLowQ; positivity)
  have hS64 : (0 : ℚ) < (S64 : ℚ) := by rw [S64_cast]; positivity
  have hmpD : (0 : ℚ) < ((mgfProdPair b c e ch).2 : ℚ) := by exact_mod_cast hmp.1
  have hrhsD : (0 : ℚ) < (rhs.den : ℚ) := by exact_mod_cast rhs.den_pos
  have hpowNN : ∀ (q : ℚ) (k : ℕ), (k = 0 ∨ 0 ≤ q) → 0 ≤ if k = 0 then 1 else q ^ k := by
    intro q k h
    split_ifs with hk
    · exact zero_le_one
    · exact pow_nonneg (h.resolve_left hk) k
  have hmpNN : 0 ≤ (if n4OfQ c = 0 then 1 else powUpQ 64 ch.m4 (n4OfQ c)) *
      (if c.2.1 = 0 then 1 else ch.m6 ^ c.2.1) *
      (if c.2.2.1 = 0 then 1 else ch.m7 ^ c.2.2.1) *
      (if c.2.2.2.1 = 0 then 1 else ch.m8 ^ c.2.2.2.1) *
      (if c.2.2.2.2 = 0 then 1 else ch.m9 ^ c.2.2.2.2) *
      powUpQ 64 ch.mSm (2 ^ b - cellSumQ c) := by
    apply mul_nonneg _ (powUpGo_nonneg 64 32 _ hmSmNN)
    apply mul_nonneg _ (hpowNN ch.m9 c.2.2.2.2 (hm9_0.imp id fun h => h.1))
    apply mul_nonneg _ (hpowNN ch.m8 c.2.2.2.1 (hm8_0.imp id fun h => h.1))
    apply mul_nonneg _ (hpowNN ch.m7 c.2.2.1 (hm7_0.imp id fun h => h.1))
    apply mul_nonneg _ (hpowNN ch.m6 c.2.1 (hm6_0.imp id fun h => h.1))
    rcases hm4_0 with h | h
    · simp [h]
    · split_ifs; · exact zero_le_one
      · exact powUpGo_nonneg 64 32 _ h.1
  have hprodLe : expUp (ch.t * thr) ch.sM 64 *
      ((if n4OfQ c = 0 then 1 else powUpQ 64 ch.m4 (n4OfQ c)) *
        (if c.2.1 = 0 then 1 else ch.m6 ^ c.2.1) *
        (if c.2.2.1 = 0 then 1 else ch.m7 ^ c.2.2.1) *
        (if c.2.2.2.1 = 0 then 1 else ch.m8 ^ c.2.2.2.1) *
        (if c.2.2.2.2 = 0 then 1 else ch.m9 ^ c.2.2.2.2) *
        powUpQ 64 ch.mSm (2 ^ b - cellSumQ c)) ≤ rhs := by
    have h1 := mul_le_mul hexpLe hmp.2 hmpNN (by positivity)
    have h2 : (e.expVal : ℚ) / (S64 : ℚ) * (((mgfProdPair b c e ch).1 : ℚ) / ((mgfProdPair b c e ch).2 : ℚ)) ≤ rhs := by
      have hnd : (0 : ℚ) < (ch.negVal.den : ℚ) := by exact_mod_cast ch.negVal.den_pos
      have htd : (0 : ℚ) < (ch.t.den : ℚ) := by exact_mod_cast ch.t.den_pos
      have heqR : rhs = ((ch.negVal.num.toNat * ch.t.num.toNat * 27182818283 : ℕ) : ℚ) /
          ((ch.negVal.den * ch.t.den * 10000000000 : ℕ) : ℚ) := by
        simp only [rhs, eLowQ]
        conv_lhs => rw [← rat_nonneg_eq_div hnegNN, ← rat_nonneg_eq_div (le_of_lt htPos)]
        push_cast; norm_num; ring
      rw [heqR]
      have htailQ : ((e.expVal * (mgfProdPair b c e ch).1 * ch.negVal.den * ch.t.den * 10000000000 : ℕ) : ℚ) ≤
          ((ch.negVal.num.toNat * ch.t.num.toNat * 27182818283 * S64 * (mgfProdPair b c e ch).2 : ℕ) : ℚ) := by
        exact_mod_cast htailIneq
      push_cast at htailQ
      have hdiv : (e.expVal : ℚ) / (S64 : ℚ) * (((mgfProdPair b c e ch).1 : ℚ) / ((mgfProdPair b c e ch).2 : ℚ)) =
          (e.expVal : ℚ) * ((mgfProdPair b c e ch).1 : ℚ) / ((S64 : ℚ) * ((mgfProdPair b c e ch).2 : ℚ)) := by ring
      rw [hdiv, div_le_div_iff₀ (mul_pos hS64 hmpD) (by positivity)]
      push_cast; linarith
    exact le_trans h1 h2
  unfold checkChernoffLeaf
  dsimp only
  simp only [hmode, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, decide_true, Bool.and_true,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, smCutQ, envPSmHi]
  exact ⟨hval, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨htPos, hthrNN⟩, hmSmNN⟩, decide_eq_true hsmDef⟩,
    hm4_0.imp id fun h => ⟨h.1, h.2.2⟩⟩, hm6_0⟩, hm7_0⟩, hm8_0⟩, hm9_0⟩,
    hnegNN⟩, htthrLt⟩, hprodLe⟩, hvalIneq⟩⟩

private theorem checkLeafSlot_sound {D H b k a : ℕ} {isCap5 isHinge : Bool}
    {env : PoisEnvCert} {c : UCell} {thr : ℚ} {ch : ChernoffLeaf} {slot slot' : Option SlotCache}
    (hH : D - H ≤ a * k) (hk4 : 4 ≤ k)
    (hokNN : (mkEnvFast (mkPrecomp0 D H k a) env).okNonneg = true)
    (hslot : ∀ e, slot = some e → SlotValid D H b k a env isHinge e)
    (hok : checkLeafSlot D H b k a (mkPrecomp0 D H k a) isCap5 env (mkEnvFast (mkPrecomp0 D H k a) env) c thr isHinge ch slot = (true, slot')) :
    checkChernoffLeaf D H b k a 0 isCap5 env c thr isHinge ch = true ∧
    (∀ e, slot' = some e → SlotValid D H b k a env isHinge e) := by
  unfold checkLeafSlot at hok
  dsimp only at hok
  by_cases hval : 0 ≤ ch.val
  · simp only [hval, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases hm0 : ch.mode = 0
    · simp only [hm0, beq_self_eq_true, ↓reduceIte] at hok
      cases isHinge <;> simp only [↓reduceIte, Bool.false_eq_true, Prod.mk.injEq] at hok
      · rcases hok with ⟨h1, rfl⟩
        exact ⟨by unfold checkChernoffLeaf; simp [hm0, hval, h1], hslot⟩
      · rcases hok with ⟨h1, rfl⟩
        rw [cellMeanHiFast_eq] at h1
        exact ⟨by unfold checkChernoffLeaf; simp [hm0, hval, h1], hslot⟩
    · have hbm0 : (ch.mode == 0) = false := beq_false_of_ne hm0
      simp only [hbm0, Bool.false_eq_true, ↓reduceIte] at hok
      by_cases hm1 : ch.mode = 1
      · simp only [hm1, beq_self_eq_true, ↓reduceIte] at hok
        cases hhit : (match slot with
          | some e => if matchSlot e 1 isCap5 c.1.isSome (n4OfQ c != 0) (c.2.1 != 0) (c.2.2.1 != 0) (c.2.2.2.1 != 0) (c.2.2.2.2 != 0) ch thr then some e else none
          | none => none) with
        | some e =>
          simp only [hhit, Prod.mk.injEq] at hok
          rcases hok with ⟨htail, rfl⟩
          have ⟨hse, hme⟩ : slot = some e ∧ matchSlot e 1 isCap5 c.1.isSome (n4OfQ c != 0) (c.2.1 != 0) (c.2.2.1 != 0) (c.2.2.2.1 != 0) (c.2.2.2.2 != 0) ch thr = true := by
            cases hs : slot with
            | none => simp [hs] at hhit
            | some e0 =>
              simp only [hs] at hhit
              split_ifs at hhit with hm
              injection hhit with he; subst he; exact ⟨rfl, hm⟩
          exact ⟨checkTail1_sound hval hm1 (hslot e hse) hme htail, hslot⟩
        | none =>
          simp only [hhit] at hok
          cases hb : buildSlot1 (mkPrecomp0 D H k a) b isCap5 c.1.isSome (n4OfQ c != 0) (c.2.1 != 0) (c.2.2.1 != 0) (c.2.2.2.1 != 0) (c.2.2.2.2 != 0) (mkEnvFast (mkPrecomp0 D H k a) env) thr isHinge ch with
          | none => simp [hb] at hok
          | some e =>
            simp only [hb, Prod.mk.injEq] at hok
            rcases hok with ⟨htail, rfl⟩
            have ⟨hv, hm⟩ := buildSlot1_valid hH hk4 hokNN hb
            refine ⟨checkTail1_sound hval hm1 hv hm htail, fun e' he' => ?_⟩
            injection he' with heq; subst heq; exact hv
      · have hbm1 : (ch.mode == 1) = false := beq_false_of_ne hm1
        simp only [hbm1, Bool.false_eq_true, ↓reduceIte] at hok
        by_cases hm2 : (ch.mode == 2 && isHinge) = true
        · simp only [hm2, ↓reduceIte] at hok
          have ⟨hm2Eq, hHinge⟩ : ch.mode = 2 ∧ isHinge = true := by
            simp only [Bool.and_eq_true, beq_iff_eq] at hm2; exact hm2
          subst hHinge
          cases hhit : (match slot with
            | some e => if matchSlot e 2 isCap5 c.1.isSome (n4OfQ c != 0) (c.2.1 != 0) (c.2.2.1 != 0) (c.2.2.2.1 != 0) (c.2.2.2.2 != 0) ch thr then some e else none
            | none => none) with
          | some e =>
            simp only [hhit, Prod.mk.injEq] at hok
            rcases hok with ⟨htail, rfl⟩
            have ⟨hse, hme⟩ : slot = some e ∧ matchSlot e 2 isCap5 c.1.isSome (n4OfQ c != 0) (c.2.1 != 0) (c.2.2.1 != 0) (c.2.2.2.1 != 0) (c.2.2.2.2 != 0) ch thr = true := by
              cases hs : slot with
              | none => simp [hs] at hhit
              | some e0 =>
                simp only [hs] at hhit
                split_ifs at hhit with hm
                injection hhit with he; subst he; exact ⟨rfl, hm⟩
            exact ⟨checkTail2_sound hval hm2Eq (hslot e hse) hme htail, hslot⟩
          | none =>
            simp only [hhit] at hok
            cases hb : buildSlot2 (mkPrecomp0 D H k a) b isCap5 c.1.isSome (n4OfQ c != 0) (c.2.1 != 0) (c.2.2.1 != 0) (c.2.2.2.1 != 0) (c.2.2.2.2 != 0) (mkEnvFast (mkPrecomp0 D H k a) env) thr ch with
            | none => simp [hb] at hok
            | some e =>
              simp only [hb, Prod.mk.injEq] at hok
              rcases hok with ⟨htail, rfl⟩
              have ⟨hv, hm⟩ := buildSlot2_valid (isHinge := true) hH hokNN hb
              refine ⟨checkTail2_sound hval hm2Eq hv hm htail, fun e' he' => ?_⟩
              injection he' with heq; subst heq; exact hv
        · rw [show (ch.mode == 2 && isHinge) = false from Bool.eq_false_iff.mpr hm2] at hok
          simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hok
          rcases hok with ⟨h1, rfl⟩
          exact ⟨h1, hslot⟩
  · simp only [hval, decide_false, Bool.not_false, ↓reduceIte, Prod.mk.injEq, Bool.false_eq_true, false_and] at hok

private theorem findSlot_spec {mode : ℕ} {isCap5 isSplit4 n4 n5 n6 n7 n8 : Bool}
    {ch : ChernoffLeaf} {thr : ℚ} :
    ∀ {slots : List SlotCache} {e : SlotCache},
      findSlot mode isCap5 isSplit4 n4 n5 n6 n7 n8 ch thr slots = some e →
      e ∈ slots ∧ matchSlot e mode isCap5 isSplit4 n4 n5 n6 n7 n8 ch thr = true
  | [], _, h => by simp [findSlot] at h
  | e0 :: rest, e, h => by
      unfold findSlot at h
      split_ifs at h with hm
      · injection h with he; subst he; exact ⟨List.mem_cons_self .., hm⟩
      · have ⟨hmem, hms⟩ := findSlot_spec h
        exact ⟨List.mem_cons_of_mem _ hmem, hms⟩

private theorem insertSlot4_mem {e x : SlotCache} {slots : List SlotCache}
    (h : x ∈ insertSlot4 e slots) : x = e ∨ x ∈ slots := by
  match slots with
  | [a, b, c, d] =>
      simp only [insertSlot4, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      rcases h with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | [] => simpa [insertSlot4] using h
  | [_] => simpa [insertSlot4] using h
  | [_, _] => simpa [insertSlot4] using h
  | [_, _, _] => simpa [insertSlot4] using h
  | _ :: _ :: _ :: _ :: _ :: _ => simpa [insertSlot4] using h

private theorem checkLeafSlotList_sound {D H b k a : ℕ} {isCap5 isHinge : Bool}
    {env : PoisEnvCert} {c : UCell} {thr : ℚ} {ch : ChernoffLeaf} {slots slots' : List SlotCache}
    (hH : D - H ≤ a * k) (hk4 : 4 ≤ k)
    (hokNN : (mkEnvFast (mkPrecomp0 D H k a) env).okNonneg = true)
    (hslots : ∀ e ∈ slots, SlotValid D H b k a env isHinge e)
    (hok : checkLeafSlotList D H b k a (mkPrecomp0 D H k a) isCap5 env (mkEnvFast (mkPrecomp0 D H k a) env) c thr isHinge ch slots = (true, slots')) :
    checkChernoffLeaf D H b k a 0 isCap5 env c thr isHinge ch = true ∧
    (∀ e ∈ slots', SlotValid D H b k a env isHinge e) := by
  unfold checkLeafSlotList at hok
  dsimp only at hok
  by_cases hval : 0 ≤ ch.val
  · simp only [hval, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases hm0 : ch.mode = 0
    · simp only [hm0, beq_self_eq_true, ↓reduceIte] at hok
      cases isHinge <;> simp only [↓reduceIte, Bool.false_eq_true, Prod.mk.injEq] at hok
      · rcases hok with ⟨h1, rfl⟩
        exact ⟨by unfold checkChernoffLeaf; simp [hm0, hval, h1], hslots⟩
      · rcases hok with ⟨h1, rfl⟩
        rw [cellMeanHiFast_eq] at h1
        exact ⟨by unfold checkChernoffLeaf; simp [hm0, hval, h1], hslots⟩
    · have hbm0 : (ch.mode == 0) = false := beq_false_of_ne hm0
      simp only [hbm0, Bool.false_eq_true, ↓reduceIte] at hok
      by_cases hm1 : ch.mode = 1
      · simp only [hm1, beq_self_eq_true, ↓reduceIte] at hok
        cases hhit : findSlot 1 isCap5 c.1.isSome (n4OfQ c != 0) (c.2.1 != 0) (c.2.2.1 != 0) (c.2.2.2.1 != 0) (c.2.2.2.2 != 0) ch thr slots with
        | some e =>
          simp only [hhit, Prod.mk.injEq] at hok
          rcases hok with ⟨htail, rfl⟩
          have ⟨hmem, hme⟩ := findSlot_spec hhit
          exact ⟨checkTail1_sound hval hm1 (hslots e hmem) hme htail, hslots⟩
        | none =>
          simp only [hhit] at hok
          cases hb : buildSlot1 (mkPrecomp0 D H k a) b isCap5 c.1.isSome (n4OfQ c != 0) (c.2.1 != 0) (c.2.2.1 != 0) (c.2.2.2.1 != 0) (c.2.2.2.2 != 0) (mkEnvFast (mkPrecomp0 D H k a) env) thr isHinge ch with
          | none => simp [hb] at hok
          | some e =>
            simp only [hb, Prod.mk.injEq] at hok
            rcases hok with ⟨htail, rfl⟩
            have ⟨hv, hm⟩ := buildSlot1_valid hH hk4 hokNN hb
            refine ⟨checkTail1_sound hval hm1 hv hm htail, fun e' he' => ?_⟩
            rcases insertSlot4_mem he' with rfl | hmem
            · exact hv
            · exact hslots e' hmem
      · have hbm1 : (ch.mode == 1) = false := beq_false_of_ne hm1
        simp only [hbm1, Bool.false_eq_true, ↓reduceIte] at hok
        by_cases hm2 : (ch.mode == 2 && isHinge) = true
        · simp only [hm2, ↓reduceIte] at hok
          have ⟨hm2Eq, hHinge⟩ : ch.mode = 2 ∧ isHinge = true := by
            simp only [Bool.and_eq_true, beq_iff_eq] at hm2; exact hm2
          subst hHinge
          cases hhit : findSlot 2 isCap5 c.1.isSome (n4OfQ c != 0) (c.2.1 != 0) (c.2.2.1 != 0) (c.2.2.2.1 != 0) (c.2.2.2.2 != 0) ch thr slots with
          | some e =>
            simp only [hhit, Prod.mk.injEq] at hok
            rcases hok with ⟨htail, rfl⟩
            have ⟨hmem, hme⟩ := findSlot_spec hhit
            exact ⟨checkTail2_sound hval hm2Eq (hslots e hmem) hme htail, hslots⟩
          | none =>
            simp only [hhit] at hok
            cases hb : buildSlot2 (mkPrecomp0 D H k a) b isCap5 c.1.isSome (n4OfQ c != 0) (c.2.1 != 0) (c.2.2.1 != 0) (c.2.2.2.1 != 0) (c.2.2.2.2 != 0) (mkEnvFast (mkPrecomp0 D H k a) env) thr ch with
            | none => simp [hb] at hok
            | some e =>
              simp only [hb, Prod.mk.injEq] at hok
              rcases hok with ⟨htail, rfl⟩
              have ⟨hv, hm⟩ := buildSlot2_valid (isHinge := true) hH hokNN hb
              refine ⟨checkTail2_sound hval hm2Eq hv hm htail, fun e' he' => ?_⟩
              rcases insertSlot4_mem he' with rfl | hmem
              · exact hv
              · exact hslots e' hmem
        · rw [show (ch.mode == 2 && isHinge) = false from Bool.eq_false_iff.mpr hm2] at hok
          simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hok
          rcases hok with ⟨h1, rfl⟩
          exact ⟨h1, hslots⟩
  · simp only [hval, decide_false, Bool.not_false, ↓reduceIte, Prod.mk.injEq, Bool.false_eq_true, false_and] at hok

def Cache5Valid (D H b k a : ℕ) (env : PoisEnvCert) (isHinge : Bool) (ca : Cache5) : Prop :=
  (∀ e ∈ ca.leaf, SlotValid D H b k a env isHinge e) ∧
  (∀ e, ca.b0 = some e → SlotValid D H b k a env isHinge e) ∧
  (∀ e, ca.b1 = some e → SlotValid D H b k a env isHinge e) ∧
  (∀ e, ca.b2 = some e → SlotValid D H b k a env isHinge e) ∧
  (∀ e, ca.b3 = some e → SlotValid D H b k a env isHinge e)

private theorem checkCertFast5_sound {D H b k a : ℕ} {isCap5 isHinge : Bool}
    {env : PoisEnvCert} {thr : ℚ} {c : UCell} {cc : ChernoffCert} {ca ca' : Cache5}
    (hH : D - H ≤ a * k) (hk4 : 4 ≤ k)
    (hokNN : (mkEnvFast (mkPrecomp0 D H k a) env).okNonneg = true)
    (hca : Cache5Valid D H b k a env isHinge ca)
    (hok : checkCertFast5 D H b k a (mkPrecomp0 D H k a) isCap5 env (mkEnvFast (mkPrecomp0 D H k a) env) thr
      (decide (thr ≤ ((mkPrecomp0 D H k a).y5_0_nat : ℚ) / ((mkPrecomp0 D H k a).scDen : ℚ)))
      (decide (thr ≤ ((mkPrecomp0 D H k a).y5_1_nat : ℚ) / ((mkPrecomp0 D H k a).scDen : ℚ)))
      (decide (thr ≤ ((mkPrecomp0 D H k a).y5_2_nat : ℚ) / ((mkPrecomp0 D H k a).scDen : ℚ)))
      (decide (thr ≤ ((mkPrecomp0 D H k a).y5_3_nat : ℚ) / ((mkPrecomp0 D H k a).scDen : ℚ)))
      (((mkPrecomp0 D H k a).y5_0_nat : ℚ) / ((mkPrecomp0 D H k a).scDen : ℚ))
      (((mkPrecomp0 D H k a).y5_1_nat : ℚ) / ((mkPrecomp0 D H k a).scDen : ℚ))
      (((mkPrecomp0 D H k a).y5_2_nat : ℚ) / ((mkPrecomp0 D H k a).scDen : ℚ))
      (((mkPrecomp0 D H k a).y5_3_nat : ℚ) / ((mkPrecomp0 D H k a).scDen : ℚ))
      (thr - ((mkPrecomp0 D H k a).y5_0_nat : ℚ) / ((mkPrecomp0 D H k a).scDen : ℚ))
      (thr - ((mkPrecomp0 D H k a).y5_1_nat : ℚ) / ((mkPrecomp0 D H k a).scDen : ℚ))
      (thr - ((mkPrecomp0 D H k a).y5_2_nat : ℚ) / ((mkPrecomp0 D H k a).scDen : ℚ))
      (thr - ((mkPrecomp0 D H k a).y5_3_nat : ℚ) / ((mkPrecomp0 D H k a).scDen : ℚ))
      isHinge c cc ca = (true, ca')) :
    checkChernoff D H b k a 0 isCap5 env c thr isHinge cc = true ∧
    Cache5Valid D H b k a env isHinge ca' := by
  cases cc with
  | leaf ch =>
      unfold checkCertFast5 at hok
      dsimp only at hok
      cases hlf : checkLeafSlotList D H b k a (mkPrecomp0 D H k a) isCap5 env (mkEnvFast (mkPrecomp0 D H k a) env) c thr isHinge ch ca.leaf with
      | mk ok sl =>
        rw [hlf] at hok
        simp only [Prod.mk.injEq] at hok
        rcases hok with ⟨rfl, rfl⟩
        have ⟨h1, h2⟩ := checkLeafSlotList_sound hH hk4 hokNN hca.1 hlf
        exact ⟨h1, ⟨h2, hca.2⟩⟩
  | split5 s0 s1 s2 s3 val =>
      unfold checkCertFast5 at hok
      dsimp only at hok
      have ⟨hhdr, hok⟩ := ite_not_false_pair hok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hhdr
      rcases hhdr with ⟨⟨⟨⟨⟨hc1, hc2⟩, hc3⟩, hc4⟩, hthrNN⟩, hvalNN⟩
      have hsc : (2 : ℚ) ^ (D - H) / (2 ^ a : ℚ) ^ k = 1 / ((2 ^ (a * k - (D - H)) : ℕ) : ℚ) := sc_eq_inv_scDen hH
      have hyEq : ∀ w : ℕ, (lawY k 5 w 0 : ℚ) * ((2 : ℚ) ^ (D - H) / (2 ^ a : ℚ) ^ k) =
          (lawY k 5 w 0 : ℚ) / ((mkPrecomp0 D H k a).scDen : ℚ) := by
        intro w; simp only [mkPrecomp0, hsc]; ring
      -- Helper for each bucket checkBucketFast5
      have hbucket : ∀ (w : ℕ) (sw : ChernoffLeaf) (sl sl' : Option SlotCache),
          (∀ e, sl = some e → SlotValid D H b k a env isHinge e) →
          checkBucketFast5 D H b k a (mkPrecomp0 D H k a) env (mkEnvFast (mkPrecomp0 D H k a) env)
            (c.1, 0, 0, 0, 0) thr isHinge
            (decide (thr ≤ (lawY k 5 w 0 : ℚ) / ((mkPrecomp0 D H k a).scDen : ℚ)))
            ((lawY k 5 w 0 : ℚ) / ((mkPrecomp0 D H k a).scDen : ℚ))
            (thr - (lawY k 5 w 0 : ℚ) / ((mkPrecomp0 D H k a).scDen : ℚ)) sw sl = (true, sl') →
          0 ≤ sw.val ∧
          (decide (0 ≤ sw.val) &&
           if thr ≤ (lawY k 5 w 0 : ℚ) * ((2 : ℚ) ^ (D - H) / (2 ^ a : ℚ) ^ k) then
             if isHinge then decide (((lawY k 5 w 0 : ℚ) * ((2 : ℚ) ^ (D - H) / (2 ^ a : ℚ) ^ k) - thr) +
               cellMeanHi D H b k a 0 env (c.1, 0, 0, 0, 0) ≤ sw.val)
             else decide (1 ≤ sw.val)
           else checkChernoffLeaf D H b k a 0 false env (c.1, 0, 0, 0, 0)
             (thr - (lawY k 5 w 0 : ℚ) * ((2 : ℚ) ^ (D - H) / (2 ^ a : ℚ) ^ k)) isHinge sw) = true ∧
          (∀ e, sl' = some e → SlotValid D H b k a env isHinge e) := by
        intro w sw sl sl' hsl hbk
        unfold checkBucketFast5 at hbk
        rw [hyEq w]
        by_cases hsw : 0 ≤ sw.val
        · simp only [hsw, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and] at hbk ⊢
          by_cases hle : thr ≤ (lawY k 5 w 0 : ℚ) / ((mkPrecomp0 D H k a).scDen : ℚ)
          · simp only [hle, decide_true, ↓reduceIte] at hbk ⊢
            cases isHinge <;> simp only [↓reduceIte, Bool.false_eq_true, Prod.mk.injEq] at hbk ⊢
            · rcases hbk with ⟨h1, rfl⟩; exact ⟨trivial, h1, hsl⟩
            · rcases hbk with ⟨h1, rfl⟩
              rw [cellMeanHiFast_eq] at h1
              have hcm : cellMeanHiCap5 D H b k a 0 false env (c.1, 0, 0, 0, 0) =
                  cellMeanHi D H b k a 0 env (c.1, 0, 0, 0, 0) := by
                unfold cellMeanHiCap5 cellMeanHi; simp
              rw [hcm] at h1
              exact ⟨trivial, h1, hsl⟩
          · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte] at hbk ⊢
            have ⟨h1, h2⟩ := checkLeafSlot_sound hH hk4 hokNN hsl hbk
            exact ⟨trivial, h1, h2⟩
        · simp only [hsw, decide_false, Bool.not_false, ↓reduceIte, Prod.mk.injEq, Bool.false_eq_true, false_and] at hbk
      -- Extract the 4 bucket results sequentially
      cases hb0_def : checkBucketFast5 D H b k a (mkPrecomp0 D H k a) env (mkEnvFast (mkPrecomp0 D H k a) env)
        (c.1, 0, 0, 0, 0) thr isHinge
        (decide (thr ≤ ((mkPrecomp0 D H k a).y5_0_nat : ℚ) / ((mkPrecomp0 D H k a).scDen : ℚ)))
        (((mkPrecomp0 D H k a).y5_0_nat : ℚ) / ((mkPrecomp0 D H k a).scDen : ℚ))
        (thr - ((mkPrecomp0 D H k a).y5_0_nat : ℚ) / ((mkPrecomp0 D H k a).scDen : ℚ)) s0 ca.b0 with
      | mk ok0 b0 =>
      rw [hb0_def] at hok
      cases ok0
      · simp at hok
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      cases hb1_def : checkBucketFast5 D H b k a (mkPrecomp0 D H k a) env (mkEnvFast (mkPrecomp0 D H k a) env)
        (c.1, 0, 0, 0, 0) thr isHinge
        (decide (thr ≤ ((mkPrecomp0 D H k a).y5_1_nat : ℚ) / ((mkPrecomp0 D H k a).scDen : ℚ)))
        (((mkPrecomp0 D H k a).y5_1_nat : ℚ) / ((mkPrecomp0 D H k a).scDen : ℚ))
        (thr - ((mkPrecomp0 D H k a).y5_1_nat : ℚ) / ((mkPrecomp0 D H k a).scDen : ℚ)) s1 ca.b1 with
      | mk ok1 b1 =>
      rw [hb1_def] at hok
      cases ok1
      · simp at hok
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      cases hb2_def : checkBucketFast5 D H b k a (mkPrecomp0 D H k a) env (mkEnvFast (mkPrecomp0 D H k a) env)
        (c.1, 0, 0, 0, 0) thr isHinge
        (decide (thr ≤ ((mkPrecomp0 D H k a).y5_2_nat : ℚ) / ((mkPrecomp0 D H k a).scDen : ℚ)))
        (((mkPrecomp0 D H k a).y5_2_nat : ℚ) / ((mkPrecomp0 D H k a).scDen : ℚ))
        (thr - ((mkPrecomp0 D H k a).y5_2_nat : ℚ) / ((mkPrecomp0 D H k a).scDen : ℚ)) s2 ca.b2 with
      | mk ok2 b2 =>
      rw [hb2_def] at hok
      cases ok2
      · simp at hok
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      cases hb3_def : checkBucketFast5 D H b k a (mkPrecomp0 D H k a) env (mkEnvFast (mkPrecomp0 D H k a) env)
        (c.1, 0, 0, 0, 0) thr isHinge
        (decide (thr ≤ ((mkPrecomp0 D H k a).y5_3_nat : ℚ) / ((mkPrecomp0 D H k a).scDen : ℚ)))
        (((mkPrecomp0 D H k a).y5_3_nat : ℚ) / ((mkPrecomp0 D H k a).scDen : ℚ))
        (thr - ((mkPrecomp0 D H k a).y5_3_nat : ℚ) / ((mkPrecomp0 D H k a).scDen : ℚ)) s3 ca.b3 with
      | mk ok3 b3 =>
      rw [hb3_def] at hok
      cases ok3
      · simp at hok
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hok
      rcases hok with ⟨hsumOk, rfl⟩
      have ⟨hs0nn, hs0ok, hb0v⟩ := hbucket 0 s0 ca.b0 b0 hca.2.1 hb0_def
      have ⟨hs1nn, hs1ok, hb1v⟩ := hbucket 1 s1 ca.b1 b1 hca.2.2.1 hb1_def
      have ⟨hs2nn, hs2ok, hb2v⟩ := hbucket 2 s2 ca.b2 b2 hca.2.2.2.1 hb2_def
      have ⟨hs3nn, hs3ok, hb3v⟩ := hbucket 3 s3 ca.b3 b3 hca.2.2.2.2 hb3_def
      -- Lift pure-Nat split5 weighted sum inequality to ℚ
      rw [decide_eq_true_eq] at hsumOk
      have hsumQ : ((lawWt k a 5 0 0 : ℚ) * s0.val +
          ((lawWt k a 5 1 0 + lawWt k a 5 1 1 : ℕ) : ℚ) * s1.val +
          ((lawWt k a 5 2 0 + lawWt k a 5 2 1 + lawWt k a 5 2 2 : ℕ) : ℚ) * s2.val +
          (((2 ^ a) ^ (5 * k) - lawMass k a 5 3 : ℕ) : ℚ) * s3.val) /
          ((2 ^ a : ℚ) ^ (5 * k)) ≤ val := by
        rw [← rat_nonneg_eq_div hs0nn, ← rat_nonneg_eq_div hs1nn,
            ← rat_nonneg_eq_div hs2nn, ← rat_nonneg_eq_div hs3nn, ← rat_nonneg_eq_div hvalNN]
        have hd0 : (0 : ℚ) < s0.val.den := by exact_mod_cast s0.val.den_pos
        have hd1 : (0 : ℚ) < s1.val.den := by exact_mod_cast s1.val.den_pos
        have hd2 : (0 : ℚ) < s2.val.den := by exact_mod_cast s2.val.den_pos
        have hd3 : (0 : ℚ) < s3.val.den := by exact_mod_cast s3.val.den_pos
        have hdv : (0 : ℚ) < val.den := by exact_mod_cast val.den_pos
        have hden5Pos : (0 : ℚ) < ((2 ^ a : ℚ) ^ (5 * k)) := by positivity
        have hsumNatQ : (((lawWt k a 5 0 0 * s0.val.num.toNat * (s1.val.den * s2.val.den * s3.val.den) +
            (lawWt k a 5 1 0 + lawWt k a 5 1 1) * s1.val.num.toNat * (s0.val.den * s2.val.den * s3.val.den) +
            (lawWt k a 5 2 0 + lawWt k a 5 2 1 + lawWt k a 5 2 2) * s2.val.num.toNat * (s0.val.den * s1.val.den * s3.val.den) +
            ((2 ^ a) ^ (5 * k) - lawMass k a 5 3) * s3.val.num.toNat * (s0.val.den * s1.val.den * s2.val.den)) *
            val.den : ℕ) : ℚ) ≤
            ((val.num.toNat * ((2 ^ a) ^ (5 * k) * (s0.val.den * s1.val.den * s2.val.den * s3.val.den)) : ℕ) : ℚ) := by
          exact_mod_cast hsumOk
        push_cast at hsumNatQ
        have hdenProd : (0 : ℚ) < (s0.val.den : ℚ) * (s1.val.den : ℚ) * (s2.val.den : ℚ) * (s3.val.den : ℚ) := by positivity
        rw [div_le_div_iff₀ hden5Pos hdv]
        have hmul : (((lawWt k a 5 0 0 : ℚ) * ((s0.val.num.toNat : ℚ) / (s0.val.den : ℚ)) +
            ((lawWt k a 5 1 0 + lawWt k a 5 1 1 : ℕ) : ℚ) * ((s1.val.num.toNat : ℚ) / (s1.val.den : ℚ)) +
            ((lawWt k a 5 2 0 + lawWt k a 5 2 1 + lawWt k a 5 2 2 : ℕ) : ℚ) * ((s2.val.num.toNat : ℚ) / (s2.val.den : ℚ)) +
            (((2 ^ a) ^ (5 * k) - lawMass k a 5 3 : ℕ) : ℚ) * ((s3.val.num.toNat : ℚ) / (s3.val.den : ℚ))) *
            (val.den : ℚ)) * ((s0.val.den : ℚ) * (s1.val.den : ℚ) * (s2.val.den : ℚ) * (s3.val.den : ℚ)) ≤
            ((val.num.toNat : ℚ) * ((2 ^ a : ℚ) ^ (5 * k))) *
            ((s0.val.den : ℚ) * (s1.val.den : ℚ) * (s2.val.den : ℚ) * (s3.val.den : ℚ)) := by
          have hl : (((lawWt k a 5 0 0 : ℚ) * ((s0.val.num.toNat : ℚ) / (s0.val.den : ℚ)) +
              ((lawWt k a 5 1 0 + lawWt k a 5 1 1 : ℕ) : ℚ) * ((s1.val.num.toNat : ℚ) / (s1.val.den : ℚ)) +
              ((lawWt k a 5 2 0 + lawWt k a 5 2 1 + lawWt k a 5 2 2 : ℕ) : ℚ) * ((s2.val.num.toNat : ℚ) / (s2.val.den : ℚ)) +
              (((2 ^ a) ^ (5 * k) - lawMass k a 5 3 : ℕ) : ℚ) * ((s3.val.num.toNat : ℚ) / (s3.val.den : ℚ))) *
              (val.den : ℚ)) * ((s0.val.den : ℚ) * (s1.val.den : ℚ) * (s2.val.den : ℚ) * (s3.val.den : ℚ)) =
              ((lawWt k a 5 0 0 : ℚ) * (s0.val.num.toNat : ℚ) * ((s1.val.den : ℚ) * (s2.val.den : ℚ) * (s3.val.den : ℚ)) +
               ((lawWt k a 5 1 0 : ℚ) + (lawWt k a 5 1 1 : ℚ)) * (s1.val.num.toNat : ℚ) * ((s0.val.den : ℚ) * (s2.val.den : ℚ) * (s3.val.den : ℚ)) +
               ((lawWt k a 5 2 0 : ℚ) + (lawWt k a 5 2 1 : ℚ) + (lawWt k a 5 2 2 : ℚ)) * (s2.val.num.toNat : ℚ) * ((s0.val.den : ℚ) * (s1.val.den : ℚ) * (s3.val.den : ℚ)) +
               (((2 ^ a) ^ (5 * k) - lawMass k a 5 3 : ℕ) : ℚ) * (s3.val.num.toNat : ℚ) * ((s0.val.den : ℚ) * (s1.val.den : ℚ) * (s2.val.den : ℚ))) *
              (val.den : ℚ) := by push_cast; field_simp
          linarith
        exact le_of_mul_le_mul_right hmul hdenProd
      refine ⟨?_, ⟨hca.1, hb0v, hb1v, hb2v, hb3v⟩⟩
      unfold checkChernoff
      simp only [hc1, hc2, hc3, hc4, hthrNN, hvalNN, decide_true, Bool.true_and,
        hs0ok, hs1ok, hs2ok, hs3ok, decide_eq_true_eq]
      exact hsumQ

private theorem checkTableFast5Go_sound {D H b k a : ℕ} {isCap5 isHinge : Bool}
    {env : PoisEnvCert} {thr : ℚ}
    (hH : D - H ≤ a * k) (hk4 : 4 ≤ k)
    (hokNN : (mkEnvFast (mkPrecomp0 D H k a) env).okNonneg = true) :
    ∀ (cs : List UCell) (ccs : List ChernoffCert) (ca : Cache5),
      Cache5Valid D H b k a env isHinge ca →
      checkTableFast5Go D H b k a (mkPrecomp0 D H k a) isCap5 env (mkEnvFast (mkPrecomp0 D H k a) env)
        thr isHinge
        (decide (thr ≤ ((mkPrecomp0 D H k a).y5_0_nat : ℚ) / ((mkPrecomp0 D H k a).scDen : ℚ)))
        (decide (thr ≤ ((mkPrecomp0 D H k a).y5_1_nat : ℚ) / ((mkPrecomp0 D H k a).scDen : ℚ)))
        (decide (thr ≤ ((mkPrecomp0 D H k a).y5_2_nat : ℚ) / ((mkPrecomp0 D H k a).scDen : ℚ)))
        (decide (thr ≤ ((mkPrecomp0 D H k a).y5_3_nat : ℚ) / ((mkPrecomp0 D H k a).scDen : ℚ)))
        (((mkPrecomp0 D H k a).y5_0_nat : ℚ) / ((mkPrecomp0 D H k a).scDen : ℚ))
        (((mkPrecomp0 D H k a).y5_1_nat : ℚ) / ((mkPrecomp0 D H k a).scDen : ℚ))
        (((mkPrecomp0 D H k a).y5_2_nat : ℚ) / ((mkPrecomp0 D H k a).scDen : ℚ))
        (((mkPrecomp0 D H k a).y5_3_nat : ℚ) / ((mkPrecomp0 D H k a).scDen : ℚ))
        (thr - ((mkPrecomp0 D H k a).y5_0_nat : ℚ) / ((mkPrecomp0 D H k a).scDen : ℚ))
        (thr - ((mkPrecomp0 D H k a).y5_1_nat : ℚ) / ((mkPrecomp0 D H k a).scDen : ℚ))
        (thr - ((mkPrecomp0 D H k a).y5_2_nat : ℚ) / ((mkPrecomp0 D H k a).scDen : ℚ))
        (thr - ((mkPrecomp0 D H k a).y5_3_nat : ℚ) / ((mkPrecomp0 D H k a).scDen : ℚ))
        cs ccs ca = true →
      ((List.range cs.length).all fun i =>
        checkChernoff D H b k a 0 isCap5 env (cs.getD i defUCell) thr isHinge (ccs.getD i defChernoff)) = true
  | [], [], _, _, _ => rfl
  | c :: cs, cc :: ccs, ca, hca, h => by
      simp only [checkTableFast5Go] at h
      cases hres : checkCertFast5 D H b k a (mkPrecomp0 D H k a) isCap5 env (mkEnvFast (mkPrecomp0 D H k a) env) thr
        (decide (thr ≤ ((mkPrecomp0 D H k a).y5_0_nat : ℚ) / ((mkPrecomp0 D H k a).scDen : ℚ)))
        (decide (thr ≤ ((mkPrecomp0 D H k a).y5_1_nat : ℚ) / ((mkPrecomp0 D H k a).scDen : ℚ)))
        (decide (thr ≤ ((mkPrecomp0 D H k a).y5_2_nat : ℚ) / ((mkPrecomp0 D H k a).scDen : ℚ)))
        (decide (thr ≤ ((mkPrecomp0 D H k a).y5_3_nat : ℚ) / ((mkPrecomp0 D H k a).scDen : ℚ)))
        (((mkPrecomp0 D H k a).y5_0_nat : ℚ) / ((mkPrecomp0 D H k a).scDen : ℚ))
        (((mkPrecomp0 D H k a).y5_1_nat : ℚ) / ((mkPrecomp0 D H k a).scDen : ℚ))
        (((mkPrecomp0 D H k a).y5_2_nat : ℚ) / ((mkPrecomp0 D H k a).scDen : ℚ))
        (((mkPrecomp0 D H k a).y5_3_nat : ℚ) / ((mkPrecomp0 D H k a).scDen : ℚ))
        (thr - ((mkPrecomp0 D H k a).y5_0_nat : ℚ) / ((mkPrecomp0 D H k a).scDen : ℚ))
        (thr - ((mkPrecomp0 D H k a).y5_1_nat : ℚ) / ((mkPrecomp0 D H k a).scDen : ℚ))
        (thr - ((mkPrecomp0 D H k a).y5_2_nat : ℚ) / ((mkPrecomp0 D H k a).scDen : ℚ))
        (thr - ((mkPrecomp0 D H k a).y5_3_nat : ℚ) / ((mkPrecomp0 D H k a).scDen : ℚ))
        isHinge c cc ca with
      | mk ok ca2 =>
        rw [hres] at h
        simp only [Bool.and_eq_true] at h
        rcases h with ⟨rfl, hrest⟩
        have ⟨hcok, hca2⟩ := checkCertFast5_sound hH hk4 hokNN hca hres
        have ih := checkTableFast5Go_sound hH hk4 hokNN cs ccs ca2 hca2 hrest
        simp only [List.length_cons, List.range_succ_eq_map, List.all_cons, List.all_map,
          List.getD_cons_zero, Bool.and_eq_true]
        exact ⟨hcok, by simpa [Function.comp_def] using ih⟩
  | [], _ :: _, _, _, h => by simp [checkTableFast5Go] at h
  | _ :: _, [], _, _, h => by simp [checkTableFast5Go] at h

theorem checkHingeTable_of_fast5 {D H b k a : ℕ} {isCap5 : Bool} {p0 : Precomp0}
    {env : PoisEnvCert} {tab : HingeTableCert}
    (hH : D - H ≤ a * k) (hk4 : 4 ≤ k) (hp0 : p0 = mkPrecomp0 D H k a)
    (hok : checkTableFast5 D H b k a p0 isCap5 env tab true = true) :
    checkHingeTable D H b k a 0 isCap5 env tab = true := by
  subst hp0
  unfold checkTableFast5 at hok
  dsimp only at hok
  split_ifs at hok with hhdr
  rw [Bool.not_eq_true'] at hhdr
  replace hhdr := Bool.eq_true_of_not_eq_false hhdr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hhdr
  rcases hhdr with ⟨⟨hokNN, hthr⟩, hlen⟩
  have hca0 : Cache5Valid D H b k a env true ⟨[], none, none, none, none⟩ := by
    refine ⟨fun _ h => by simp at h, ?_, ?_, ?_, ?_⟩ <;> intro e h <;> contradiction
  have hall := checkTableFast5Go_sound hH hk4 hokNN env.cells tab.certs _ hca0 hok
  unfold checkHingeTable
  simp only [hthr, hlen, decide_true, Bool.true_and, hall]

theorem hingeTables_one_of_fast5 {D H b k a : ℕ} {isCap5 : Bool} {p0 : Precomp0}
    {env : PoisEnvCert} {l : List HingeTableCert}
    (hH : D - H ≤ a * k) (hk4 : 4 ≤ k) (hp0 : p0 = mkPrecomp0 D H k a)
    (hl : l.length = 1)
    (hok : checkTableFast5 D H b k a p0 isCap5 env (l.getD 0 ⟨0, []⟩) true = true) :
    l.all (checkHingeTable D H b k a 0 isCap5 env) = true := by
  match l, hl with
  | [t], _ =>
      simp only [List.getD_cons_zero] at hok
      simp only [List.all_cons, List.all_nil, Bool.and_true]
      exact checkHingeTable_of_fast5 hH hk4 hp0 hok

theorem checkProbTable_of_fast5 {D H b k a : ℕ} {p0 : Precomp0}
    {env : PoisEnvCert} {tab : HingeTableCert}
    (hH : D - H ≤ a * k) (hk4 : 4 ≤ k) (hp0 : p0 = mkPrecomp0 D H k a)
    (hok : checkTableFast5 D H b k a p0 false env tab false = true) :
    checkProbTable D H b k a 0 env tab = true := by
  subst hp0
  unfold checkTableFast5 at hok
  dsimp only at hok
  split_ifs at hok with hhdr
  rw [Bool.not_eq_true'] at hhdr
  replace hhdr := Bool.eq_true_of_not_eq_false hhdr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hhdr
  rcases hhdr with ⟨⟨hokNN, hthr⟩, hlen⟩
  have hca0 : Cache5Valid D H b k a env false ⟨[], none, none, none, none⟩ := by
    refine ⟨fun _ h => by simp at h, ?_, ?_, ?_, ?_⟩ <;> intro e h <;> contradiction
  have hall := checkTableFast5Go_sound hH hk4 hokNN env.cells tab.certs _ hca0 hok
  unfold checkProbTable
  simp only [hthr, hlen, decide_true, Bool.true_and, hall]

theorem probTables_one_of_fast5 {D H b k a : ℕ} {p0 : Precomp0}
    {env : PoisEnvCert} {l : List HingeTableCert}
    (hH : D - H ≤ a * k) (hk4 : 4 ≤ k) (hp0 : p0 = mkPrecomp0 D H k a)
    (hl : l.length = 1)
    (hok : checkTableFast5 D H b k a p0 false env (l.getD 0 ⟨0, []⟩) false = true) :
    l.all (checkProbTable D H b k a 0 env) = true := by
  match l, hl with
  | [t], _ =>
      simp only [List.getD_cons_zero] at hok
      simp only [List.all_cons, List.all_nil, Bool.and_true]
      exact checkProbTable_of_fast5 hH hk4 hp0 hok

private theorem checkDeltaCandsFast5_go_sound {D H b k a : ℕ} {envD : PoisEnvCert}
    (hH : D - H ≤ a * k) (hk4 : 4 ≤ k)
    (hokNN : (mkEnvFast (mkPrecomp0 D H k a) envD).okNonneg = true) :
    ∀ (dcs : List DeltaCandCert) (ca : Cache5),
      Cache5Valid D H b k a envD false ca →
      checkDeltaCandsFast5.go D H b k a (mkPrecomp0 D H k a) envD (mkEnvFast (mkPrecomp0 D H k a) envD)
        (((mkPrecomp0 D H k a).y5_0_nat : ℚ) / ((mkPrecomp0 D H k a).scDen : ℚ))
        (((mkPrecomp0 D H k a).y5_1_nat : ℚ) / ((mkPrecomp0 D H k a).scDen : ℚ))
        (((mkPrecomp0 D H k a).y5_2_nat : ℚ) / ((mkPrecomp0 D H k a).scDen : ℚ))
        (((mkPrecomp0 D H k a).y5_3_nat : ℚ) / ((mkPrecomp0 D H k a).scDen : ℚ))
        (BinTree.ofList envD.cells) envD.cells.length dcs ca = true →
      dcs.all (checkDeltaCand D H b k a envD) = true
  | [], _, _, _ => rfl
  | dc :: rest, ca, hca, h => by
      simp only [checkDeltaCandsFast5.go] at h
      split_ifs at h with hhdr
      simp only [Bool.not_eq_true', Bool.not_eq_false] at hhdr
      cases hres : checkCertFast5 D H b k a (mkPrecomp0 D H k a) false envD (mkEnvFast (mkPrecomp0 D H k a) envD)
        (2 - dc.rEff)
        (decide (2 - dc.rEff ≤ ((mkPrecomp0 D H k a).y5_0_nat : ℚ) / ((mkPrecomp0 D H k a).scDen : ℚ)))
        (decide (2 - dc.rEff ≤ ((mkPrecomp0 D H k a).y5_1_nat : ℚ) / ((mkPrecomp0 D H k a).scDen : ℚ)))
        (decide (2 - dc.rEff ≤ ((mkPrecomp0 D H k a).y5_2_nat : ℚ) / ((mkPrecomp0 D H k a).scDen : ℚ)))
        (decide (2 - dc.rEff ≤ ((mkPrecomp0 D H k a).y5_3_nat : ℚ) / ((mkPrecomp0 D H k a).scDen : ℚ)))
        (((mkPrecomp0 D H k a).y5_0_nat : ℚ) / ((mkPrecomp0 D H k a).scDen : ℚ))
        (((mkPrecomp0 D H k a).y5_1_nat : ℚ) / ((mkPrecomp0 D H k a).scDen : ℚ))
        (((mkPrecomp0 D H k a).y5_2_nat : ℚ) / ((mkPrecomp0 D H k a).scDen : ℚ))
        (((mkPrecomp0 D H k a).y5_3_nat : ℚ) / ((mkPrecomp0 D H k a).scDen : ℚ))
        (2 - dc.rEff - ((mkPrecomp0 D H k a).y5_0_nat : ℚ) / ((mkPrecomp0 D H k a).scDen : ℚ))
        (2 - dc.rEff - ((mkPrecomp0 D H k a).y5_1_nat : ℚ) / ((mkPrecomp0 D H k a).scDen : ℚ))
        (2 - dc.rEff - ((mkPrecomp0 D H k a).y5_2_nat : ℚ) / ((mkPrecomp0 D H k a).scDen : ℚ))
        (2 - dc.rEff - ((mkPrecomp0 D H k a).y5_3_nat : ℚ) / ((mkPrecomp0 D H k a).scDen : ℚ))
        false ((BinTree.ofList envD.cells).getD dc.cellIdx defUCell) dc.pCut ca with
      | mk ok ca2 =>
        rw [hres] at h
        simp only [Bool.and_eq_true] at h
        rcases h with ⟨rfl, hrest⟩
        have ⟨hcok, hca2⟩ := checkCertFast5_sound hH hk4 hokNN hca hres
        rw [BinTree.ofList_getD] at hcok
        have ih := checkDeltaCandsFast5_go_sound hH hk4 hokNN rest ca2 hca2 hrest
        simp only [List.all_cons, Bool.and_eq_true, ih, and_true]
        unfold checkDeltaCand
        simp only [hhdr, hcok, Bool.true_and]

theorem deltaCands_of_fast5 {D H b k a : ℕ} {p0 : Precomp0} {envD : PoisEnvCert}
    {dcs : List DeltaCandCert}
    (hH : D - H ≤ a * k) (hk4 : 4 ≤ k) (hp0 : p0 = mkPrecomp0 D H k a)
    (hok : checkDeltaCandsFast5 D H b k a p0 envD dcs = true) :
    dcs.all (checkDeltaCand D H b k a envD) = true := by
  subst hp0
  unfold checkDeltaCandsFast5 at hok
  dsimp only at hok
  split_ifs at hok with hnn
  simp only [Bool.not_eq_true', Bool.not_eq_false] at hnn
  have hca0 : Cache5Valid D H b k a envD false ⟨[], none, none, none, none⟩ := by
    refine ⟨fun _ h => by simp at h, ?_, ?_, ?_, ?_⟩ <;> intro e h <;> contradiction
  exact checkDeltaCandsFast5_go_sound hH hk4 hnn dcs _ hca0 hok

theorem hingeTables_one_of_fast6 {D H b k a : ℕ} {isCap5 : Bool} {p0 : Precomp0}
    {env : PoisEnvCert} {ef : EnvFast} {l : List HingeTableCert}
    (hH : D - H ≤ a * k) (hk4 : 4 ≤ k) (hp0 : p0 = mkPrecomp0 D H k a)
    (hef : ef = mkEnvFast p0 env) (hl : l.length = 1)
    (hok : checkTableFast6 D H b k a p0 isCap5 env ef (l.getD 0 ⟨0, []⟩) true = true) :
    l.all (checkHingeTable D H b k a 0 isCap5 env) = true := by
  subst hef
  exact hingeTables_one_of_fast5 hH hk4 hp0 hl hok

theorem probTables_one_of_fast6 {D H b k a : ℕ} {p0 : Precomp0}
    {env : PoisEnvCert} {ef : EnvFast} {l : List HingeTableCert}
    (hH : D - H ≤ a * k) (hk4 : 4 ≤ k) (hp0 : p0 = mkPrecomp0 D H k a)
    (hef : ef = mkEnvFast p0 env) (hl : l.length = 1)
    (hok : checkTableFast6 D H b k a p0 false env ef (l.getD 0 ⟨0, []⟩) false = true) :
    l.all (checkProbTable D H b k a 0 env) = true := by
  subst hef
  exact probTables_one_of_fast5 hH hk4 hp0 hl hok

theorem deltaCands_of_fast6 {D H b k a : ℕ} {p0 : Precomp0} {envD : PoisEnvCert}
    {ef : EnvFast} {dcs : List DeltaCandCert}
    (hH : D - H ≤ a * k) (hk4 : 4 ≤ k) (hp0 : p0 = mkPrecomp0 D H k a)
    (hef : ef = mkEnvFast p0 envD)
    (hok : checkDeltaCandsFast6 D H b k a p0 envD ef dcs = true) :
    dcs.all (checkDeltaCand D H b k a envD) = true := by
  subst hef
  exact deltaCands_of_fast5 hH hk4 hp0 hok


/-- Precomputed `mkPrecomp0 160 30 17 10` literal, verified once by `decide +kernel`. -/
def p0_160_30_17_10 : Precomp0 :=
  ⟨1099511627776,
   [0, 16777216, 2180840773930, 2130934426287319, 281140827490518855, 12381978283342142934, 272438014272602499301, 3713301410839001210384, 35646833796976604404306],
   [0, 16777216, 2180840773929, 2130934426287318, 281140827490518854, 12381978283342142933, 272438014272602499300, 3713301410839001202539, 35646833796976603876952],
   [0, 1, 258900, 247526564225, 4311494484500752, 8366390712995685361, 4051458624304719487788, 752800616040232695136182, 69384677049813587239289384],
   [0, 16777216, 2199023255552, 2166612408926208, 288230376151711744, 12800000000000000000, 283982221662775934976, 3902892381354393075712, 37778931862957161709568],
   [
    ⟨[(4540334816057966138665907751882203917060406435668676126385621162072398816116707523526830466283914127818326030708921080140854431040867799552225059713597856960360139213660042010380049464495400569184844775424, 17179869184), (453588786716858517281021146613109500039335412770034245730982721382355219631639733006598146484778884463730906104123359622298875579009319837734530941025447022484558471883765215532580847579364209654117695488, 12884901888), (517867726323608010661292785828598821891301154059850010094840560542045045333998365033016855813355187269647543791830861741412698236844926233143682038429916801853904198163620689191699845236565909958557696, 8589934592), (21324448347119695229666028440185363371095102657161257389899285628161655771125080493943889354818204166757182657196788699187410409199262832724052385082489184210831348335377796616614966389627308583151468544, 9663676416), (48692753895265787486272387306117029286547415073208228177379719698370542950111501511429596628875708107626017829594282788614710118253783465604107223985574939253648191012446215634087350776405805441744896, 6442450944), (27796548863890911033882384692707818331526599461115585037802553060410447876331219350953730462889725283484547171063122651620248462381978772372469721055696772259447287089627717453824081852919254614016, 4294967296), (626575367692057646317317192169991088278994201483680432612123965567923284166260935179546210229721963763678236744273908888954272552377948072205261070004579359769775171460660037706610177951830810474577920, 7247757312), (2146105705472047440629047432688801486674469812237385179218498909330729121209615639583087020861319162432096770158415989703880465544975764889505215552743263728123573550989304312961734363308776929361920, 4831838208), (2450234473800374136189436456751913467029768806562588299120695176725700596346532557870554105445715255155346959251401604942039531453847296291402815763969353088491925404570513781434052269111393648640, 3221225472), (932487304996510969775440148558433494874847638506631525697308228196015861699389056031184289032307623582509591961454192972105113816895802714933511540586753995979999144886889415939941592947752960, 2147483648)],
     13146789842075769816691645446189210694645017247023423770823554533148622759045524970316466775599464572302249673169411150178946107021569221296629530567781645026573536172734601051626970890213808953884672,
     5435817984,
     5016456510113118655434598811035278955030765345404790744303017523831112055108147451509157692220295382716162651878526895249385292291816524375083746691371804094271873160484737966720260389217684476157468082176,
     [(4540334816057966138665907751882203917060406435668676126385621162072398816116707523526830466283914127818326030708921080140854431040867799552225059713597856960360139213660042010380049464495400569184844775424, 17179869184), (453588786716858517281021146613109500039335412770034245730982721382355219631639733006598146484778884463730906104123359622298875579009319837734530941025447022484558471883765215532580847579364209654117695488, 12884901888), (21324448347119695229666028440185363371095102657161257389899285628161655771125080493943889354818204166757182657196788699187410409199262832724052385082489184210831348335377796616614966389627308583151468544, 9663676416), (626575367692057646317317192169991088278994201483680432612123965567923284166260935179546210229721963763678236744273908888954272552377948072205261070004579359769775171460660037706610177951830810474577920, 7247757312)],
     581883623482246611686566907610183471649400107435434363902230782628440304508853546605643886554444303584854171541392878155620990187764204327898390596006347856574351434092284153308500575340557924879564800,
     17179869184⟩,
    ⟨[(6357564866445781820655719526773507879633141735425322005249697657837214396498908296732084927503666416926121771083822629929919250361144448382506975280133493206797352585529683454926922382403229536041016399770412443202036898935991016434224332800000000000000000, 762939453125), (1059594144407630303442619921128917979938856955904220334208282942972869066083151382788680821250611069487686961847303771654986541726857408063751162546688915534466225430921613909154487063733871589340169399961735407200339483155998502739037388800000000000000000, 610351562500), (2596024132891516017402355316780718393118986575385825699336932133843064518161554388416660362781410776247164051445226205337874731792591379360896285659912333112500388452370581505068704320794356006248330743883964804704731343815154271235604480000000000000000, 457763671875), (83105423090794533603342738912071998426577016149350614447708466115519142437894226101073005588283221136289173478219903659214630723675090828529502944838346316428723563209538345816038201077166399163934854898959639780418782992627333548159795200000000000000000, 488281250000), (407219471826120159592526324200897002842193972609541286170499158249892473437106570732025154946103651176025733560035483190254859889033941860532750691750954213725551129783620628246071266006957804901698940217092518385055897069043807252643840000000000000000, 366210937500), (498847403896776390036839721801894661820090926476144952261352756286941450119667083748093954864323572639228358813746891156760073999065945127602441172454846566435142456119847026521447471480108430790696769117481126434154989278420881375232000000000000000, 274658203125), (4073795249548751647222683280003529334636128242615226198417081672329369727347756181425147332758981428249469288148034493098756408023288766104387399256781682177878606039683252245884225542998352900192885044066649008844057989834673213145088000000000000000000, 390625000000), (29942608222508835264156347367713014914867203868348623983124938106609740693904894906766555510742915527648950997061432587518739697723083960333290492040511339244525818366442693253387593088746897419242569133609743998901168902135574062694400000000000000000, 292968750000), (73359912337761233828947017912043332620601606834727198861963640630432566194068688786484405127106407741062993943198072228935304999862638989353300172419830377416932714135271621547271686982368886880984818987864871534434557246826600202240000000000000000, 219726562500), (59911021536175896134228374396714148793618658261169602391812807128585884545986593981105212468205808621932591961998498114662160102799098904500913084691849902660686108980836318364581980160198144962725759131890143586313201355868602368000000000000000, 164794921875)],
     144841130777419536194025505438057232963120589979671830981960226290296637035282008331716272308230629069615837923450853885979305181499784304454548636406662135282516754006606267243926868249031528581139345179955417714315384587030928796886527239597666074624,
     312500000000,
     7507516828804700229971157695509256861311759593549503536677899390762631562619231707947410198580331380848554019184705462619182690666302243261761460906639905160039726922590902577336628349889145412319979767917902626154330339044684617119264613887239597666074624,
     [(6357564866445781820655719526773507879633141735425322005249697657837214396498908296732084927503666416926121771083822629929919250361144448382506975280133493206797352585529683454926922382403229536041016399770412443202036898935991016434224332800000000000000000, 762939453125), (1059594144407630303442619921128917979938856955904220334208282942972869066083151382788680821250611069487686961847303771654986541726857408063751162546688915534466225430921613909154487063733871589340169399961735407200339483155998502739037388800000000000000000, 610351562500), (83105423090794533603342738912071998426577016149350614447708466115519142437894226101073005588283221136289173478219903659214630723675090828529502944838346316428723563209538345816038201077166399163934854898959639780418782992627333548159795200000000000000000, 488281250000), (4073795249548751647222683280003529334636128242615226198417081672329369727347756181425147332758981428249469288148034493098756408023288766104387399256781682177878606039683252245884225542998352900192885044066649008844057989834673213145088000000000000000000, 390625000000)],
     3178599610944820622252825414755473978547757827995356573793242164699587871930046144146296905011691870206643487211122881963511446602007220869432735722368420169546736890383615193296477131879534874666228242728486962691115970233091184698009087239597666074624,
     762939453125⟩,
    ⟨[(8754914882129248056085257602278892590160876885430752325118492266122504856775241032630757791436819126738002992911815554628753649231022084510652970983733027100101399913835002467526253392943006646220049807085260259426982766136634093063500685311969383290699775605479901560286378544030243042099200000000000000000, 16926659444736), (2190876638805650887440373590364197851316019240220649502360368525869714169261713899235371184314414992461423712652122636339874563840932906329947505005742808548111734031430741539959955461433235225501582630821139711632856334999844645467313714185036499253315449243765824237363127113569884176384000000000000000000, 14105549537280), (9320272543839967323627942208590205582642542102174159268077703434923502400574077768169426041882623206422233953192107656170555362044210427589121911177705465252936958983635049061387890216552381915080650904113483216693630702673520844022575802970820991080470231702325789879497384639246704312320000000000000000, 11284439629824), (258003137052677238952742719179297097309050352135895917844204340632351030727581617181790522196005690966997885690142018018434688577931254916186163494297484814301676235300970544450632635301264207124818366730654333067657272031385041664453037980573483719723114729393423855234126843599986360320000000000000000000, 11754624614400), (2195157419550139507037003071699361471868704714937976667653237315389244922608222438037941364133296927911026642557513088793850134338184987852197506067369295054666212125684408022309218500463760215524392754648906743872886524672860650211401563015698761392848729743432963268968962034758791987200000000000000000, 9403699691520), (4669241769357029314305414548035664818058506167730330973293074218054838908302479812045960985655326715926079530130615804723798457307564135645000919297652813892227968061727256097557430094026793531533628337591920047861012040536307528032196676962077700651213851584819818209214753531261616128000000000000000, 7522959753216), (18989435995044939078955548516631287829419800206273006710809936749191685284169402638502737158685404143792778632738617616665948619572957918266891326861934603604146926052573886981155493275362920053347769877133537762585177038620096295224708389149176917545862222477435514369538285839056896000000000000000000000, 9795520512000), (242350549263386353819099946581136570741147478342023920619223943063091318737414155328035724695776157399401861911403554945346555557454181681425141739528013438321834017801271739460046203436872447739444734934251235216584626129241239596450123492900991812262494696895199575818457535731466240000000000000000000, 7836416409600), (1030990577139677719056642073903851407324007740666657967606419724300626844325866494318293642563737498609782035602932832250102701564476869990309329579952780300050336421873044771295801541860675706177690260999197262775984012876024724050288765766896450094723372528542158093300607992673075200000000000000000, 6269133127680), (1461989080667885253420869622373969868848839005926489624433178830624995175604833676826679776332070256355797600325086798104740861020671193155243538211101860949660367670278034311373871075244579355468789109474259929746337252165949405814730509975685799190618751806796859445272235141496832000000000000000, 5015306502144)],
     1034516699864231191425321388023492981542194737643764783724314364033471062436725795182153332526095321772292930118900076311986223602252571949860579854859117049557999342832391448831422599051906273857554810040676874949198844053766369595507752420499447303078532684539351246085319272315755521329770601514008576,
     8162933760000,
     11235582092889474423308157442431404585112356118389416079589380072358292237843810195794279832650471001320007117491962084853674360550901038905802964414967132773610493339054092829768888725077880882465817684505312860552384417646403930092119569408801702322709406917786643639996702871154982269052209770601514008576,
     [(8754914882129248056085257602278892590160876885430752325118492266122504856775241032630757791436819126738002992911815554628753649231022084510652970983733027100101399913835002467526253392943006646220049807085260259426982766136634093063500685311969383290699775605479901560286378544030243042099200000000000000000, 16926659444736), (2190876638805650887440373590364197851316019240220649502360368525869714169261713899235371184314414992461423712652122636339874563840932906329947505005742808548111734031430741539959955461433235225501582630821139711632856334999844645467313714185036499253315449243765824237363127113569884176384000000000000000000, 14105549537280), (258003137052677238952742719179297097309050352135895917844204340632351030727581617181790522196005690966997885690142018018434688577931254916186163494297484814301676235300970544450632635301264207124818366730654333067657272031385041664453037980573483719723114729393423855234126843599986360320000000000000000000, 11754624614400), (18989435995044939078955548516631287829419800206273006710809936749191685284169402638502737158685404143792778632738617616665948619572957918266891326861934603604146926052573886981155493275362920053347769877133537762585177038620096295224708389149176917545862222477435514369538285839056896000000000000000000000, 9795520512000)],
     12797998906853301750827982092385758496989840395845327555505002984530495795104244107857597544545787009789747605143258249945510281441835230749433604331877707491536232434804390850891742125011883566019109991125018662302867439920053601627423542073159141425205116670058472743532084115811794249009770601514008576,
     16926659444736⟩,
    ⟨[(11856708809826358916327289008840553915493129366202850480132647783895152134007912568001271820513815721514582738023054247973371102960260266924607936090380201775769060302808335089493523476855766349786269739295732323314891555965624687068860519026070595023737345605068590367796449531542437176639775088205221267867766030477258927183708337320073625600000000000000000, 232630513987207), (4158001026628693647474304691705380891779024738442453459142785126572268479214955586224414577527929481906390999483526882638991634338716026809513785053306220072641998554128266824115115796893426902626422688534947386467010103614664060199983502251775247960190798016708729627999344285619499088467976136040534373898617360393302000986821096682972774400000000000000000, 199397583417606), (27269877602357910786514912727224746551856916758757496795374150096024913068529144352121304798598063638540714021918680551502909460849681590384848312246409550950563873961595062712725778919661449034202339169496361481683129039697817898788357421023819914887473996201651328433345862746275250997670924273075051511799721588768499177898541707878727680000000000000000, 166164652848005), (686192703805128224730533583699905687444868522650621003080538213422535466117988741145090028511485415481604801486475949197790367945878479866403060794651714118078443769247101008301905160980447661730097260976297800517149015134836505023179988583790021274373334053837982885563742475426400635424970521468378953649280664583570467746351615169685094400000000000000000, 170912214357948), (9000666870719310436413566479712686484699335983244124679023295120102525334995866898146128106413506269695166907037992794995066383934668972857867419366201973594685129323276955865889844515723228757850673831975223435997575007208710033391835062341850188017869609748285703687233997920185151606303959288559152561851381585290978117656100210066063360000000000000000, 142426845298290), (29515034067117803569744443923741411519260126359074514018221868903121635650479810569787073309624549048955068047471613957035834374168712473808563895511319375510102672915764862052445188564580229711149587603473976563687151784453502575053016122907807309335606654488417652818956758240192936973716828227163106810689485272343511388380693052522496000000000000000, 118689037748575), (70776261197974915124465644684174948115629857444317490494554530853994326073073494911821663058650263875804031587504886705076609660429509220012103520077043204713395477181675447811100237625684680237387242045688869405010458339054845802980254225243568009635756459384074855583686601099972560628312283648506670071880618645653142547511708833808384000000000000000000, 146496183735384), (1392539324300875632352786562430990296011930665384036971459890944416648074913407697895889171670066048602150086304993973685386007337632969769267307023749323026682620695890098770999656690792149832378665155732905394076245642077968399075848744910453246181546624297991157495814690247965777385061761874212246098714727504600519698949740454897254400000000000000000, 122080153112820), (9132844529609143540736247383083049733366345582621288718801462381614258575541395215602090464176554961120674297596815713621107885916644822445675468650359138787507212149770070281454061294541033751485383197538607679333450699511643724107760391665971809863178876388852220665983672736405476568488016592884458394270322063642638592671825453383680000000000000000, 101733460927350), (19965647826830568700563903167656890351770891448327509735240334805302385732260289707845303678935124093274086285107414921827326180027815734677396427498777696974700468535111373453162967912632853148167681215954850893364584167504627544579552828828933049173650674335438359578994282672287079182218832792194349359958563720687440295688910405632000000000000000, 84777884106125)],
     5540791026931233666870155346807981150156612836775016265984329040234298201786643746019484696936342325616830004895000702291312530445613793557511612290133835827222047107379037498977906551036876038984850448381790342886524059533453791848705897173493517829080581566683462966993688103549405334113380010562447076615949621936385528122445207458516730821788223668224,
     125568157487472,
     16814921344126709587956423531301401839433520259227236251692614078516348331290767206442855993394576341099971600617149988074789968057438145532218369026102263031894046359039053594613945211445366331939909242596734888897798520769766180869035716568396451742905452905995540994838455652131544317184805441872703002496080774166280627824440933794256752378821788223668224,
     [(11856708809826358916327289008840553915493129366202850480132647783895152134007912568001271820513815721514582738023054247973371102960260266924607936090380201775769060302808335089493523476855766349786269739295732323314891555965624687068860519026070595023737345605068590367796449531542437176639775088205221267867766030477258927183708337320073625600000000000000000, 232630513987207), (4158001026628693647474304691705380891779024738442453459142785126572268479214955586224414577527929481906390999483526882638991634338716026809513785053306220072641998554128266824115115796893426902626422688534947386467010103614664060199983502251775247960190798016708729627999344285619499088467976136040534373898617360393302000986821096682972774400000000000000000, 199397583417606), (686192703805128224730533583699905687444868522650621003080538213422535466117988741145090028511485415481604801486475949197790367945878479866403060794651714118078443769247101008301905160980447661730097260976297800517149015134836505023179988583790021274373334053837982885563742475426400635424970521468378953649280664583570467746351615169685094400000000000000000, 170912214357948), (70776261197974915124465644684174948115629857444317490494554530853994326073073494911821663058650263875804031587504886705076609660429509220012103520077043204713395477181675447811100237625684680237387242045688869405010458339054845802980254225243568009635756459384074855583686601099972560628312283648506670071880618645653142547511708833808384000000000000000000, 146496183735384)],
     43242542668553884299830602371386396600867774486993818842088423772397925876836816160257903782695458321589030036588021559560253152153862711681483567687083860691148255673675224892300539090040737559732311744068509193737387715586082774031452481517019474968218770996163257895232758443234856023771412510061737008536100066496089360048175787716873978821788223668224,
     232630513987207⟩,
    ⟨[(15791389794840906917637026760846683039740663865459628551977573209282962945908790109382685911700940448602958102167537177619315947632701586884731836671377516143281257448499964579036475370249335750927260032654402765008123956595683884649402719234113150127092417254920184065699013862127789859914439159971451325518908183156511191270306597841804119556246161563010079742046618935356626404876003521331200000000000000000, 2251799813685248), (7391053630623669314449581846767965709849120943912274523836110961276981673798017789642240407049801035924295040935838443015530374703211362199736828176573940692430559041775794630896128098563110931604105973985738167299770898072316154467173740762475771347587011419215346721015467648350863297265755201717218122858407369894296290112749204102948634128587190662726448335510511910747054246529968216473600000000000000000, 1970324836974592), (69241098528490001813737929053664587035039998244900505775572948763161913574791026771221025725043579964820131687820550884769390892208632076544726741890991639390090630480344979195981950608112928467161008284809236442545374964454705363207334280057291429364947456919064373697542111840346583271344615435182706468943145578364262001303678344484015733477185509169350868106756516491912748542420393656320000000000000000, 1688849860263936), (1627921350304525001412690593585077993123110217734856925604020506711940899636928205388261407255806717843699202723331181155829699049674872303580186343709501194792964823360646998348803042358049998701396006069621779228268123075908376205159211338047760847452793075618719435110584811436178346693735658981963480354260816967868602738697956459253189817899243567798155778912836448384798575440228987699200000000000000000, 1724034232352768), (30501486864074258419424377793551361840410933346819495169573924332248315911019056040813195206312216149694610615677096161628994218003409213659820629662895038787375223653091986902458125734940601723980463826543301795732869207547402165896642829366437129159780197344877914863814027634685613869776192443423650440596390579259773231646064796783519221826724786733401365695011720145896667991154706350080000000000000000, 1477743627730944), (142872489009567562836395766942455163547868050845420179075433413499544955736075746200293196488868667393956021343579382994115261480255782717536691035983659439868394782751995227040243198757811453194329425696854508223634642793565159705791238855791349196121199952809917307227522432594796925164081231680779628564243108023151221040585883778943225373148811275194237361447891213898029367465500213248000000000000000, 1266637395197952), (224099300926876598031245509441407000036613009324365751803896628259264233971651867015099898737279194196772751603998392686151580990122401300394519260687640282469041371947385034187642503372789577009041731415680480916379092655483945593630569899042956262186225202150069538756619344740476861885076688552089367993703553958212000377008568244144981882503337364298664512338050248548546509893443518464000000000000000000, 1508529953308672), (6298242125325068110205623733181697135188098331201665669233553696924431014074731335861131753515796845069683607956922511250824764779465029369284495800597795619811993084709259832365984665031982656869122324064988571390267977959640565229395274500444244959246648419296324603147439334595849471635201979468010415462381535540366154027211019984797479433247006110141874922273806519801671856580617830400000000000000000, 1293025674264576), (59003387791561825360163443575055229783780315983359365989854507049959568740562255067967691765314493909008386395578506251257040139338671328776214587131894753927950647744186819426649108631544552941610972264187702511235545696457588079087827256079023266834713844818254935138209854168942682958617617803271823005882109508086049987262606870360034077406588727218859087323612890695351361195191828480000000000000000, 1108307720798208), (184252457622675854403526096184792496958027223716665481459822742973328277707151863972529560450586809681361718737437060987300248468363768812635420033785519988924319753411585783683981466321926340732008965648729909123262033424872740766566311790337184114626696694586059991025281808240841312649612044677009137071841019180875838829271382333849477398198365053266690696131621108644766210108424192000000000000000, 949978046398464)],
     24128953513163818989512395961556314440880414167471736652938358904475542408804153774543017233294868135343187743717693039401416564188593753088087659525873636513034517888466154745775738711375365062161203290576823602325362121454948779567192495523468713280437324378234265380507121921859541559238844132978757868302824154477756571010230461223922041971039898540195128689544826174752587666072100940476456187488894976,
     1319963709145088,
     25164835917856289730927475999919701398386856086915571652699466838971252434076831284503858228079808491410765356855335352400184588416758385578920415520272105762997920320440653216777881390551602814084452214258364233805179938121332505409792451745550940810729929119460115397429053124955367934380436911675304150379291862883080660603616189032658816970872083956753903969361072048095091438290742863211196456187488894976,
     [(15791389794840906917637026760846683039740663865459628551977573209282962945908790109382685911700940448602958102167537177619315947632701586884731836671377516143281257448499964579036475370249335750927260032654402765008123956595683884649402719234113150127092417254920184065699013862127789859914439159971451325518908183156511191270306597841804119556246161563010079742046618935356626404876003521331200000000000000000, 2251799813685248), (7391053630623669314449581846767965709849120943912274523836110961276981673798017789642240407049801035924295040935838443015530374703211362199736828176573940692430559041775794630896128098563110931604105973985738167299770898072316154467173740762475771347587011419215346721015467648350863297265755201717218122858407369894296290112749204102948634128587190662726448335510511910747054246529968216473600000000000000000, 1970324836974592), (1627921350304525001412690593585077993123110217734856925604020506711940899636928205388261407255806717843699202723331181155829699049674872303580186343709501194792964823360646998348803042358049998701396006069621779228268123075908376205159211338047760847452793075618719435110584811436178346693735658981963480354260816967868602738697956459253189817899243567798155778912836448384798575440228987699200000000000000000, 1724034232352768), (224099300926876598031245509441407000036613009324365751803896628259264233971651867015099898737279194196772751603998392686151580990122401300394519260687640282469041371947385034187642503372789577009041731415680480916379092655483945593630569899042956262186225202150069538756619344740476861885076688552089367993703553958212000377008568244144981882503337364298664512338050248548546509893443518464000000000000000000, 1508529953308672)],
     130371841160311899396931289278567655637348050484445899477865533440102680761443313075570603335981094843040259424630157923356986041048162890477045067923507450024097634856861974308832376008316555842648470132921041352637867721940144494426210511871302226411482167555795636847367458300059568621430202452581853654011938906192576104853862384507891585636150798920555600553054505058065701551098619243196456187488894976,
     2251799813685248⟩
   ],
   6357564866445781820655719526773507879633141735425322005249697657837214396498908296732084927503666416926121771083822629929919250361144448382506975280133493206797352585529683454926922382403229536041016399770412443202036898935991016434224332800000000000000000,
   1062190168540521819460022276445698698331975942479606159907619875106712130601312937177097481613392480263934125898748997860324416458649999443112058832348827867578725819373984490659555768054665945346417730705619372005044214499813657010272993280000000000000000,
   83513141410024550539325302075994697324081030212886631878831226626525321852781452338888778837184189111037838440138752889296042343638123836335163297971269725489015549481778086291310793790644837077267344535945849779930273044685655776293814272000000000000000,
   4248652408372039316090590214055586022560885431688739641750631192179713666229021699339010626088294547460283761995081939642981502869671599807263496186314360174632968205456545458839405640605093855278292905924961167318952564194287898473473535239597666074624,
   7507516828804700229971157695509256861311759593549503536677899390762631562619231707947410198580331380848554019184705462619182690666302243261761460906639905160039726922590902577336628349889145412319979767917902626154330339044684617119264613887239597666074624,
   762939453125,
   610351562500,
   488281250000,
   390625000000⟩

theorem p0_160_30_17_10_eq : p0_160_30_17_10 = mkPrecomp0 160 30 17 10 := by decide +kernel

/-! ### Section 3: Fast interval checker (`checkIntervalsFast2`) and soundness (`intervals_of_fast2`) -/

def rGridSortedGo (prev : ℚ) : List ℚ → Bool
  | [] => true
  | r :: rs => decide (prev ≤ r) && rGridSortedGo r rs

def rGridSorted : List ℚ → Bool
  | [] => true
  | r :: rs => decide (0 ≤ r) && rGridSortedGo r rs

def addAtNat : List ℕ → ℕ → ℕ → List ℕ
  | [], _, _ => []
  | w :: ws, 0, v => (w + v) :: ws
  | w :: ws, r + 1, v => w :: addAtNat ws r v

/-- Pure-`ℕ` Abel summation for one cell's staircase choices: quantizes `keep` down to `S64`
and accumulates `pN64 * (prevKN - kN)` at index `prevR` (zero `Rat.sub` / GCD). -/
def abelCellGo (dcTree : BinTree (ℕ × ℕ × ℚ)) (dcLen nR cid : ℕ) (pN64 : ℕ)
    (prevR prevKN : ℕ) (hasPrev : Bool) (maxR : ℕ) (W : List ℕ) :
    List ℕ → Option (ℕ × List ℕ)
  | [] =>
      if hasPrev then
        some (maxR, addAtNat W prevR (pN64 * prevKN))
      else some (maxR, W)
  | j :: rest =>
      if !(decide (j < dcLen)) then none
      else
        let (c, rIdx, keep) := dcTree.getD j (0, 0, 0)
        if !(decide (c = cid) && decide (rIdx < nR) && decide (0 ≤ keep)) then none
        else
          let kN := (keep.num.toNat * S64) / keep.den
          if !hasPrev then
            abelCellGo dcTree dcLen nR cid pN64 rIdx kN true (Nat.max maxR rIdx) W rest
          else if !(decide (prevR ≤ rIdx) && decide (kN ≤ prevKN)) then none
          else
            let wAdd := pN64 * (prevKN - kN)
            abelCellGo dcTree dcLen nR cid pN64 rIdx kN true (Nat.max maxR rIdx) (addAtNat W prevR wAdd) rest

def buildAbelWGo (dcTree : BinTree (ℕ × ℕ × ℚ)) (dcLen nR : ℕ) :
    ℕ → List ℕ → List (List ℕ) → ℕ → List ℕ → Option (ℕ × List ℕ)
  | _, [], [], maxR, W => some (maxR, W)
  | cid, pN64 :: ps, chs :: rest, maxR, W =>
      match abelCellGo dcTree dcLen nR cid pN64 0 0 false maxR W chs with
      | none => none
      | some (maxR', W') => buildAbelWGo dcTree dcLen nR (cid + 1) ps rest maxR' W'
  | _, _, _, _, _ => none

def natSortedGo (prev : ℕ) : List ℕ → Bool
  | [] => true
  | x :: xs => decide (prev ≤ x) && natSortedGo x xs

def natSorted : List ℕ → Bool
  | [] => true
  | x :: xs => natSortedGo x xs

def dotNat : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | _, [] => 0
  | w :: ws, e :: es => w * e + dotNat ws es

def mkCovTriples : List (ℚ × ℚ × ℚ) → List (ℕ × ℕ × ℕ)
  | [] => []
  | (p, m, v) :: rest =>
      let m2v := m * m + v
      ((p.num.toNat * S64 + p.den - 1) / p.den,
       (m.num.toNat * S64 + m.den - 1) / m.den,
       (m2v.num.toNat * S64 + m2v.den - 1) / m2v.den) :: mkCovTriples rest

def sumCovTriples : List (ℕ × ℕ × ℕ) → ℕ × ℕ
  | [] => (0, 0)
  | (pN, mN, m2vN) :: rest =>
      let (s1, s2) := sumCovTriples rest
      (s1 + pN * mN, s2 + pN * m2vN)

def covCellsPureNat (cAN cBN : ℕ) : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | (pN, mN, m2vN) :: rest =>
      let lin128 := cAN * mN + cBN * m2vN
      let term128 := Nat.min lin128 S128
      pN * term128 + covCellsPureNat cAN cBN rest

def sumPHNat : List ℚ → List ℚ → ℕ
  | [], _ => 0
  | _, [] => 0
  | p :: ps, h :: hs =>
      let t := p * h
      let n := (t.num.toNat * S96 + t.den - 1) / t.den
      n + sumPHNat ps hs

/-- Pure-`ℕ` tight upper bound on `excCells` (scaled by `S64 * S96`, zero `Rat` arithmetic). -/
def excCellsPureNat (xLo sbN sbD : ℕ) : List ℕ → List (ℕ × ℕ) → ℕ
  | [], _ => 0
  | _, [] => 0
  | pN64 :: ps, (hN, hD) :: hs =>
      let numA := xLo * hN * sbD
      let denA := hD * sbN
      let linN := (numA * S96 + denA - 1) / denA
      let termN :=
        if numA * 4294967296 ≤ denA then linN
        else
          let denArg := denA - hN * sbD
          let expBN :=
            if numA < 16 * denArg then
              let eU := expUpN S64 S64m1 numA denArg 12
              if eU ≤ S64 then 0
              else ((eU - S64) * S96 + eU - 1) / eU
            else S96
          Nat.min linN expBN
      pN64 * termN + excCellsPureNat xLo sbN sbD ps hs

def classLawHNat (scDen : ℕ) (bStar meanRest : ℚ) (yNat : ℕ) : ℕ :=
  let y : ℚ := (yNat : ℚ) / (scDen : ℚ)
  let h := (if y ≤ bStar then 0 else y - bStar) + meanRest
  (h.num.toNat * S96 + h.den - 1) / h.den

def classLawExcLinGo (scDen : ℕ) (bStar meanRest : ℚ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (wt, yNat) :: rest =>
      wt * classLawHNat scDen bStar meanRest yNat + classLawExcLinGo scDen bStar meanRest rest

def classLawExcHBar (scDen : ℕ) (cl : CLTable) (bStar meanRest : ℚ) : ℚ :=
  let s1 := classLawExcLinGo scDen bStar meanRest cl.states
  let hT := classLawHNat scDen bStar meanRest cl.yT
  let qN := (s1 + cl.rem * hT + cl.den - 1) / cl.den
  (qN : ℚ) / (S96 : ℚ)

def classLawExcFValNat (scDen xLo : ℕ) (bStar meanRest SsubB : ℚ) (yNat : ℕ) : ℕ :=
  let y : ℚ := (yNat : ℚ) / (scDen : ℚ)
  let h := (if y ≤ bStar then 0 else y - bStar) + meanRest
  let a0 := h / SsubB
  let lin := (xLo : ℚ) * a0
  let linN := (lin.num.toNat * S96 + lin.den - 1) / lin.den
  if lin ≤ 1 / (2 : ℚ) ^ 32 then linN
  else
    let arg := lin / (1 - a0)
    let expBN :=
      if arg < 16 then
        let eU := expUpN S64 S64m1 arg.num.toNat arg.den 12
        if eU ≤ S64 then 0
        else ((eU - S64) * S96 + eU - 1) / eU
      else S96
    Nat.min linN expBN

def classLawExcFastGo (scDen xLo : ℕ) (bStar meanRest SsubB : ℚ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (wt, yNat) :: rest =>
      wt * classLawExcFValNat scDen xLo bStar meanRest SsubB yNat +
        classLawExcFastGo scDen xLo bStar meanRest SsubB rest

def classLawExcFast (scDen xLo : ℕ) (cl : CLTable) (bStar meanRest SsubB : ℚ) : ℚ :=
  let s1 := classLawExcFastGo scDen xLo bStar meanRest SsubB cl.states
  let fT := classLawExcFValNat scDen xLo bStar meanRest SsubB cl.yT
  let qN := (s1 + cl.rem * fT + cl.den - 1) / cl.den
  (qN : ℚ) / (S96 : ℚ)

def excN6ValLin (D b : ℕ) (xLo : ℕ) (bStar bLoUb uLo binE hBar6 hBar7 : ℚ)
    (exactN6 : Option ExactN6Cert) : ℚ :=
  match exactN6 with
  | none => 0
  | some n6 =>
      let fac : ℚ := (xLo : ℚ) / ((2 : ℚ) ^ D - bStar)
      let f6 := fac * hBar6
      let f7 := fac * hBar7
      let t8 :=
        if bLoUb * (2 ^ b : ℚ) * n6.pBin8Ge ≤ uLo * n6.price8Ge then
          bLoUb * (2 ^ b : ℚ) * n6.pBin8Ge
        else uLo * n6.price8Ge
      (bLoUb * (2 ^ b : ℚ) * (n6.pBin6 * f6 + n6.pBin7 * f7) + t8 + binE) / (2 * uLo)

def excN6ValTight (D b : ℕ) (p0 : Precomp0) (xLo : ℕ) (bStar bLoUb uLo binE : ℚ)
    (exactN6 : Option ExactN6Cert) : ℚ :=
  match exactN6 with
  | none => 0
  | some n6 =>
      let SsubB : ℚ := (2 : ℚ) ^ D - bStar
      let cl6 := p0.cl.getD 2 ⟨[], 0, 0, 1, [], 0, 0⟩
      let cl7 := p0.cl.getD 3 ⟨[], 0, 0, 1, [], 0, 0⟩
      let f6 := classLawExcFast p0.scDen xLo cl6 bStar n6.meanRest SsubB
      let f7 := classLawExcFast p0.scDen xLo cl7 bStar n6.meanRest SsubB
      let t8 :=
        if bLoUb * (2 ^ b : ℚ) * n6.pBin8Ge ≤ uLo * n6.price8Ge then
          bLoUb * (2 ^ b : ℚ) * n6.pBin8Ge
        else uLo * n6.price8Ge
      (bLoUb * (2 ^ b : ℚ) * (n6.pBin6 * f6 + n6.pBin7 * f7) + t8 + binE) / (2 * uLo)

def okExactN6Fast (p0 : Precomp0) (bStar S : ℚ) (exactN6 : Option ExactN6Cert) : Bool :=
  match exactN6 with
  | none => true
  | some n6 =>
      let cl6 := p0.cl.getD 2 ⟨[], 0, 0, 1, [], 0, 0⟩
      let cl7 := p0.cl.getD 3 ⟨[], 0, 0, 1, [], 0, 0⟩
      decide ((cl6.y0 : ℚ) / (p0.scDen : ℚ) + n6.meanRest < S - bStar) &&
      decide ((cl7.y0 : ℚ) / (p0.scDen : ℚ) + n6.meanRest < S - bStar)

structure IvCache where
  hasCands : Bool
  prevCands : List (List ℕ)
  prevMaxR : ℕ
  prevW : List ℕ
  hasExc : Bool
  prevExcIdx : ℕ
  prevBStar : ℚ
  prevSbN : ℕ
  prevSbD : ℕ
  prevHPairs : List (ℕ × ℕ)
  prevAllLt : Bool
  prevSumPH : ℕ
  prevHBar6 : ℚ
  prevHBar7 : ℚ

def fetchExcCache (p0 : Precomp0) (envE : PoisEnvCert) (exactN6 : Option ExactN6Cert)
    (aux : UnifiedFastAux) (S : ℚ) (excIdx : ℕ) (ca : IvCache) :
    ℚ × ℕ × ℕ × List (ℕ × ℕ) × Bool × ℕ × ℚ × ℚ × IvCache :=
  if ca.hasExc && ca.prevExcIdx == excIdx then
    (ca.prevBStar, ca.prevSbN, ca.prevSbD, ca.prevHPairs,
     ca.prevAllLt, ca.prevSumPH, ca.prevHBar6, ca.prevHBar7, ca)
  else
    let (bs, hs) := aux.excVals.getD excIdx (0, [])
    let sb := S - bs
    let sbn := sb.num.toNat
    let sbd := sb.den
    let allLt := hs.all (fun h => decide (0 ≤ h) && decide (h < sb))
    let sPH := sumPHNat envE.cellP hs
    let hPairs := hs.map fun h => (h.num.toNat, h.den)
    let (hb6, hb7) :=
      match exactN6 with
      | none => (0, 0)
      | some n6 =>
          let cl6 := p0.cl.getD 2 ⟨[], 0, 0, 1, [], 0, 0⟩
          let cl7 := p0.cl.getD 3 ⟨[], 0, 0, 1, [], 0, 0⟩
          (classLawExcHBar p0.scDen cl6 bs n6.meanRest,
           classLawExcHBar p0.scDen cl7 bs n6.meanRest)
    (bs, sbn, sbd, hPairs, allLt, sPH, hb6, hb7,
      { ca with
        hasExc := true, prevExcIdx := excIdx, prevBStar := bs, prevSbN := sbn, prevSbD := sbd,
        prevHPairs := hPairs, prevAllLt := allLt, prevSumPH := sPH, prevHBar6 := hb6, prevHBar7 := hb7 })

def fetchCandsCache (aux : UnifiedFastAux) (nR : ℕ) (cellPLoN64 : List ℕ)
    (candChoices : List (List ℕ)) (ca1 : IvCache) : Option (ℕ × List ℕ × IvCache) :=
  if ca1.hasCands && ca1.prevCands == candChoices then
    some (ca1.prevMaxR, ca1.prevW, ca1)
  else
    match buildAbelWGo aux.dcTree aux.dcLen nR 0 cellPLoN64 candChoices 0 (List.replicate nR 0) with
    | none => none
    | some (mR, W) =>
        some (mR, W, { ca1 with hasCands := true, prevCands := candChoices, prevMaxR := mR, prevW := W })

def checkIntervalFast2Bellman (D v b : ℕ) (p0 : Precomp0)
    (envE envD : PoisEnvCert) (exactN6 : Option ExactN6Cert) (aux : UnifiedFastAux)
    (S : ℚ) (S_nat nR : ℕ) (c1Q : ℚ) (rGridPairs : List (ℕ × ℕ))
    (cellPEN64 cellPLoN64 : List ℕ) (covTriples : List (ℕ × ℕ × ℕ))
    (covSumPM covSumPM2V oneSubTailE oneSubTailD : ℚ)
    (iv : IntervalCert)
    (uLo uHi lwHi binE binD bStar : ℚ) (sbN sbD : ℕ) (excHPairs : List (ℕ × ℕ))
    (bLoUb excRest excRatLin lossRat meanP_mul gNewRat price2Rat pfLo wMinLo covAQ l1Q targetRat : ℚ)
    (ca1 : IvCache) : Option IvCache :=
  let (nearThr, nearCells) := aux.nearSums.getD iv.nearIdx (0, 0)
  let (p1ThrRaw, p1Cells) := aux.p1Sums.getD iv.p1Idx (0, 0)
  let useTabs := decide (iv.nearIdx < aux.nearSums.length) && decide (iv.p1Idx < aux.p1Sums.length) &&
    decide (nearThr = p1ThrRaw)
  let p1Thr := if useTabs then p1ThrRaw else 0
  let p1Hinge := if useTabs then (nearCells + envE.restP) / oneSubTailE + S * binE else meanP_mul
  let p1Prob := if useTabs then (p1Cells + envE.restProb) / oneSubTailE + binE else 1
  let cA := (covAQ / 2 + uHi * c1Q / 6) * uHi
  let cB := uHi * uHi / 6
  let covCellsLin : ℚ := cA * covSumPM + cB * covSumPM2V
  let mkCovRat (cc : ℚ) : ℚ := ((cc + envE.restProb) / oneSubTailE + binE) / 2
  let covRatLin := mkCovRat covCellsLin
  let ccArg := ((iv.xHi : ℚ) * ((v + 1 : ℕ) : ℚ)) / (S - ((v + 1 : ℕ) : ℚ))
  if !(decide (0 ≤ ccArg) && decide (ccArg < 16)) then none
  else
    let ccUpN := expUpN S64 S64m1 ccArg.num.toNat ccArg.den 10
    let ccLo : ℚ := (S64 : ℚ) / (ccUpN : ℚ)
    let dcap := iv.bHi / 1561
    let sCap := iv.rCap * iv.bHi
    let hRat := (uHi * p1Hinge + (l1Q + uHi * p1Thr) * p1Prob) / 2
    let okPre :=
      decide (2 ≤ iv.xLo) &&
      decide (0 < iv.bHi) &&
      decide (0 ≤ iv.rCap) && decide (iv.rCap ≤ 1) &&
      decide (0 ≤ cA) && decide (0 ≤ cB) &&
      decide (0 ≤ p1Thr) && decide (0 ≤ l1Q) && decide (0 ≤ lwHi) &&
      decide (sCap + 3 * dcap ≤ (1 / 2 : ℚ) * (1 - 1 / S) * pfLo * iv.bHi) &&
      decide (sCap + 3 * dcap ≤ pfLo * ccLo * iv.bHi) &&
      decide (covAQ + uHi * (c1Q + 3) + sCap + 2 * dcap ≤ wMinLo * pfLo * iv.bHi) &&
      decide (covAQ + uHi * (c1Q + 3) + sCap + 2 * dcap + wMinLo * pfLo * (3 * uHi) ≤ wMinLo * pfLo) &&
      decide (l1Q + uHi * p1Thr ≤ wMinLo * pfLo * iv.bHi) &&
      decide (l1Q + uHi * p1Thr + wMinLo * pfLo * (uHi * p1Thr) ≤ wMinLo * pfLo)
    if !okPre then none
    else
      let eNs := rGridPairs.map fun (rN, rD) =>
        expLowNat S64 ((iv.xHi - 1) * 1561 * rN) (S_nat * rD) iv.jDel
      if !(natSorted eNs && eNs.all (fun e => decide (S64 ≤ e))) then none
      else
        let efNs := eNs.map fun e => ((e - S64) * S64) / e
        match fetchCandsCache aux nR cellPLoN64 iv.candChoices ca1 with
        | none => none
        | some (mR, W, ca2) =>
            let okR := decide (mR < nR) && decide (aux.rGrid.getD mR 0 ≤ iv.rCap)
            if !okR then none
            else
              let dotVal := dotNat W efNs
              let dlbPois : ℚ := (iv.bHi / 1561) * ((dotVal : ℚ) / ((S128 : ℚ) * (S64 : ℚ)))
              let dcapRatHi : ℚ := if dcap / (2 * uLo) ≤ sCap / 2 then dcap / (2 * uLo) else sCap / 2
              let dlbPosRat : ℚ := (((iv.xLo - 1 : ℕ) : ℚ) / (iv.xLo : ℚ)) * (dlbPois / (2 * (((iv.xHi - 1 : ℕ) : ℚ) / S)))
              let dlbRat : ℚ :=
                if iv.useMulDelta then
                  dlbPosRat / oneSubTailD - dcapRatHi * (envD.tail / oneSubTailD + binD)
                else
                  dlbPosRat - dcapRatHi * (envD.tail + binD)
              let nearDropRat := ((2 : ℚ) ^ 32 / S) * (sCap + 3 * dcap) / 2
              if !(decide (0 ≤ dlbRat)) then none
              else
                let mkExcRat (ec en6 : ℚ) : ℚ := ((bLoUb * ec + excRest) / oneSubTailE + binE) / (2 * uLo) + en6
                let okTot :=
                  if decide (lossRat - dlbRat + excRatLin + covRatLin + hRat + gNewRat + price2Rat + nearDropRat ≤ targetRat) then true
                  else
                    let cAN := (cA.num.toNat * S64 + cA.den - 1) / cA.den
                    let cBN := (cB.num.toNat * S64 + cB.den - 1) / cB.den
                    let ccTight : ℚ := (covCellsPureNat cAN cBN covTriples : ℚ) / ((S128 : ℚ) * (S64 : ℚ))
                    let covRatTight := mkCovRat ccTight
                    if decide (lossRat - dlbRat + excRatLin + covRatTight + hRat + gNewRat + price2Rat + nearDropRat ≤ targetRat) then true
                    else
                      let ecTight : ℚ := (excCellsPureNat iv.xLo sbN sbD cellPEN64 excHPairs : ℚ) / ((S64 : ℚ) * (S96 : ℚ))
                      let en6Tight : ℚ := excN6ValTight D b p0 iv.xLo bStar bLoUb uLo binE exactN6
                      decide (lossRat - dlbRat + mkExcRat ecTight en6Tight + covRatTight + hRat + gNewRat + price2Rat + nearDropRat ≤ targetRat)
                if okTot then some ca2 else none

def checkIntervalFast2Body (D v b k N : ℕ) (p0 : Precomp0)
    (envE envD : PoisEnvCert) (exactN6 : Option ExactN6Cert) (aux : UnifiedFastAux)
    (S : ℚ) (S_nat Mscan nR : ℕ) (c1Q : ℚ) (rGridPairs : List (ℕ × ℕ))
    (cellPEN64 cellPLoN64 : List ℕ) (covTriples : List (ℕ × ℕ × ℕ))
    (covSumPM covSumPM2V oneSubTailE oneSubTailD : ℚ)
    (iv : IntervalCert) (uLo uHi : ℚ) (lmaxHi : ℕ) (lwHi binE binD bStar : ℚ)
    (sbN sbD : ℕ) (excHPairs : List (ℕ × ℕ)) (allHsLt : Bool) (sumPH : ℕ)
    (hBar6 hBar7 bLoUb : ℚ) (ca1 : IvCache) : Option IvCache :=
  let cStar := bStar / (1 - bStar / S) - 1
  let excRest := if bLoUb * envE.restProb ≤ uLo * envE.restP then bLoUb * envE.restProb else uLo * envE.restP
  let excN6Lin : ℚ := excN6ValLin D b iv.xLo bStar bLoUb uLo binE hBar6 hBar7 exactN6
  let excCellsLin : ℚ := (iv.xLo : ℚ) * ((sumPH : ℚ) / (S96 : ℚ)) / (S - bStar)
  let mkExcRat (ec en6 : ℚ) : ℚ := ((bLoUb * ec + excRest) / oneSubTailE + binE) / (2 * uLo) + en6
  let excRatLin := mkExcRat excCellsLin excN6Lin
  let lossRat := (1 - iv.bLo) / (2 * uLo)
  let meanP_mul := envE.meanPTot / oneSubTailE + S * binE
  let gNewRat := (lwHi / 2) * (meanP_mul * (1 + (if iv.useBellman then ((k + 1 : ℕ) : ℚ) * (iv.bHi / 1561) else 0)))
  let price2Rat := (uHi * lwHi / 2) * meanP_mul
  let pfLo := 1 - 1 / (S - (iv.xHi : ℚ))
  let wMinArg := (2 * (iv.xHi : ℚ)) / (S - (iv.xHi : ℚ) - 1)
  if !(decide (0 ≤ wMinArg) && decide (wMinArg < 16)) then none
  else
    let wMinUpN := expUpN S64 S64m1 wMinArg.num.toNat wMinArg.den 10
    let wMinLo : ℚ := (S64 : ℚ) / (wMinUpN : ℚ)
    let covAQ : ℚ := (N : ℚ) / (2 : ℚ) ^ b + ((iv.xHi + (Mscan - 1) * lmaxHi : ℕ) : ℚ) / S
    let l1Q : ℚ := covAQ + uHi * c1Q
    let okCommon :=
      decide (1 ≤ iv.xLo) &&
      decide (iv.xLo ≤ iv.xHi) &&
      decide (2 * iv.xHi < S_nat) &&
      decide (iv.xHi + 2 ^ 32 + (Mscan - 1) * lmaxHi + (2 * Mscan - 1) ≤ S_nat) &&
      decide (iv.excIdx < aux.excVals.length) &&
      decide (0 ≤ bStar) && decide (bStar < S) &&
      decide (0 ≤ cStar) && decide (uLo * cStar < 16) &&
      (decide (cStar ≤ 1) ||
        let uc := uLo * cStar
        decide ((1 - uLo) * ((expUpN S64 S64m1 uc.num.toNat uc.den 14 : ℚ) / (S64 : ℚ)) ≤ 1)) &&
      decide (0 ≤ bLoUb) &&
      decide (0 ≤ iv.bLo) &&
      (decide (iv.bLo ≤ (1 - uLo) * (1 - uLo)) ||
        (decide ((iv.xLo : ℚ) / (S - 1) < 16) &&
         decide (iv.bLo * ((expUpN S64 S64m1 iv.xLo (S_nat - 1) 14 : ℚ) / (S64 : ℚ)) ≤ 1 - uLo))) &&
      decide (0 ≤ iv.bHi) &&
      (decide (iv.bHi ≤ (1 - 1 / S) * (1 - uHi) * (1 - uHi)) ||
        (decide ((iv.xHi : ℚ) / (S - 1) < 16) &&
         decide (iv.bHi * ((expUpN S64 S64m1 iv.xHi (S_nat - 1) 14 : ℚ) / (S64 : ℚ)) ≤ (1 - 1 / S) * (1 - uHi)))) &&
      allHsLt &&
      okExactN6Fast p0 bStar S exactN6
    if !okCommon then none
    else
      let targetRat : ℚ := (1 - 1 / (2 : ℚ) ^ 40) * (1 + 1 / (iv.xHi : ℚ))
      if !iv.useBellman then
        let okTot :=
          if decide (lossRat + excRatLin + gNewRat ≤ targetRat) then true
          else
            let ecTight : ℚ := (excCellsPureNat iv.xLo sbN sbD cellPEN64 excHPairs : ℚ) / ((S64 : ℚ) * (S96 : ℚ))
            let en6Tight : ℚ := excN6ValTight D b p0 iv.xLo bStar bLoUb uLo binE exactN6
            decide (lossRat + mkExcRat ecTight en6Tight + gNewRat ≤ targetRat)
        if okTot then some ca1 else none
      else
        checkIntervalFast2Bellman D v b p0 envE envD exactN6 aux S S_nat nR c1Q
          rGridPairs cellPEN64 cellPLoN64 covTriples covSumPM covSumPM2V oneSubTailE oneSubTailD
          iv uLo uHi lwHi binE binD bStar sbN sbD excHPairs
          bLoUb excRest excRatLin lossRat meanP_mul gNewRat price2Rat pfLo wMinLo covAQ l1Q targetRat ca1

def checkIntervalFast2Step (D v H b k N : ℕ) (p0 : Precomp0)
    (envE envD : PoisEnvCert) (exactN6 : Option ExactN6Cert) (aux : UnifiedFastAux)
    (S : ℚ) (S_nat Mscan nR : ℕ) (c1Q : ℚ) (rGridPairs : List (ℕ × ℕ))
    (cellPEN64 cellPLoN64 : List ℕ) (covTriples : List (ℕ × ℕ × ℕ))
    (covSumPM covSumPM2V oneSubTailE oneSubTailD : ℚ)
    (iv : IntervalCert) (ca : IvCache) : Option IvCache :=
  let uLo : ℚ := (iv.xLo : ℚ) / S
  let uHi : ℚ := (iv.xHi : ℚ) / S
  let lmaxHi := lmaxB H b iv.xHi
  let denHi : ℚ := S - ((iv.xHi + 2 ^ 32 + (Mscan - 1) * lmaxHi : ℕ) : ℚ)
  let lwHi : ℚ := (2 * (Mscan : ℚ) - 1) / ((Mscan : ℚ) * denHi)
  let xlw := (iv.xHi : ℚ) * lwHi
  let rTilt : ℕ := binTilt D iv.xHi
  let rTiltArg := ((rTilt - 1 : ℕ) : ℚ) * xlw
  if !(decide (0 ≤ rTiltArg) && decide (rTiltArg < 4096)) then none
  else
    let expTiltN := expUpN S64 S64m1 rTiltArg.num.toNat rTiltArg.den 12
    let expTiltQ : ℚ := (expTiltN : ℚ) / (S64 : ℚ)
    let binE := expTiltQ / (rTilt : ℚ) ^ (envE.kMax + 1)
    let binD := expTiltQ / (rTilt : ℚ) ^ (envD.kMax + 1)
    let (bStar, sbN, sbD, excHPairs, allHsLt, sumPH, hBar6, hBar7, ca1) :=
      fetchExcCache p0 envE exactN6 aux S iv.excIdx ca
    let expLoU := expLowNat S64 iv.xLo S_nat 16
    let bLoUb : ℚ := (1 - uLo) * (S64 : ℚ) / (expLoU : ℚ)
    checkIntervalFast2Body D v b k N p0 envE envD exactN6 aux S S_nat Mscan nR c1Q
      rGridPairs cellPEN64 cellPLoN64 covTriples covSumPM covSumPM2V oneSubTailE oneSubTailD
      iv uLo uHi lmaxHi lwHi binE binD bStar sbN sbD excHPairs allHsLt sumPH hBar6 hBar7 bLoUb ca1

def checkIntervalsFast2Go (D v H b k N : ℕ) (p0 : Precomp0)
    (envE envD : PoisEnvCert) (exactN6 : Option ExactN6Cert) (aux : UnifiedFastAux)
    (S : ℚ) (S_nat Mscan nR : ℕ) (c1Q : ℚ) (rGridPairs : List (ℕ × ℕ))
    (cellPEN64 cellPLoN64 : List ℕ) (covTriples : List (ℕ × ℕ × ℕ))
    (covSumPM covSumPM2V oneSubTailE oneSubTailD : ℚ) :
    List IntervalCert → IvCache → Bool
  | [], _ => true
  | iv :: rest, ca =>
      match checkIntervalFast2Step D v H b k N p0 envE envD exactN6 aux S S_nat Mscan nR c1Q
          rGridPairs cellPEN64 cellPLoN64 covTriples covSumPM covSumPM2V oneSubTailE oneSubTailD iv ca with
      | none => false
      | some ca' =>
          checkIntervalsFast2Go D v H b k N p0 envE envD exactN6 aux S S_nat Mscan nR c1Q
            rGridPairs cellPEN64 cellPLoN64 covTriples covSumPM covSumPM2V oneSubTailE oneSubTailD rest ca'

def checkIntervalsFast2 (D v H b k a N : ℕ) (p0 : Precomp0)
    (envE envD : PoisEnvCert) (exactN6 : Option ExactN6Cert) (aux : UnifiedFastAux)
    (ivs : List IntervalCert) : Bool :=
  if !(rGridSorted aux.rGrid &&
       envD.cellPLo.all (fun p => decide (0 ≤ p)) &&
       aux.covInfo.all (fun (p, m, v) => decide (0 ≤ p) && decide (0 ≤ m) && decide (0 ≤ m * m + v)) &&
       decide (0 < 1 - envE.tail) && decide (0 < 1 - envD.tail) &&
       (match exactN6 with
        | none => true
        | some n6 => decide (0 ≤ n6.meanRest) && decide (0 ≤ n6.pBin6) && decide (0 ≤ n6.pBin7))) then false
  else
    let _ := a
    let S_nat : ℕ := 2 ^ D
    let S : ℚ := (S_nat : ℚ)
    let Mscan := scanMb H b
    let nR := aux.rGrid.length
    let c1Q : ℚ := (2 : ℚ) - (1 : ℚ) / (2 : ℚ) ^ (H - b)
    let rGridPairs := aux.rGrid.map fun r => (r.num.toNat, r.den)
    let cellPEN64 := envE.cellP.map fun p => (p.num.toNat * S64 + p.den - 1) / p.den
    let cellPLoN64 := envD.cellPLo.map fun p => (p.num.toNat * S64) / p.den
    let covTriples := mkCovTriples aux.covInfo
    let (sPM, sPM2V) := sumCovTriples covTriples
    let covSumPM : ℚ := (sPM : ℚ) / (S128 : ℚ)
    let covSumPM2V : ℚ := (sPM2V : ℚ) / (S128 : ℚ)
    checkIntervalsFast2Go D v H b k N p0 envE envD exactN6 aux S S_nat Mscan nR c1Q
      rGridPairs cellPEN64 cellPLoN64 covTriples covSumPM covSumPM2V (1 - envE.tail) (1 - envD.tail) ivs
      ⟨false, [], 0, [], false, 0, 0, 0, 1, [], false, 0, 0, 0⟩

theorem list_all_append_left {α : Type} {p : α → Bool} {l₁ l₂ : List α}
    (h : (l₁ ++ l₂).all p = true) : l₁.all p = true := by
  rw [List.all_append, Bool.and_eq_true] at h; exact h.1

theorem list_all_append_right {α : Type} {p : α → Bool} {l₁ l₂ : List α}
    (h : (l₁ ++ l₂).all p = true) : l₂.all p = true := by
  rw [List.all_append, Bool.and_eq_true] at h; exact h.2

/-! ### Section 3b: Soundness lemmas for `checkIntervalsFast2` -/

private theorem ite_not_false_bool {b x : Bool} (h : (if !b then false else x) = true) :
    b = true ∧ x = true := by
  cases b
  · simp at h
  · simp at h; exact ⟨rfl, h⟩

theorem allZipFast_len' {α β : Type} {p : α → β → Bool} :
    ∀ {as : List α} {bs : List β}, allZipFast p as bs = true → as.length = bs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
      simp only [allZipFast, Bool.and_eq_true] at h; simp [allZipFast_len' h.2]
  | [], _ :: _, h => by simp [allZipFast] at h
  | _ :: _, [], h => by simp [allZipFast] at h

theorem allZipFast_getD' {α β : Type} {p : α → β → Bool} (da : α) (db : β) :
    ∀ {as : List α} {bs : List β}, allZipFast p as bs = true →
      ∀ i, i < as.length → p (as.getD i da) (bs.getD i db) = true
  | [], [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, _ :: _, h, 0, _ => by simp only [allZipFast, Bool.and_eq_true] at h; exact h.1
  | _ :: as, _ :: bs, h, i + 1, hi => by
      simp only [allZipFast, Bool.and_eq_true] at h
      exact allZipFast_getD' da db h.2 i (Nat.lt_of_succ_lt_succ hi)
  | [], _ :: _, h, _, _ => by simp [allZipFast] at h
  | _ :: _, [], h, _, _ => by simp [allZipFast] at h

theorem sumZipFast_eq_range' {α β : Type} (f : α → β → ℚ) (da : α) (db : β) :
    ∀ (as : List α) (bs : List β) (n : ℕ), as.length = n → bs.length = n →
      ((List.range n).map fun i => f (as.getD i da) (bs.getD i db)).sum = sumZipFast f as bs
  | [], [], 0, _, _ => rfl
  | a :: as, b :: bs, n + 1, ha, hb => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at ha hb
      rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
      simp only [List.getD_cons_zero, sumZipFast, Function.comp_def, List.getD_cons_succ]
      congr 1; exact sumZipFast_eq_range' f da db as bs n ha hb
  | [], _ :: _, _, ha, hb => by simp at ha hb; omega
  | _ :: _, [], _, ha, hb => by simp at ha hb; omega
  | [], [], _ + 1, ha, _ => by simp at ha
  | _ :: _, _ :: _, 0, ha, _ => by simp at ha

theorem checkCovInfo_sum_eq' {D H b k a : ℕ} {envE : PoisEnvCert}
    (f : ℚ → ℚ → ℚ → ℚ) :
    ∀ (ps : List ℚ) (cs : List UCell) (info : List (ℚ × ℚ × ℚ)),
      checkCovInfo D H b k a envE ps cs info = true →
      ((List.range cs.length).map fun i =>
        let p := ps.getD i 0
        let c := cs.getD i defUCell
        f p (cellMeanHi D H b k a 0 envE c) (cellVarHi D H b k a 0 envE c)).sum =
      (info.map fun (p, m, v) => f p m v).sum
  | [], [], [], _ => rfl
  | p :: ps, c :: cs, (p', m', v') :: rest, h => by
      simp only [checkCovInfo, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, hrest⟩
      simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons,
        List.map_map, Function.comp_def, List.getD_cons_zero, List.getD_cons_succ]
      congr 1; exact checkCovInfo_sum_eq' f ps cs rest hrest
  | [], _ :: _, _, h => by simp [checkCovInfo] at h
  | _ :: _, [], _, h => by simp [checkCovInfo] at h
  | _ :: _, _ :: _, [], h => by simp [checkCovInfo] at h
  | [], [], _ :: _, h => by simp [checkCovInfo] at h

theorem list_getD_map_lt {α β : Type} (f : α → β) :
    ∀ (xs : List α) (i : ℕ) (da : α) (db : β), i < xs.length →
      (xs.map f).getD i db = f (xs.getD i da)
  | [], _, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _, _, _ => rfl
  | _ :: xs, i + 1, da, db, h => list_getD_map_lt f xs i da db (Nat.lt_of_succ_lt_succ h)

private theorem rGridSortedGo_le :
    ∀ (prev : ℚ) (rs : List ℚ), rGridSortedGo prev rs = true →
      (∀ i < rs.length, prev ≤ rs.getD i 0) ∧
      (∀ i j, i ≤ j → j < rs.length → rs.getD i 0 ≤ rs.getD j 0)
  | _, [], _ => ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | prev, r :: rs, h => by
      simp only [rGridSortedGo, Bool.and_eq_true, decide_eq_true_eq] at h
      have ⟨hge, hmono⟩ := rGridSortedGo_le r rs h.2
      refine ⟨?_, ?_⟩
      · intro i hi
        cases i with
        | zero => exact h.1
        | succ i => exact le_trans h.1 (hge i (Nat.lt_of_succ_lt_succ hi))
      · intro i j hij hj
        cases i with
        | zero =>
          cases j with
          | zero => exact le_rfl
          | succ j => exact hge j (Nat.lt_of_succ_lt_succ hj)
        | succ i =>
          cases j with
          | zero => omega
          | succ j => exact hmono i j (Nat.le_of_succ_le_succ hij) (Nat.lt_of_succ_lt_succ hj)

theorem rGridSorted_spec {rs : List ℚ} (h : rGridSorted rs = true) :
    (∀ i < rs.length, 0 ≤ rs.getD i 0) ∧
    (∀ i j, i ≤ j → j < rs.length → rs.getD i 0 ≤ rs.getD j 0) := by
  cases rs with
  | nil => exact ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | cons r rs =>
      simp only [rGridSorted, Bool.and_eq_true, decide_eq_true_eq] at h
      have ⟨hge, hmono⟩ := rGridSortedGo_le r rs h.2
      refine ⟨?_, ?_⟩
      · intro i hi
        cases i with
        | zero => exact h.1
        | succ i => exact le_trans h.1 (hge i (Nat.lt_of_succ_lt_succ hi))
      · intro i j hij hj
        cases i with
        | zero =>
          cases j with
          | zero => exact le_rfl
          | succ j => exact hge j (Nat.lt_of_succ_lt_succ hj)
        | succ i =>
          cases j with
          | zero => omega
          | succ j => exact hmono i j (Nat.le_of_succ_le_succ hij) (Nat.lt_of_succ_lt_succ hj)

private theorem natSortedGo_le :
    ∀ (prev : ℕ) (xs : List ℕ), natSortedGo prev xs = true →
      (∀ i < xs.length, prev ≤ xs.getD i 0) ∧
      (∀ i j, i ≤ j → j < xs.length → xs.getD i 0 ≤ xs.getD j 0)
  | _, [], _ => ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | prev, x :: xs, h => by
      simp only [natSortedGo, Bool.and_eq_true, decide_eq_true_eq] at h
      have ⟨hge, hmono⟩ := natSortedGo_le x xs h.2
      refine ⟨?_, ?_⟩
      · intro i hi
        cases i with
        | zero => exact h.1
        | succ i => exact le_trans h.1 (hge i (Nat.lt_of_succ_lt_succ hi))
      · intro i j hij hj
        cases i with
        | zero =>
          cases j with
          | zero => exact le_rfl
          | succ j => exact hge j (Nat.lt_of_succ_lt_succ hj)
        | succ i =>
          cases j with
          | zero => omega
          | succ j => exact hmono i j (Nat.le_of_succ_le_succ hij) (Nat.lt_of_succ_lt_succ hj)

private theorem natSorted_mono {xs : List ℕ} (h : natSorted xs = true) :
    ∀ i j, i ≤ j → j < xs.length → xs.getD i 0 ≤ xs.getD j 0 := by
  cases xs with
  | nil => intro _ _ _ hj; exact absurd hj (Nat.not_lt_zero _)
  | cons x xs =>
      have ⟨hge, hmono⟩ := natSortedGo_le x xs h
      intro i j hij hj
      cases i with
      | zero =>
        cases j with
        | zero => exact le_rfl
        | succ j => exact hge j (Nat.lt_of_succ_lt_succ hj)
      | succ i =>
        cases j with
        | zero => omega
        | succ j => exact hmono i j (Nat.le_of_succ_le_succ hij) (Nat.lt_of_succ_lt_succ hj)

theorem addAtNat_length : ∀ (W : List ℕ) (r v : ℕ), (addAtNat W r v).length = W.length
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: ws, r + 1, v => by simp [addAtNat, addAtNat_length ws r v]

theorem dotNat_addAtNat :
    ∀ (W E : List ℕ) (r v : ℕ), r < W.length → r < E.length →
      dotNat (addAtNat W r v) E = dotNat W E + v * E.getD r 0
  | [], _, _, _, hr, _ => absurd hr (Nat.not_lt_zero _)
  | _ :: _, [], _, _, _, hr => absurd hr (Nat.not_lt_zero _)
  | w :: ws, e :: es, 0, v, _, _ => by
      simp only [addAtNat, dotNat, List.getD_cons_zero]
      ring
  | w :: ws, e :: es, r + 1, v, hr1, hr2 => by
      simp only [addAtNat, dotNat, List.getD_cons_succ]
      rw [dotNat_addAtNat ws es r v (Nat.lt_of_succ_lt_succ hr1) (Nat.lt_of_succ_lt_succ hr2)]
      ring

theorem dotNat_replicate_zero : ∀ (n : ℕ) (E : List ℕ), dotNat (List.replicate n 0) E = 0
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, _ :: es => by simp [List.replicate_succ, dotNat, dotNat_replicate_zero n es]

theorem qToN64Lo_le_self {q : ℚ} (hq : 0 ≤ q) :
    (((q.num.toNat * S64) / q.den : ℕ) : ℚ) / (S64 : ℚ) ≤ q := by
  have hS64 : (0 : ℚ) < (S64 : ℚ) := by rw [S64_cast]; positivity
  have hd : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast q.den_pos
  have h1 := nat_div_le_div (q.num.toNat * S64) q.den q.den_pos
  have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hS64)
  have heq : ((q.num.toNat * S64 : ℕ) : ℚ) / (q.den : ℚ) / (S64 : ℚ) = q := by
    conv_rhs => rw [← rat_nonneg_eq_div hq]
    push_cast; field_simp
  rwa [heq] at h2

theorem qToN64Up_ge_self {q : ℚ} (hq : 0 ≤ q) :
    q ≤ (((q.num.toNat * S64 + q.den - 1) / q.den : ℕ) : ℚ) / (S64 : ℚ) := by
  have hS64 : (0 : ℚ) < (S64 : ℚ) := by rw [S64_cast]; positivity
  have hd : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast q.den_pos
  have h1 := div_le_cdiv_nat (q.num.toNat * S64) q.den q.den_pos
  have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hS64)
  have heq : ((q.num.toNat * S64 : ℕ) : ℚ) / (q.den : ℚ) / (S64 : ℚ) = q := by
    conv_rhs => rw [← rat_nonneg_eq_div hq]
    push_cast; field_simp
  rwa [heq] at h2

theorem qToN96Up_ge_self {q : ℚ} (hq : 0 ≤ q) :
    q ≤ (((q.num.toNat * S96 + q.den - 1) / q.den : ℕ) : ℚ) / (S96 : ℚ) := by
  have hS96 : (0 : ℚ) < (S96 : ℚ) := by rw [S96_cast]; positivity
  have hd : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast q.den_pos
  have h1 := div_le_cdiv_nat (q.num.toNat * S96) q.den q.den_pos
  have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hS96)
  have heq : ((q.num.toNat * S96 : ℕ) : ℚ) / (q.den : ℚ) / (S96 : ℚ) = q := by
    conv_rhs => rw [← rat_nonneg_eq_div hq]
    push_cast; field_simp
  rwa [heq] at h2

private theorem abelCellGo_spec {dcTree : BinTree (ℕ × ℕ × ℚ)} {expTree : BinTree ℚ}
    {dcLen nR cid pN64 : ℕ} {p : ℚ} {E : List ℕ} {F : ℕ → ℚ}
    (hElen : E.length = nR)
    (hFexp : ∀ r < nR, expTree.getD r 0 = F r)
    (hFnn : ∀ r < nR, 0 ≤ F r)
    (hEleF : ∀ r < nR, (E.getD r 0 : ℚ) / (S64 : ℚ) ≤ F r)
    (hFmono : ∀ r₁ r₂, r₁ ≤ r₂ → r₂ < nR → F r₁ ≤ F r₂)
    (hpNN : 0 ≤ p) (hpLe : (pN64 : ℚ) / (S64 : ℚ) ≤ p) :
    ∀ (chs : List ℕ) (prevR prevKN : ℕ) (hasPrev : Bool) (maxR : ℕ) (W W' : List ℕ) (maxR' : ℕ),
      W.length = nR → (hasPrev = true → prevR < nR) →
      abelCellGo dcTree dcLen nR cid pN64 prevR prevKN hasPrev maxR W chs = some (maxR', W') →
      W'.length = nR ∧ maxR ≤ maxR' ∧
      (∀ j ∈ chs, j < dcLen ∧ (dcTree.getD j (0, 0, 0)).1 = cid ∧
        (dcTree.getD j (0, 0, 0)).2.1 < nR ∧ (dcTree.getD j (0, 0, 0)).2.1 ≤ maxR') ∧
      (dotNat W' E : ℚ) / ((S128 : ℚ) * (S64 : ℚ)) ≤
        (dotNat W E : ℚ) / ((S128 : ℚ) * (S64 : ℚ)) +
        (if hasPrev then ((pN64 : ℚ) / (S64 : ℚ)) * ((prevKN : ℚ) / (S64 : ℚ)) * F prevR else 0) +
        p * staircaseValFast dcTree expTree (if hasPrev then F prevR else 0) chs
  | [], prevR, prevKN, hasPrev, maxR, W, W', maxR', hWlen, hPrevLt, hgo => by
      have hS64 : (0 : ℚ) < (S64 : ℚ) := by rw [S64_cast]; positivity
      have hS192 : (S128 : ℚ) * (S64 : ℚ) = (S64 : ℚ) * (S64 : ℚ) * (S64 : ℚ) := by
        rw [S128_cast, S64_cast]; ring
      unfold abelCellGo at hgo
      cases hasPrev
      · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hgo
        rcases hgo with ⟨rfl, rfl⟩
        exact ⟨hWlen, le_rfl, fun _ hj => by simp at hj, by simp [staircaseValFast]⟩
      · simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hgo
        rcases hgo with ⟨rfl, rfl⟩
        have hpr := hPrevLt rfl
        refine ⟨by rw [addAtNat_length, hWlen], le_rfl, fun _ hj => by simp at hj, ?_⟩
        rw [dotNat_addAtNat W E prevR (pN64 * prevKN) (by omega) (by omega)]
        simp only [↓reduceIte, staircaseValFast, mul_zero, add_zero]
        have hadd : ((dotNat W E + pN64 * prevKN * E.getD prevR 0 : ℕ) : ℚ) / ((S128 : ℚ) * (S64 : ℚ)) =
            (dotNat W E : ℚ) / ((S128 : ℚ) * (S64 : ℚ)) +
            ((pN64 : ℚ) / (S64 : ℚ)) * ((prevKN : ℚ) / (S64 : ℚ)) * ((E.getD prevR 0 : ℚ) / (S64 : ℚ)) := by
          push_cast; rw [hS192]; field_simp
        rw [hadd]
        have hm := mul_le_mul_of_nonneg_left (hEleF prevR hpr)
          (mul_nonneg (div_nonneg (Nat.cast_nonneg pN64) (le_of_lt hS64)) (div_nonneg (Nat.cast_nonneg prevKN) (le_of_lt hS64)))
        linarith
  | j :: rest, prevR, prevKN, hasPrev, maxR, W, W', maxR', hWlen, hPrevLt, hgo => by
      have hS64 : (0 : ℚ) < (S64 : ℚ) := by rw [S64_cast]; positivity
      have hS192 : (S128 : ℚ) * (S64 : ℚ) = (S64 : ℚ) * (S64 : ℚ) * (S64 : ℚ) := by
        rw [S128_cast, S64_cast]; ring
      unfold abelCellGo at hgo
      dsimp only at hgo
      have ⟨hjLt, hgo⟩ := ite_not_none_eq_some hgo
      rw [decide_eq_true_eq] at hjLt
      set t := dcTree.getD j (0, 0, 0)
      have ⟨hLeafOk, hgo⟩ := ite_not_none_eq_some hgo
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hLeafOk
      rcases hLeafOk with ⟨⟨hcEq, hrLt⟩, hKeepNN⟩
      set kN := (t.2.2.num.toNat * S64) / t.2.2.den
      have hkLe : (kN : ℚ) / (S64 : ℚ) ≤ t.2.2 := qToN64Lo_le_self hKeepNN
      cases hasPrev
      · simp only [Bool.not_false, ↓reduceIte] at hgo
        have ⟨hW'len, hMaxLe, hMemRest, hIneq⟩ :=
          abelCellGo_spec hElen hFexp hFnn hEleF hFmono hpNN hpLe
            rest t.2.1 kN true (Nat.max maxR t.2.1) W W' maxR' hWlen (fun _ => hrLt) hgo
        refine ⟨hW'len, le_trans (Nat.le_max_left _ _) hMaxLe, ?_, ?_⟩
        · intro j' hj'
          rw [List.mem_cons] at hj'
          rcases hj' with rfl | hj'
          · exact ⟨hjLt, hcEq, hrLt, le_trans (Nat.le_max_right _ _) hMaxLe⟩
          · exact hMemRest j' hj'
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hIneq ⊢
          unfold staircaseValFast; dsimp only
          rw [hFexp (dcTree.getD j (0, 0, 0)).2.1 hrLt]
          have hFrNN : 0 ≤ F (dcTree.getD j (0, 0, 0)).2.1 := hFnn t.2.1 hrLt
          simp only [hFrNN, ↓reduceIte, sub_zero]
          have hprod : ((pN64 : ℚ) / (S64 : ℚ)) * ((kN : ℚ) / (S64 : ℚ)) * F t.2.1 ≤ p * (F t.2.1 * t.2.2) := by
            have h1 := mul_le_mul hpLe hkLe (by positivity) hpNN
            have h2 := mul_le_mul_of_nonneg_right h1 hFrNN
            linarith
          change (dotNat W' E : ℚ) / ((S128 : ℚ) * (S64 : ℚ)) ≤
            (dotNat W E : ℚ) / ((S128 : ℚ) * (S64 : ℚ)) +
            p * (F t.2.1 * t.2.2 + staircaseValFast dcTree expTree (F t.2.1) rest)
          linarith
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hgo
        have ⟨hMono, hgo⟩ := ite_not_none_eq_some hgo
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hMono
        rcases hMono with ⟨hRle, hKle⟩
        have hpr := hPrevLt rfl
        set W1 := addAtNat W prevR (pN64 * (prevKN - kN))
        have hW1len : W1.length = nR := by rw [addAtNat_length, hWlen]
        have ⟨hW'len, hMaxLe, hMemRest, hIneq⟩ :=
          abelCellGo_spec hElen hFexp hFnn hEleF hFmono hpNN hpLe
            rest t.2.1 kN true (Nat.max maxR t.2.1) W1 W' maxR' hW1len (fun _ => hrLt) hgo
        refine ⟨hW'len, le_trans (Nat.le_max_left _ _) hMaxLe, ?_, ?_⟩
        · intro j' hj'
          rw [List.mem_cons] at hj'
          rcases hj' with rfl | hj'
          · exact ⟨hjLt, hcEq, hrLt, le_trans (Nat.le_max_right _ _) hMaxLe⟩
          · exact hMemRest j' hj'
        · simp only [↓reduceIte] at hIneq ⊢
          have hW1dot : (dotNat W1 E : ℚ) / ((S128 : ℚ) * (S64 : ℚ)) ≤
              (dotNat W E : ℚ) / ((S128 : ℚ) * (S64 : ℚ)) +
              ((pN64 : ℚ) / (S64 : ℚ)) * (((prevKN - kN : ℕ) : ℚ) / (S64 : ℚ)) * F prevR := by
            rw [dotNat_addAtNat W E prevR (pN64 * (prevKN - kN)) (by omega) (by omega)]
            have hadd : ((dotNat W E + pN64 * (prevKN - kN) * E.getD prevR 0 : ℕ) : ℚ) / ((S128 : ℚ) * (S64 : ℚ)) =
                (dotNat W E : ℚ) / ((S128 : ℚ) * (S64 : ℚ)) +
                ((pN64 : ℚ) / (S64 : ℚ)) * (((prevKN - kN : ℕ) : ℚ) / (S64 : ℚ)) * ((E.getD prevR 0 : ℚ) / (S64 : ℚ)) := by
              push_cast; rw [hS192]; field_simp
            rw [hadd]
            have hm := mul_le_mul_of_nonneg_left (hEleF prevR hpr)
              (mul_nonneg (div_nonneg (Nat.cast_nonneg pN64) (le_of_lt hS64)) (div_nonneg (Nat.cast_nonneg (prevKN - kN)) (le_of_lt hS64)))
            linarith
          unfold staircaseValFast; dsimp only
          rw [hFexp (dcTree.getD j (0, 0, 0)).2.1 hrLt]
          have hFle : F prevR ≤ F (dcTree.getD j (0, 0, 0)).2.1 := hFmono prevR t.2.1 hRle hrLt
          simp only [hFle, ↓reduceIte]
          have hsubCast : (((prevKN - kN : ℕ) : ℚ)) = (prevKN : ℚ) - (kN : ℚ) := Nat.cast_sub hKle
          have hAbel :
              ((pN64 : ℚ) / (S64 : ℚ)) * (((prevKN - kN : ℕ) : ℚ) / (S64 : ℚ)) * F prevR +
              ((pN64 : ℚ) / (S64 : ℚ)) * ((kN : ℚ) / (S64 : ℚ)) * F t.2.1 =
              ((pN64 : ℚ) / (S64 : ℚ)) * ((prevKN : ℚ) / (S64 : ℚ)) * F prevR +
              ((pN64 : ℚ) / (S64 : ℚ)) * ((kN : ℚ) / (S64 : ℚ)) * (F t.2.1 - F prevR) := by
            rw [hsubCast]; ring
          have hstepNN : 0 ≤ F t.2.1 - F prevR := sub_nonneg.mpr hFle
          have hprod : ((pN64 : ℚ) / (S64 : ℚ)) * ((kN : ℚ) / (S64 : ℚ)) * (F t.2.1 - F prevR) ≤
              p * ((F t.2.1 - F prevR) * t.2.2) := by
            have h1 := mul_le_mul hpLe hkLe (by positivity) hpNN
            have h2 := mul_le_mul_of_nonneg_right h1 hstepNN
            linarith
          change (dotNat W' E : ℚ) / ((S128 : ℚ) * (S64 : ℚ)) ≤
            (dotNat W E : ℚ) / ((S128 : ℚ) * (S64 : ℚ)) +
            ((pN64 : ℚ) / (S64 : ℚ)) * ((prevKN : ℚ) / (S64 : ℚ)) * F prevR +
            p * ((F t.2.1 - F prevR) * t.2.2 + staircaseValFast dcTree expTree (F t.2.1) rest)
          linarith

private theorem buildAbelWGo_spec {dcTree : BinTree (ℕ × ℕ × ℚ)} {expTree : BinTree ℚ}
    {dcLen nR : ℕ} {E : List ℕ} {F : ℕ → ℚ}
    (hElen : E.length = nR)
    (hFexp : ∀ r < nR, expTree.getD r 0 = F r)
    (hFnn : ∀ r < nR, 0 ≤ F r)
    (hEleF : ∀ r < nR, (E.getD r 0 : ℚ) / (S64 : ℚ) ≤ F r)
    (hFmono : ∀ r₁ r₂, r₁ ≤ r₂ → r₂ < nR → F r₁ ≤ F r₂) :
    ∀ (cid : ℕ) (ps : List ℚ) (chss : List (List ℕ)) (maxR : ℕ) (W W' : List ℕ) (maxR' : ℕ),
      ps.all (fun p => decide (0 ≤ p)) = true →
      W.length = nR →
      buildAbelWGo dcTree dcLen nR cid (ps.map fun p => (p.num.toNat * S64) / p.den) chss maxR W = some (maxR', W') →
      chss.length = ps.length ∧ W'.length = nR ∧ maxR ≤ maxR' ∧
      (∀ i < chss.length, ∀ j ∈ chss.getD i [],
        j < dcLen ∧ (dcTree.getD j (0, 0, 0)).1 = cid + i ∧
        (dcTree.getD j (0, 0, 0)).2.1 < nR ∧ (dcTree.getD j (0, 0, 0)).2.1 ≤ maxR') ∧
      (dotNat W' E : ℚ) / ((S128 : ℚ) * (S64 : ℚ)) ≤
        (dotNat W E : ℚ) / ((S128 : ℚ) * (S64 : ℚ)) +
        sumZipFast (fun p chs => p * staircaseValFast dcTree expTree 0 chs) ps chss
  | _, [], [], maxR, W, W', maxR', _, hWlen, hgo => by
      simp only [List.map_nil, buildAbelWGo, Option.some.injEq, Prod.mk.injEq] at hgo
      rcases hgo with ⟨rfl, rfl⟩
      exact ⟨rfl, hWlen, le_rfl, fun _ hi => absurd hi (Nat.not_lt_zero _), by simp [sumZipFast]⟩
  | cid, p :: ps, chs :: rest, maxR, W, W', maxR', hpAll, hWlen, hgo => by
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hpAll
      simp only [List.map_cons, buildAbelWGo] at hgo
      cases hc : abelCellGo dcTree dcLen nR cid ((p.num.toNat * S64) / p.den) 0 0 false maxR W chs with
      | none => simp [hc] at hgo
      | some res =>
        rcases res with ⟨mR1, W1⟩
        rw [hc] at hgo
        have ⟨hW1len, hmR1, hMem1, hIn1⟩ :=
          abelCellGo_spec hElen hFexp hFnn hEleF hFmono hpAll.1 (qToN64Lo_le_self hpAll.1)
            chs 0 0 false maxR W W1 mR1 hWlen (fun h => by simp at h) hc
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hIn1
        have ⟨hLenR, hW'len, hmR2, hMemR, hInR⟩ :=
          buildAbelWGo_spec hElen hFexp hFnn hEleF hFmono
            (cid + 1) ps rest mR1 W1 W' maxR' hpAll.2 hW1len hgo
        refine ⟨by simp [hLenR], hW'len, le_trans hmR1 hmR2, ?_, ?_⟩
        · intro i hi j hj
          cases i with
          | zero =>
            simp only [List.getD_cons_zero, Nat.add_zero] at hj ⊢
            have ⟨h1, h2, h3, h4⟩ := hMem1 j hj
            exact ⟨h1, h2, h3, le_trans h4 hmR2⟩
          | succ i =>
            simp only [List.getD_cons_succ] at hj
            have ⟨h1, h2, h3, h4⟩ := hMemR i (Nat.lt_of_succ_lt_succ hi) j hj
            exact ⟨h1, by omega, h3, h4⟩
        · simp only [sumZipFast]; linarith
  | _, [], _ :: _, _, _, _, _, _, _, hgo => by simp [buildAbelWGo] at hgo
  | _, _ :: _, [], _, _, _, _, _, _, hgo => by simp [buildAbelWGo] at hgo

theorem covCells_le_lin {cA cB : ℚ} (hcA : 0 ≤ cA) (hcB : 0 ≤ cB) :
    ∀ (info : List (ℚ × ℚ × ℚ)),
      info.all (fun (p, m, v) => decide (0 ≤ p) && decide (0 ≤ m) && decide (0 ≤ m * m + v)) = true →
      (info.map fun (p, m, v) =>
        let lin := cA * m + cB * (m * m + v)
        p * (if lin ≤ 1 then lin else 1)).sum ≤
      cA * ((sumCovTriples (mkCovTriples info)).1 : ℚ) / (S128 : ℚ) +
      cB * ((sumCovTriples (mkCovTriples info)).2 : ℚ) / (S128 : ℚ)
  | [], _ => by simp [mkCovTriples, sumCovTriples]
  | (p, m, v) :: rest, hall => by
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
      rcases hall with ⟨⟨⟨hp, hm⟩, hm2v⟩, hrest⟩
      simp only [List.map_cons, List.sum_cons, mkCovTriples, sumCovTriples]
      have ih := covCells_le_lin hcA hcB rest hrest
      have hS64 : (0 : ℚ) < (S64 : ℚ) := by rw [S64_cast]; positivity
      have hS128 : (S128 : ℚ) = (S64 : ℚ) * (S64 : ℚ) := by rw [S128_cast, S64_cast]; ring
      have hpU := qToN64Up_ge_self hp
      have hmU := qToN64Up_ge_self hm
      have hm2vU := qToN64Up_ge_self hm2v
      have hpm : p * m ≤ (((((p.num.toNat * S64 + p.den - 1) / p.den) *
          ((m.num.toNat * S64 + m.den - 1) / m.den) : ℕ) : ℚ) / (S128 : ℚ)) := by
        have h1 := mul_le_mul hpU hmU hm (by positivity)
        have heq : (((p.num.toNat * S64 + p.den - 1) / p.den : ℕ) : ℚ) / (S64 : ℚ) *
            ((((m.num.toNat * S64 + m.den - 1) / m.den : ℕ) : ℚ) / (S64 : ℚ)) =
            (((((p.num.toNat * S64 + p.den - 1) / p.den) *
              ((m.num.toNat * S64 + m.den - 1) / m.den) : ℕ) : ℚ) / (S128 : ℚ)) := by
          push_cast; rw [hS128]; ring
        rwa [heq] at h1
      have hpm2v : p * (m * m + v) ≤ (((((p.num.toNat * S64 + p.den - 1) / p.den) *
          (((m * m + v).num.toNat * S64 + (m * m + v).den - 1) / (m * m + v).den) : ℕ) : ℚ) / (S128 : ℚ)) := by
        have h1 := mul_le_mul hpU hm2vU hm2v (by positivity)
        have heq : (((p.num.toNat * S64 + p.den - 1) / p.den : ℕ) : ℚ) / (S64 : ℚ) *
            (((((m * m + v).num.toNat * S64 + (m * m + v).den - 1) / (m * m + v).den : ℕ) : ℚ) / (S64 : ℚ)) =
            (((((p.num.toNat * S64 + p.den - 1) / p.den) *
              (((m * m + v).num.toNat * S64 + (m * m + v).den - 1) / (m * m + v).den) : ℕ) : ℚ) / (S128 : ℚ)) := by
          push_cast; rw [hS128]; ring
        rwa [heq] at h1
      have hmin : p * (if cA * m + cB * (m * m + v) ≤ 1 then cA * m + cB * (m * m + v) else 1) ≤
          p * (cA * m + cB * (m * m + v)) := by
        apply mul_le_mul_of_nonneg_left _ hp
        split_ifs with h; · exact le_rfl
        · linarith
      have h1 := mul_le_mul_of_nonneg_left hpm hcA
      have h2 := mul_le_mul_of_nonneg_left hpm2v hcB
      have hsplit1 : cA * (((sumCovTriples (mkCovTriples rest)).1 +
          (p.num.toNat * S64 + p.den - 1) / p.den * ((m.num.toNat * S64 + m.den - 1) / m.den) : ℕ) : ℚ) / (S128 : ℚ) =
          cA * ((sumCovTriples (mkCovTriples rest)).1 : ℚ) / (S128 : ℚ) +
          cA * (((((p.num.toNat * S64 + p.den - 1) / p.den) *
            ((m.num.toNat * S64 + m.den - 1) / m.den) : ℕ) : ℚ) / (S128 : ℚ)) := by
        push_cast; ring
      have hsplit2 : cB * (((sumCovTriples (mkCovTriples rest)).2 +
          (p.num.toNat * S64 + p.den - 1) / p.den * (((m * m + v).num.toNat * S64 + (m * m + v).den - 1) / (m * m + v).den) : ℕ) : ℚ) / (S128 : ℚ) =
          cB * ((sumCovTriples (mkCovTriples rest)).2 : ℚ) / (S128 : ℚ) +
          cB * (((((p.num.toNat * S64 + p.den - 1) / p.den) *
            (((m * m + v).num.toNat * S64 + (m * m + v).den - 1) / (m * m + v).den) : ℕ) : ℚ) / (S128 : ℚ)) := by
        push_cast; ring
      rw [hsplit1, hsplit2]
      linarith

theorem covCells_le_pureNat {cA cB : ℚ} (hcA : 0 ≤ cA) (hcB : 0 ≤ cB) :
    ∀ (info : List (ℚ × ℚ × ℚ)),
      info.all (fun (p, m, v) => decide (0 ≤ p) && decide (0 ≤ m) && decide (0 ≤ m * m + v)) = true →
      (info.map fun (p, m, v) =>
        let lin := cA * m + cB * (m * m + v)
        p * (if lin ≤ 1 then lin else 1)).sum ≤
      (covCellsPureNat ((cA.num.toNat * S64 + cA.den - 1) / cA.den)
        ((cB.num.toNat * S64 + cB.den - 1) / cB.den) (mkCovTriples info) : ℚ) / ((S128 : ℚ) * (S64 : ℚ))
  | [], _ => by simp [mkCovTriples, covCellsPureNat]
  | (p, m, v) :: rest, hall => by
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
      rcases hall with ⟨⟨⟨hp, hm⟩, hm2v⟩, hrest⟩
      simp only [List.map_cons, List.sum_cons, mkCovTriples, covCellsPureNat]
      have ih := covCells_le_pureNat hcA hcB rest hrest
      have hS64 : (0 : ℚ) < (S64 : ℚ) := by rw [S64_cast]; positivity
      have hS128 : (S128 : ℚ) = (S64 : ℚ) * (S64 : ℚ) := by rw [S128_cast, S64_cast]; ring
      have hS128Pos : (0 : ℚ) < (S128 : ℚ) := by rw [S128_cast]; positivity
      set cAN := (cA.num.toNat * S64 + cA.den - 1) / cA.den
      set cBN := (cB.num.toNat * S64 + cB.den - 1) / cB.den
      set pN := (p.num.toNat * S64 + p.den - 1) / p.den
      set mN := (m.num.toNat * S64 + m.den - 1) / m.den
      set m2vN := ((m * m + v).num.toNat * S64 + (m * m + v).den - 1) / (m * m + v).den
      have hlinLe : cA * m + cB * (m * m + v) ≤ ((cAN * mN + cBN * m2vN : ℕ) : ℚ) / (S128 : ℚ) := by
        have h1 := mul_le_mul (qToN64Up_ge_self hcA) (qToN64Up_ge_self hm) hm (by positivity)
        have h2 := mul_le_mul (qToN64Up_ge_self hcB) (qToN64Up_ge_self hm2v) hm2v (by positivity)
        have heq : (cAN : ℚ) / (S64 : ℚ) * ((mN : ℚ) / (S64 : ℚ)) +
            (cBN : ℚ) / (S64 : ℚ) * ((m2vN : ℚ) / (S64 : ℚ)) =
            ((cAN * mN + cBN * m2vN : ℕ) : ℚ) / (S128 : ℚ) := by
          push_cast; rw [hS128]; ring
        linarith
      have hminLe : (if cA * m + cB * (m * m + v) ≤ 1 then cA * m + cB * (m * m + v) else 1) ≤
          ((Nat.min (cAN * mN + cBN * m2vN) S128 : ℕ) : ℚ) / (S128 : ℚ) := by
        have h1eq : (1 : ℚ) = (S128 : ℚ) / (S128 : ℚ) := (div_self (ne_of_gt hS128Pos)).symm
        by_cases hmn : cAN * mN + cBN * m2vN ≤ S128
        · simp only [Nat.min_def, hmn, ↓reduceIte]
          split_ifs with h
          · exact hlinLe
          · linarith
        · simp only [Nat.min_def, hmn, ↓reduceIte, ← h1eq]
          split_ifs with h
          · exact h
          · exact le_rfl
      have hminNN : 0 ≤ (if cA * m + cB * (m * m + v) ≤ 1 then cA * m + cB * (m * m + v) else 1) := by
        split_ifs
        · exact add_nonneg (mul_nonneg hcA hm) (mul_nonneg hcB hm2v)
        · exact zero_le_one
      have hterm : p * (if cA * m + cB * (m * m + v) ≤ 1 then cA * m + cB * (m * m + v) else 1) ≤
          ((pN * Nat.min (cAN * mN + cBN * m2vN) S128 : ℕ) : ℚ) / ((S128 : ℚ) * (S64 : ℚ)) := by
        have hm1 := mul_le_mul (qToN64Up_ge_self hp) hminLe hminNN (by positivity)
        have heq : (pN : ℚ) / (S64 : ℚ) * (((Nat.min (cAN * mN + cBN * m2vN) S128 : ℕ) : ℚ) / (S128 : ℚ)) =
            ((pN * Nat.min (cAN * mN + cBN * m2vN) S128 : ℕ) : ℚ) / ((S128 : ℚ) * (S64 : ℚ)) := by
          push_cast; ring
        rwa [heq] at hm1
      have hadd : ((pN * Nat.min (cAN * mN + cBN * m2vN) S128 +
          covCellsPureNat cAN cBN (mkCovTriples rest) : ℕ) : ℚ) / ((S128 : ℚ) * (S64 : ℚ)) =
          ((pN * Nat.min (cAN * mN + cBN * m2vN) S128 : ℕ) : ℚ) / ((S128 : ℚ) * (S64 : ℚ)) +
          (covCellsPureNat cAN cBN (mkCovTriples rest) : ℚ) / ((S128 : ℚ) * (S64 : ℚ)) := by
        push_cast; ring
      rw [hadd]
      linarith

theorem sumPHNat_ge {xLo : ℕ} {SsubB : ℚ} (hSb : 0 < SsubB) :
    ∀ (ps hs : List ℚ),
      ps.all (fun p => decide (0 ≤ p)) = true →
      hs.all (fun h => decide (0 ≤ h) && decide (h < SsubB)) = true →
      sumZipFast (fun p h =>
        let a0 := h / SsubB
        let lin := (xLo : ℚ) * a0
        let expB := if (xLo : ℚ) * a0 / (1 - a0) < 16 then 1 - 1 / expUp ((xLo : ℚ) * a0 / (1 - a0)) 12 64 else 1
        p * (if lin ≤ expB then lin else expB)) ps hs ≤
      (xLo : ℚ) * ((sumPHNat ps hs : ℕ) : ℚ) / (S96 : ℚ) / SsubB
  | [], _, _, _ => by simp [sumZipFast, sumPHNat]
  | _ :: _, [], _, _ => by simp [sumZipFast, sumPHNat]
  | p :: ps, h :: hs, hpAll, hhAll => by
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hpAll hhAll
      rcases hpAll with ⟨hp, hps⟩
      rcases hhAll with ⟨⟨hh, _⟩, hhs⟩
      simp only [sumZipFast, sumPHNat]
      have ih := sumPHNat_ge (xLo := xLo) hSb ps hs hps hhs
      have hterm : p * (if (xLo : ℚ) * (h / SsubB) ≤ (if (xLo : ℚ) * (h / SsubB) / (1 - h / SsubB) < 16 then
            1 - 1 / expUp ((xLo : ℚ) * (h / SsubB) / (1 - h / SsubB)) 12 64 else 1)
          then (xLo : ℚ) * (h / SsubB)
          else (if (xLo : ℚ) * (h / SsubB) / (1 - h / SsubB) < 16 then
            1 - 1 / expUp ((xLo : ℚ) * (h / SsubB) / (1 - h / SsubB)) 12 64 else 1)) ≤
          (xLo : ℚ) * ((((p * h).num.toNat * S96 + (p * h).den - 1) / (p * h).den : ℕ) : ℚ) / (S96 : ℚ) / SsubB := by
        have hmin : (if (xLo : ℚ) * (h / SsubB) ≤ (if (xLo : ℚ) * (h / SsubB) / (1 - h / SsubB) < 16 then
              1 - 1 / expUp ((xLo : ℚ) * (h / SsubB) / (1 - h / SsubB)) 12 64 else 1)
            then (xLo : ℚ) * (h / SsubB)
            else (if (xLo : ℚ) * (h / SsubB) / (1 - h / SsubB) < 16 then
              1 - 1 / expUp ((xLo : ℚ) * (h / SsubB) / (1 - h / SsubB)) 12 64 else 1)) ≤
            (xLo : ℚ) * (h / SsubB) := by
          by_cases hc : (xLo : ℚ) * (h / SsubB) ≤ (if (xLo : ℚ) * (h / SsubB) / (1 - h / SsubB) < 16 then
              1 - 1 / expUp ((xLo : ℚ) * (h / SsubB) / (1 - h / SsubB)) 12 64 else 1)
          · simp only [hc, ↓reduceIte]; exact le_rfl
          · simp only [hc, ↓reduceIte]; linarith
        have h1 := mul_le_mul_of_nonneg_left hmin hp
        have h2 := qToN96Up_ge_self (mul_nonneg hp hh)
        have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg xLo)
        have h4 := div_le_div_of_nonneg_right h3 (le_of_lt hSb)
        have heq1 : p * ((xLo : ℚ) * (h / SsubB)) = (xLo : ℚ) * (p * h) / SsubB := by ring
        have heq2 : (xLo : ℚ) * ((((p * h).num.toNat * S96 + (p * h).den - 1) / (p * h).den : ℕ) : ℚ) / (S96 : ℚ) / SsubB =
            (xLo : ℚ) * (((((p * h).num.toNat * S96 + (p * h).den - 1) / (p * h).den : ℕ) : ℚ) / (S96 : ℚ)) / SsubB := by
          ring
        linarith
      have hadd : (xLo : ℚ) * (((((p * h).num.toNat * S96 + (p * h).den - 1) / (p * h).den + sumPHNat ps hs : ℕ) : ℚ)) / (S96 : ℚ) / SsubB =
          (xLo : ℚ) * ((((p * h).num.toNat * S96 + (p * h).den - 1) / (p * h).den : ℕ) : ℚ) / (S96 : ℚ) / SsubB +
          (xLo : ℚ) * ((sumPHNat ps hs : ℕ) : ℚ) / (S96 : ℚ) / SsubB := by
        push_cast; ring
      rw [hadd]; linarith

theorem expUp_ge_one (x : ℚ) (s P : ℕ) (hx : 0 ≤ x) (hxLt : x < (2 : ℚ) ^ s) : 1 ≤ expUp x s P := by
  rw [expUp_def]
  have hsh : (0 : ℚ) < (2 : ℚ) ^ s := by positivity
  have h1 : 0 < 1 - x / (2 : ℚ) ^ s := sub_pos.mpr ((div_lt_one hsh).mpr hxLt)
  have h2 : 1 - x / (2 : ℚ) ^ s ≤ 1 := by
    have : 0 ≤ x / (2 : ℚ) ^ s := div_nonneg hx (le_of_lt hsh)
    linarith
  have h0 : 1 ≤ rup (1 / (1 - x / (2 : ℚ) ^ s)) P :=
    le_trans ((one_le_div h1).mpr h2) (le_rup _ P)
  have hloop : ∀ (k : ℕ) (y : ℚ), 1 ≤ y → 1 ≤ sqUp P k y := by
    intro k
    induction k with
    | zero => intro y hy; exact hy
    | succ k ih =>
        intro y hy
        simp only [sqUp]
        apply ih
        exact le_trans (by nlinarith : (1 : ℚ) ≤ y * y) (le_rup (y * y) P)
  exact hloop s _ h0

theorem excTerm_le_pureNat {xLo : ℕ} {SsubB h : ℚ}
    (hSb : 0 < SsubB) (hh : 0 ≤ h) (hhLt : h < SsubB) :
    let a0 := h / SsubB
    let lin := (xLo : ℚ) * a0
    let expB := if lin / (1 - a0) < 16 then 1 - 1 / expUp (lin / (1 - a0)) 12 64 else 1
    let numA := xLo * h.num.toNat * SsubB.den
    let denA := h.den * SsubB.num.toNat
    let linN := (numA * S96 + denA - 1) / denA
    let termN :=
      if numA * 4294967296 ≤ denA then linN
      else
        let denArg := denA - h.num.toNat * SsubB.den
        let expBN :=
          if numA < 16 * denArg then
            let eU := expUpN S64 S64m1 numA denArg 12
            if eU ≤ S64 then 0 else ((eU - S64) * S96 + eU - 1) / eU
          else S96
        Nat.min linN expBN
    0 ≤ (if lin ≤ expB then lin else expB) ∧
    (if lin ≤ expB then lin else expB) ≤ (termN : ℚ) / (S96 : ℚ) := by
  dsimp only
  have hS64 : (0 : ℚ) < (S64 : ℚ) := by rw [S64_cast]; positivity
  have hS96 : (0 : ℚ) < (S96 : ℚ) := by rw [S96_cast]; positivity
  have hSbN : 0 < SsubB.num.toNat := by
    have h1 : (0 : ℚ) < (SsubB.num.toNat : ℚ) / (SsubB.den : ℚ) := by rwa [rat_nonneg_eq_div (le_of_lt hSb)]
    have hd : (0 : ℚ) < (SsubB.den : ℚ) := by exact_mod_cast SsubB.den_pos
    rw [lt_div_iff₀ hd, zero_mul] at h1
    exact_mod_cast h1
  have hdenA : 0 < h.den * SsubB.num.toNat := Nat.mul_pos h.den_pos hSbN
  have hdenAQ : (0 : ℚ) < ((h.den * SsubB.num.toNat : ℕ) : ℚ) := by exact_mod_cast hdenA
  have hlinEq : (xLo : ℚ) * (h / SsubB) =
      ((xLo * h.num.toNat * SsubB.den : ℕ) : ℚ) / ((h.den * SsubB.num.toNat : ℕ) : ℚ) := by
    conv_lhs => rw [← rat_nonneg_eq_div hh, ← rat_nonneg_eq_div (le_of_lt hSb)]
    have hd1 : (h.den : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt h.den_pos)
    have hd2 : (SsubB.den : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt SsubB.den_pos)
    have hn2 : (SsubB.num.toNat : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hSbN)
    push_cast; field_simp
  have hlinNN : 0 ≤ (xLo : ℚ) * (h / SsubB) := mul_nonneg (Nat.cast_nonneg _) (div_nonneg hh (le_of_lt hSb))
  have ha0Lt1 : h / SsubB < 1 := (div_lt_one hSb).mpr hhLt
  have h1subPos : 0 < 1 - h / SsubB := sub_pos.mpr ha0Lt1
  have hargNN : 0 ≤ (xLo : ℚ) * (h / SsubB) / (1 - h / SsubB) := div_nonneg hlinNN (le_of_lt h1subPos)
  set expB := if (xLo : ℚ) * (h / SsubB) / (1 - h / SsubB) < 16 then
      1 - 1 / expUp ((xLo : ℚ) * (h / SsubB) / (1 - h / SsubB)) 12 64 else 1
  have hexpBNN : 0 ≤ expB := by
    dsimp only [expB]
    split_ifs with hlt
    · have hge1 := expUp_ge_one _ 12 64 hargNN (by linarith : _ < (2 : ℚ) ^ 12)
      have hinv : 1 / expUp ((xLo : ℚ) * (h / SsubB) / (1 - h / SsubB)) 12 64 ≤ 1 := by
        rw [div_le_one (by linarith)]; exact hge1
      linarith
    · exact zero_le_one
  refine ⟨by by_cases hc : (xLo : ℚ) * (h / SsubB) ≤ expB <;> simp only [hc, ↓reduceIte]; exact hlinNN; exact hexpBNN, ?_⟩
  have hlinN : (xLo : ℚ) * (h / SsubB) ≤
      (((xLo * h.num.toNat * SsubB.den * S96 + h.den * SsubB.num.toNat - 1) / (h.den * SsubB.num.toNat) : ℕ) : ℚ) / (S96 : ℚ) := by
    rw [hlinEq]
    have h1 := div_le_cdiv_nat (xLo * h.num.toNat * SsubB.den * S96) (h.den * SsubB.num.toNat) hdenA
    have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hS96)
    have heq : ((xLo * h.num.toNat * SsubB.den * S96 : ℕ) : ℚ) / ((h.den * SsubB.num.toNat : ℕ) : ℚ) / (S96 : ℚ) =
        ((xLo * h.num.toNat * SsubB.den : ℕ) : ℚ) / ((h.den * SsubB.num.toNat : ℕ) : ℚ) := by
      push_cast; field_simp
    rwa [heq] at h2
  by_cases hSmall : xLo * h.num.toNat * SsubB.den * 4294967296 ≤ h.den * SsubB.num.toNat
  · simp only [hSmall, ↓reduceIte]
    exact le_trans (by split_ifs <;> linarith) hlinN
  · simp only [hSmall, ↓reduceIte]
    -- Tight min(linN, expBN)
    have hCrossLt : h.num.toNat * SsubB.den < h.den * SsubB.num.toNat := by
      have h1 : (h.num.toNat : ℚ) / (h.den : ℚ) < (SsubB.num.toNat : ℚ) / (SsubB.den : ℚ) := by
        rwa [rat_nonneg_eq_div hh, rat_nonneg_eq_div (le_of_lt hSb)]
      have hd1 : (0 : ℚ) < (h.den : ℚ) := by exact_mod_cast h.den_pos
      have hd2 : (0 : ℚ) < (SsubB.den : ℚ) := by exact_mod_cast SsubB.den_pos
      rw [div_lt_div_iff₀ hd1 hd2, mul_comm (SsubB.num.toNat : ℚ)] at h1
      exact_mod_cast h1
    have hdenArgPos : 0 < h.den * SsubB.num.toNat - h.num.toNat * SsubB.den := Nat.sub_pos_of_lt hCrossLt
    have hargEq : (xLo : ℚ) * (h / SsubB) / (1 - h / SsubB) =
        ((xLo * h.num.toNat * SsubB.den : ℕ) : ℚ) / ((h.den * SsubB.num.toNat - h.num.toNat * SsubB.den : ℕ) : ℚ) := by
      conv_lhs => rw [← rat_nonneg_eq_div hh, ← rat_nonneg_eq_div (le_of_lt hSb)]
      rw [Nat.cast_sub (le_of_lt hCrossLt)]
      have hd1 : (h.den : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt h.den_pos)
      have hd2 : (SsubB.den : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt SsubB.den_pos)
      have hn2 : (SsubB.num.toNat : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hSbN)
      have hdiff : (h.den : ℚ) * (SsubB.num.toNat : ℚ) - (h.num.toNat : ℚ) * (SsubB.den : ℚ) ≠ 0 := by
        have : ((h.num.toNat * SsubB.den : ℕ) : ℚ) < ((h.den * SsubB.num.toNat : ℕ) : ℚ) := by exact_mod_cast hCrossLt
        push_cast at this; linarith
      push_cast; field_simp
    have hexpBLe : (if (xLo : ℚ) * (h / SsubB) / (1 - h / SsubB) < 16 then
        1 - 1 / expUp ((xLo : ℚ) * (h / SsubB) / (1 - h / SsubB)) 12 64 else 1) ≤
        ((if xLo * h.num.toNat * SsubB.den < 16 * (h.den * SsubB.num.toNat - h.num.toNat * SsubB.den) then
          let eU := expUpN S64 S64m1 (xLo * h.num.toNat * SsubB.den) (h.den * SsubB.num.toNat - h.num.toNat * SsubB.den) 12
          if eU ≤ S64 then 0 else ((eU - S64) * S96 + eU - 1) / eU
         else S96 : ℕ) : ℚ) / (S96 : ℚ) := by
      have hcondIff : ((xLo : ℚ) * (h / SsubB) / (1 - h / SsubB) < 16) ↔
          (xLo * h.num.toNat * SsubB.den < 16 * (h.den * SsubB.num.toNat - h.num.toNat * SsubB.den)) := by
        rw [hargEq]
        have hdArgQ : (0 : ℚ) < ((h.den * SsubB.num.toNat - h.num.toNat * SsubB.den : ℕ) : ℚ) := by exact_mod_cast hdenArgPos
        rw [div_lt_iff₀ hdArgQ]
        constructor
        · intro h1
          have h1' : ((xLo * h.num.toNat * SsubB.den : ℕ) : ℚ) <
              ((16 * (h.den * SsubB.num.toNat - h.num.toNat * SsubB.den) : ℕ) : ℚ) := by
            push_cast at h1 ⊢; linarith
          exact_mod_cast h1'
        · intro h1
          have h1Q : ((xLo * h.num.toNat * SsubB.den : ℕ) : ℚ) <
              ((16 * (h.den * SsubB.num.toNat - h.num.toNat * SsubB.den) : ℕ) : ℚ) := by exact_mod_cast h1
          push_cast at h1Q ⊢; linarith
      by_cases h16 : xLo * h.num.toNat * SsubB.den < 16 * (h.den * SsubB.num.toNat - h.num.toNat * SsubB.den)
      · have h16Q := hcondIff.mpr h16
        simp only [h16, h16Q, ↓reduceIte]
        have hlt2 : xLo * h.num.toNat * SsubB.den < (h.den * SsubB.num.toNat - h.num.toNat * SsubB.den) * 2 ^ 12 := by omega
        have hexpUp := expUp_le_expUpN 64 hdenArgPos (le_of_eq hargEq) hlt2
        rw [← S64m1_eq, ← S64_eq, ← S64_cast] at hexpUp
        set eU := expUpN S64 S64m1 (xLo * h.num.toNat * SsubB.den) (h.den * SsubB.num.toNat - h.num.toNat * SsubB.den) 12
        have hge1 := expUp_ge_one ((xLo : ℚ) * (h / SsubB) / (1 - h / SsubB)) 12 64 hargNN (by linarith : _ < (2 : ℚ) ^ 12)
        have heUge : S64 ≤ eU := by
          have h1 : (1 : ℚ) ≤ (eU : ℚ) / (S64 : ℚ) := le_trans hge1 hexpUp
          rw [le_div_iff₀ hS64, one_mul] at h1
          exact_mod_cast h1
        have heUPos : 0 < eU := Nat.lt_of_lt_of_le (by rw [S64_eq]; positivity) heUge
        have heUPosQ : (0 : ℚ) < (eU : ℚ) := by exact_mod_cast heUPos
        have h1 : 1 - 1 / expUp ((xLo : ℚ) * (h / SsubB) / (1 - h / SsubB)) 12 64 ≤ 1 - (S64 : ℚ) / (eU : ℚ) := by
          have hinv : (S64 : ℚ) / (eU : ℚ) ≤ 1 / expUp ((xLo : ℚ) * (h / SsubB) / (1 - h / SsubB)) 12 64 := by
            have hle := one_div_le_one_div_of_le (by linarith : (0 : ℚ) < expUp _ 12 64) hexpUp
            have heq : 1 / ((eU : ℚ) / (S64 : ℚ)) = (S64 : ℚ) / (eU : ℚ) := by field_simp
            rwa [heq] at hle
          linarith
        by_cases heqS : eU ≤ S64
        · have heq : eU = S64 := le_antisymm heqS heUge
          simp only [heqS, ↓reduceIte, Nat.cast_zero, zero_div]
          rw [heq, div_self (ne_of_gt hS64), sub_self] at h1; exact h1
        · simp only [heqS, ↓reduceIte]
          have hsub : 1 - (S64 : ℚ) / (eU : ℚ) = ((eU - S64 : ℕ) : ℚ) / (eU : ℚ) := by
            rw [Nat.cast_sub heUge]; field_simp
          rw [hsub] at h1
          have h2 := div_le_cdiv_nat ((eU - S64) * S96) eU heUPos
          have h3 := div_le_div_of_nonneg_right h2 (le_of_lt hS96)
          have heq : (((eU - S64) * S96 : ℕ) : ℚ) / (eU : ℚ) / (S96 : ℚ) = ((eU - S64 : ℕ) : ℚ) / (eU : ℚ) := by
            push_cast; field_simp
          linarith
      · have h16Q : ¬ ((xLo : ℚ) * (h / SsubB) / (1 - h / SsubB) < 16) := mt hcondIff.mp h16
        simp only [h16, h16Q, ↓reduceIte, div_self (ne_of_gt hS96), le_rfl]
    set linN := (xLo * h.num.toNat * SsubB.den * S96 + h.den * SsubB.num.toNat - 1) / (h.den * SsubB.num.toNat)
    set expBN := if xLo * h.num.toNat * SsubB.den < 16 * (h.den * SsubB.num.toNat - h.num.toNat * SsubB.den) then
        let eU := expUpN S64 S64m1 (xLo * h.num.toNat * SsubB.den) (h.den * SsubB.num.toNat - h.num.toNat * SsubB.den) 12
        if eU ≤ S64 then 0 else ((eU - S64) * S96 + eU - 1) / eU
      else S96
    by_cases hmn : linN ≤ expBN
    · simp only [Nat.min_def, hmn, ↓reduceIte]
      refine le_trans ?_ hlinN
      by_cases hc : (xLo : ℚ) * (h / SsubB) ≤ expB <;> simp only [hc, ↓reduceIte] <;> linarith
    · simp only [Nat.min_def, hmn, ↓reduceIte]
      refine le_trans ?_ hexpBLe
      by_cases hc : (xLo : ℚ) * (h / SsubB) ≤ expB <;> simp only [hc, ↓reduceIte] <;> linarith

theorem excCells_le_pureNat {xLo : ℕ} {SsubB : ℚ} (hSb : 0 < SsubB) :
    ∀ (ps hs : List ℚ),
      ps.all (fun p => decide (0 ≤ p)) = true →
      hs.all (fun h => decide (0 ≤ h) && decide (h < SsubB)) = true →
      sumZipFast (fun p h =>
        let a0 := h / SsubB
        let lin := (xLo : ℚ) * a0
        let expB := if (xLo : ℚ) * a0 / (1 - a0) < 16 then 1 - 1 / expUp ((xLo : ℚ) * a0 / (1 - a0)) 12 64 else 1
        p * (if lin ≤ expB then lin else expB)) ps hs ≤
      (excCellsPureNat xLo SsubB.num.toNat SsubB.den
        (ps.map fun p => (p.num.toNat * S64 + p.den - 1) / p.den)
        (hs.map fun h => (h.num.toNat, h.den)) : ℚ) / ((S64 : ℚ) * (S96 : ℚ))
  | [], _, _, _ => by simp [sumZipFast, excCellsPureNat]
  | _ :: _, [], _, _ => by simp [sumZipFast, excCellsPureNat]
  | p :: ps, h :: hs, hpAll, hhAll => by
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hpAll hhAll
      rcases hpAll with ⟨hp, hps⟩
      rcases hhAll with ⟨⟨hh, hhLt⟩, hhs⟩
      simp only [List.map_cons, sumZipFast, excCellsPureNat]
      have ih := excCells_le_pureNat (xLo := xLo) hSb ps hs hps hhs
      have ⟨htNN, htLe⟩ := excTerm_le_pureNat (xLo := xLo) hSb hh hhLt
      have hm := mul_le_mul (qToN64Up_ge_self hp) htLe htNN (by positivity)
      set pN := (p.num.toNat * S64 + p.den - 1) / p.den
      set termN := if xLo * h.num.toNat * SsubB.den * 4294967296 ≤ h.den * SsubB.num.toNat then
          (xLo * h.num.toNat * SsubB.den * S96 + h.den * SsubB.num.toNat - 1) / (h.den * SsubB.num.toNat)
        else
          Nat.min ((xLo * h.num.toNat * SsubB.den * S96 + h.den * SsubB.num.toNat - 1) / (h.den * SsubB.num.toNat))
            (if xLo * h.num.toNat * SsubB.den < 16 * (h.den * SsubB.num.toNat - h.num.toNat * SsubB.den) then
              let eU := expUpN S64 S64m1 (xLo * h.num.toNat * SsubB.den) (h.den * SsubB.num.toNat - h.num.toNat * SsubB.den) 12
              if eU ≤ S64 then 0 else ((eU - S64) * S96 + eU - 1) / eU
             else S96)
      have heq : (pN : ℚ) / (S64 : ℚ) * ((termN : ℚ) / (S96 : ℚ)) =
          ((pN * termN : ℕ) : ℚ) / ((S64 : ℚ) * (S96 : ℚ)) := by push_cast; ring
      have hadd : ((pN * termN + excCellsPureNat xLo SsubB.num.toNat SsubB.den
          (ps.map fun p => (p.num.toNat * S64 + p.den - 1) / p.den)
          (hs.map fun h => (h.num.toNat, h.den)) : ℕ) : ℚ) / ((S64 : ℚ) * (S96 : ℚ)) =
          ((pN * termN : ℕ) : ℚ) / ((S64 : ℚ) * (S96 : ℚ)) +
          (excCellsPureNat xLo SsubB.num.toNat SsubB.den
            (ps.map fun p => (p.num.toNat * S64 + p.den - 1) / p.den)
            (hs.map fun h => (h.num.toNat, h.den)) : ℚ) / ((S64 : ℚ) * (S96 : ℚ)) := by
        push_cast; ring
      rw [hadd]
      linarith

theorem classLawExc_fVal_le_lin {xLo : ℕ} {bStar meanRest SsubB y : ℚ}
    (hSb : 0 < SsubB) (hmr : 0 ≤ meanRest) :
    let h := (if y ≤ bStar then 0 else y - bStar) + meanRest
    let a0 := h / SsubB
    let lin := (xLo : ℚ) * a0
    let expB := if lin / (1 - a0) < 16 then 1 - 1 / expUp (lin / (1 - a0)) 12 64 else 1
    (if lin ≤ expB then lin else expB) ≤
      ((xLo : ℚ) / SsubB) * ((((h.num.toNat * S96 + h.den - 1) / h.den : ℕ) : ℚ) / (S96 : ℚ)) := by
  dsimp only
  have hhNN : 0 ≤ (if y ≤ bStar then 0 else y - bStar) + meanRest := by
    have : 0 ≤ if y ≤ bStar then 0 else y - bStar := by split_ifs <;> linarith
    linarith
  have hmin : (if (xLo : ℚ) * (((if y ≤ bStar then 0 else y - bStar) + meanRest) / SsubB) ≤
        (if (xLo : ℚ) * (((if y ≤ bStar then 0 else y - bStar) + meanRest) / SsubB) /
            (1 - ((if y ≤ bStar then 0 else y - bStar) + meanRest) / SsubB) < 16 then
          1 - 1 / expUp ((xLo : ℚ) * (((if y ≤ bStar then 0 else y - bStar) + meanRest) / SsubB) /
            (1 - ((if y ≤ bStar then 0 else y - bStar) + meanRest) / SsubB)) 12 64 else 1)
      then (xLo : ℚ) * (((if y ≤ bStar then 0 else y - bStar) + meanRest) / SsubB)
      else (if (xLo : ℚ) * (((if y ≤ bStar then 0 else y - bStar) + meanRest) / SsubB) /
            (1 - ((if y ≤ bStar then 0 else y - bStar) + meanRest) / SsubB) < 16 then
          1 - 1 / expUp ((xLo : ℚ) * (((if y ≤ bStar then 0 else y - bStar) + meanRest) / SsubB) /
            (1 - ((if y ≤ bStar then 0 else y - bStar) + meanRest) / SsubB)) 12 64 else 1)) ≤
      ((xLo : ℚ) / SsubB) * ((if y ≤ bStar then 0 else y - bStar) + meanRest) := by
    have heq : (xLo : ℚ) * (((if y ≤ bStar then 0 else y - bStar) + meanRest) / SsubB) =
        ((xLo : ℚ) / SsubB) * ((if y ≤ bStar then 0 else y - bStar) + meanRest) := by ring
    rw [heq]; split_ifs <;> linarith
  exact le_trans hmin (mul_le_mul_of_nonneg_left (qToN96Up_ge_self hhNN) (div_nonneg (Nat.cast_nonneg _) (le_of_lt hSb)))

theorem classLawExc_le_lin {D H k a n xLo : ℕ} {bStar meanRest : ℚ}
    (hH : D - H ≤ a * k) (hSb : 0 < (2 : ℚ) ^ D - bStar) (hmr : 0 ≤ meanRest) :
    classLawExc D H k a n xLo bStar meanRest ≤
      ((xLo : ℚ) / ((2 : ℚ) ^ D - bStar)) *
      classLawExcHBar (2 ^ (a * k - (D - H))) (mkCL k a n) bStar meanRest := by
  unfold classLawExc classLawExcHBar mkCL
  dsimp only
  have hsc := sc_eq_inv_scDen hH
  have hdenPos : 0 < (2 ^ a) ^ (n * k) := by positivity
  have hdenQ : (0 : ℚ) < ((2 ^ a : ℚ) ^ (n * k)) := by positivity
  have hS96 : (0 : ℚ) < (S96 : ℚ) := by rw [S96_cast]; positivity
  have hfacNN : 0 ≤ (xLo : ℚ) / ((2 : ℚ) ^ D - bStar) := div_nonneg (Nat.cast_nonneg _) (le_of_lt hSb)
  have hstates : ∀ (ps : List (ℕ × ℕ)),
      (ps.map fun p =>
        (lawWt k a n p.1 p.2 : ℚ) *
        (let y := (lawY k n p.1 p.2 : ℚ) * ((2 : ℚ) ^ (D - H) / (2 ^ a : ℚ) ^ k)
         let h := (if y ≤ bStar then 0 else y - bStar) + meanRest
         let a0 := h / ((2 : ℚ) ^ D - bStar)
         let lin := (xLo : ℚ) * a0
         let expB := if lin / (1 - a0) < 16 then 1 - 1 / expUp (lin / (1 - a0)) 12 64 else 1
         if lin ≤ expB then lin else expB)).sum ≤
      ((xLo : ℚ) / ((2 : ℚ) ^ D - bStar)) *
      ((classLawExcLinGo (2 ^ (a * k - (D - H))) bStar meanRest
        (ps.map fun p => (lawWt k a n p.1 p.2, lawY k n p.1 p.2)) : ℚ) / (S96 : ℚ)) := by
    intro ps
    induction ps with
    | nil => simp [classLawExcLinGo]
    | cons p rest ih =>
        simp only [List.map_cons, List.sum_cons, classLawExcLinGo]
        have hyEq : (lawY k n p.1 p.2 : ℚ) * ((2 : ℚ) ^ (D - H) / (2 ^ a : ℚ) ^ k) =
            (lawY k n p.1 p.2 : ℚ) / ((2 ^ (a * k - (D - H)) : ℕ) : ℚ) := by rw [hsc]; ring
        rw [hyEq]
        have ht := mul_le_mul_of_nonneg_left
          (classLawExc_fVal_le_lin (xLo := xLo) (bStar := bStar)
            (y := (lawY k n p.1 p.2 : ℚ) / ((2 ^ (a * k - (D - H)) : ℕ) : ℚ)) hSb hmr)
          (Nat.cast_nonneg (lawWt k a n p.1 p.2))
        have hadd : ((xLo : ℚ) / ((2 : ℚ) ^ D - bStar)) *
            (((lawWt k a n p.1 p.2 * classLawHNat (2 ^ (a * k - (D - H))) bStar meanRest (lawY k n p.1 p.2) +
              classLawExcLinGo (2 ^ (a * k - (D - H))) bStar meanRest
                (rest.map fun p => (lawWt k a n p.1 p.2, lawY k n p.1 p.2)) : ℕ) : ℚ) / (S96 : ℚ)) =
            (lawWt k a n p.1 p.2 : ℚ) * (((xLo : ℚ) / ((2 : ℚ) ^ D - bStar)) *
              ((classLawHNat (2 ^ (a * k - (D - H))) bStar meanRest (lawY k n p.1 p.2) : ℚ) / (S96 : ℚ))) +
            ((xLo : ℚ) / ((2 : ℚ) ^ D - bStar)) *
            ((classLawExcLinGo (2 ^ (a * k - (D - H))) bStar meanRest
              (rest.map fun p => (lawWt k a n p.1 p.2, lawY k n p.1 p.2)) : ℚ) / (S96 : ℚ)) := by
          push_cast; ring
        rw [hadd]; unfold classLawHNat at *; linarith
  have hs1 := hstates (lawStates 4)
  have hyT : (lawY k n 4 0 : ℚ) * ((2 : ℚ) ^ (D - H) / (2 ^ a : ℚ) ^ k) =
      (lawY k n 4 0 : ℚ) / ((2 ^ (a * k - (D - H)) : ℕ) : ℚ) := by rw [hsc]; ring
  rw [hyT]
  have hfT := mul_le_mul_of_nonneg_left
    (classLawExc_fVal_le_lin (xLo := xLo) (y := (lawY k n 4 0 : ℚ) / ((2 ^ (a * k - (D - H)) : ℕ) : ℚ)) (bStar := bStar) hSb hmr)
    (Nat.cast_nonneg ((2 ^ a) ^ (n * k) - lawMass k a n 4))
  set totN := classLawExcLinGo (2 ^ (a * k - (D - H))) bStar meanRest
      ((lawStates 4).map fun p => (lawWt k a n p.1 p.2, lawY k n p.1 p.2)) +
      ((2 ^ a) ^ (n * k) - lawMass k a n 4) * classLawHNat (2 ^ (a * k - (D - H))) bStar meanRest (lawY k n 4 0)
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
         if lin ≤ expB then lin else expB)) ≤
      ((xLo : ℚ) / ((2 : ℚ) ^ D - bStar)) * ((totN : ℚ) / (S96 : ℚ)) := by
    have heq : ((xLo : ℚ) / ((2 : ℚ) ^ D - bStar)) * ((totN : ℚ) / (S96 : ℚ)) =
        ((xLo : ℚ) / ((2 : ℚ) ^ D - bStar)) *
          ((classLawExcLinGo (2 ^ (a * k - (D - H))) bStar meanRest
            ((lawStates 4).map fun p => (lawWt k a n p.1 p.2, lawY k n p.1 p.2)) : ℚ) / (S96 : ℚ)) +
        (((2 ^ a) ^ (n * k) - lawMass k a n 4 : ℕ) : ℚ) *
          (((xLo : ℚ) / ((2 : ℚ) ^ D - bStar)) *
            ((classLawHNat (2 ^ (a * k - (D - H))) bStar meanRest (lawY k n 4 0) : ℚ) / (S96 : ℚ))) := by
      simp only [totN]; push_cast; ring
    rw [heq]; unfold classLawHNat at *; linarith
  have hdiv := div_le_div_of_nonneg_right hnum (le_of_lt hdenQ)
  have hcdiv := div_le_cdiv_nat totN ((2 ^ a) ^ (n * k)) hdenPos
  have hcdiv2 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hcdiv (le_of_lt hS96)) hfacNN
  have heq2 : ((xLo : ℚ) / ((2 : ℚ) ^ D - bStar)) * ((totN : ℚ) / (S96 : ℚ)) / ((2 ^ a : ℚ) ^ (n * k)) =
      ((xLo : ℚ) / ((2 : ℚ) ^ D - bStar)) * ((totN : ℚ) / (((2 ^ a) ^ (n * k) : ℕ) : ℚ) / (S96 : ℚ)) := by
    push_cast; ring
  linarith

theorem classLawExcFValNat_ge {scDen xLo yNat : ℕ} {bStar meanRest SsubB : ℚ}
    (hSb : 0 < SsubB) (hmr : 0 ≤ meanRest)
    (hhLt : (if (yNat : ℚ) / (scDen : ℚ) ≤ bStar then 0 else (yNat : ℚ) / (scDen : ℚ) - bStar) + meanRest < SsubB) :
    let y : ℚ := (yNat : ℚ) / (scDen : ℚ)
    let h := (if y ≤ bStar then 0 else y - bStar) + meanRest
    let a0 := h / SsubB
    let lin := (xLo : ℚ) * a0
    let expB := if lin / (1 - a0) < 16 then 1 - 1 / expUp (lin / (1 - a0)) 12 64 else 1
    (if lin ≤ expB then lin else expB) ≤
      (classLawExcFValNat scDen xLo bStar meanRest SsubB yNat : ℚ) / (S96 : ℚ) := by
  unfold classLawExcFValNat
  dsimp only
  have hS64 : (0 : ℚ) < (S64 : ℚ) := by rw [S64_cast]; positivity
  have hS96 : (0 : ℚ) < (S96 : ℚ) := by rw [S96_cast]; positivity
  set y : ℚ := (yNat : ℚ) / (scDen : ℚ)
  set h := (if y ≤ bStar then 0 else y - bStar) + meanRest
  have hhNN : 0 ≤ h := by
    have : 0 ≤ if y ≤ bStar then 0 else y - bStar := by split_ifs <;> linarith
    linarith
  set a0 := h / SsubB
  set lin := (xLo : ℚ) * a0
  have hlinNN : 0 ≤ lin := mul_nonneg (Nat.cast_nonneg _) (div_nonneg hhNN (le_of_lt hSb))
  have hlinN : lin ≤ (((lin.num.toNat * S96 + lin.den - 1) / lin.den : ℕ) : ℚ) / (S96 : ℚ) := qToN96Up_ge_self hlinNN
  by_cases hsm : lin ≤ 1 / (2 : ℚ) ^ 32
  · simp only [hsm, ↓reduceIte]
    exact le_trans (by split_ifs <;> linarith) hlinN
  · simp only [hsm, ↓reduceIte]
    set arg := lin / (1 - a0)
    have h1sub : 0 < 1 - a0 := sub_pos.mpr ((div_lt_one hSb).mpr hhLt)
    have hargNN : 0 ≤ arg := div_nonneg hlinNN (le_of_lt h1sub)
    have hexpBLe : (if arg < 16 then 1 - 1 / expUp arg 12 64 else 1) ≤
        ((if arg < 16 then
          let eU := expUpN S64 S64m1 arg.num.toNat arg.den 12
          if eU ≤ S64 then 0 else ((eU - S64) * S96 + eU - 1) / eU
         else S96 : ℕ) : ℚ) / (S96 : ℚ) := by
      by_cases h16 : arg < 16
      · simp only [h16, ↓reduceIte]
        have hargLt : arg.num.toNat < arg.den * 2 ^ 12 := by
          have hd : (0 : ℚ) < (arg.den : ℚ) := by exact_mod_cast arg.den_pos
          have h1 : (arg.num.toNat : ℚ) / (arg.den : ℚ) < 16 := by rwa [rat_nonneg_eq_div hargNN]
          rw [div_lt_iff₀ hd] at h1
          have h16lt : (arg.num.toNat : ℚ) < ((arg.den * 2 ^ 12 : ℕ) : ℚ) := by push_cast; linarith
          exact_mod_cast h16lt
        have hexpUp := expUp_le_expUpN 64 arg.den_pos (le_of_eq (rat_nonneg_eq_div hargNN).symm) hargLt
        rw [← S64m1_eq, ← S64_eq, ← S64_cast] at hexpUp
        set eU := expUpN S64 S64m1 arg.num.toNat arg.den 12
        have hge1 := expUp_ge_one arg 12 64 hargNN (by linarith : _ < (2 : ℚ) ^ 12)
        have heUge : S64 ≤ eU := by
          have h1 : (1 : ℚ) ≤ (eU : ℚ) / (S64 : ℚ) := le_trans hge1 hexpUp
          rw [le_div_iff₀ hS64, one_mul] at h1; exact_mod_cast h1
        have heUPos : 0 < eU := Nat.lt_of_lt_of_le (by rw [S64_eq]; positivity) heUge
        have h1 : 1 - 1 / expUp arg 12 64 ≤ 1 - (S64 : ℚ) / (eU : ℚ) := by
          have hinv : (S64 : ℚ) / (eU : ℚ) ≤ 1 / expUp arg 12 64 := by
            have hle := one_div_le_one_div_of_le (by linarith : (0 : ℚ) < expUp arg 12 64) hexpUp
            have heq : 1 / ((eU : ℚ) / (S64 : ℚ)) = (S64 : ℚ) / (eU : ℚ) := by field_simp
            rwa [heq] at hle
          linarith
        by_cases heqS : eU ≤ S64
        · have heq : eU = S64 := le_antisymm heqS heUge
          simp only [heqS, ↓reduceIte, Nat.cast_zero, zero_div]
          rw [heq, div_self (ne_of_gt hS64), sub_self] at h1; exact h1
        · simp only [heqS, ↓reduceIte]
          have hsub : 1 - (S64 : ℚ) / (eU : ℚ) = ((eU - S64 : ℕ) : ℚ) / (eU : ℚ) := by
            rw [Nat.cast_sub heUge]; field_simp
          rw [hsub] at h1
          have h2 := div_le_cdiv_nat ((eU - S64) * S96) eU heUPos
          have h3 := div_le_div_of_nonneg_right h2 (le_of_lt hS96)
          have heq : (((eU - S64) * S96 : ℕ) : ℚ) / (eU : ℚ) / (S96 : ℚ) = ((eU - S64 : ℕ) : ℚ) / (eU : ℚ) := by
            push_cast; field_simp
          linarith
      · simp only [h16, ↓reduceIte, div_self (ne_of_gt hS96), le_rfl]
    by_cases hmn : (lin.num.toNat * S96 + lin.den - 1) / lin.den ≤
        (if arg < 16 then
          let eU := expUpN S64 S64m1 arg.num.toNat arg.den 12
          if eU ≤ S64 then 0 else ((eU - S64) * S96 + eU - 1) / eU
         else S96)
    · simp only [Nat.min_def, hmn, ↓reduceIte]
      refine le_trans ?_ hlinN
      by_cases hc : lin ≤ (if arg < 16 then 1 - 1 / expUp arg 12 64 else 1)
      · simp only [hc, ↓reduceIte]; exact le_rfl
      · simp only [hc, ↓reduceIte]; linarith
    · simp only [Nat.min_def, hmn, ↓reduceIte]
      refine le_trans ?_ hexpBLe
      by_cases hc : lin ≤ (if arg < 16 then 1 - 1 / expUp arg 12 64 else 1)
      · simp only [hc, ↓reduceIte]
      · simp only [hc, ↓reduceIte]; exact le_rfl

theorem classLawExc_le_fast {D H k a n xLo : ℕ} {bStar meanRest : ℚ}
    (hH : D - H ≤ a * k) (hk4 : 4 ≤ k) (hbStar : 0 ≤ bStar)
    (hSb : 0 < (2 : ℚ) ^ D - bStar) (hmr : 0 ≤ meanRest)
    (hLt0 : (lawY k n 0 0 : ℚ) / ((2 ^ (a * k - (D - H)) : ℕ) : ℚ) + meanRest < (2 : ℚ) ^ D - bStar) :
    classLawExc D H k a n xLo bStar meanRest ≤
      classLawExcFast (2 ^ (a * k - (D - H))) xLo (mkCL k a n) bStar meanRest ((2 : ℚ) ^ D - bStar) := by
  unfold classLawExc classLawExcFast mkCL
  dsimp only
  have hsc := sc_eq_inv_scDen hH
  have hdenPos : 0 < (2 ^ a) ^ (n * k) := by positivity
  have hdenQ : (0 : ℚ) < ((2 ^ a : ℚ) ^ (n * k)) := by positivity
  have hS96 : (0 : ℚ) < (S96 : ℚ) := by rw [S96_cast]; positivity
  have hscPos : (0 : ℚ) < ((2 ^ (a * k - (D - H)) : ℕ) : ℚ) := by positivity
  have hltOf : ∀ {w v : ℕ}, v ≤ w → w ≤ 4 →
      (if (lawY k n w v : ℚ) / ((2 ^ (a * k - (D - H)) : ℕ) : ℚ) ≤ bStar then 0
       else (lawY k n w v : ℚ) / ((2 ^ (a * k - (D - H)) : ℕ) : ℚ) - bStar) + meanRest < (2 : ℚ) ^ D - bStar := by
    intro w v hvw hw
    have hle : (lawY k n w v : ℚ) / ((2 ^ (a * k - (D - H)) : ℕ) : ℚ) ≤
        (lawY k n 0 0 : ℚ) / ((2 ^ (a * k - (D - H)) : ℕ) : ℚ) := by
      apply div_le_div_of_nonneg_right _ (le_of_lt hscPos)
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
      (classLawExcFastGo (2 ^ (a * k - (D - H))) xLo bStar meanRest ((2 : ℚ) ^ D - bStar)
        (ps.map fun p => (lawWt k a n p.1 p.2, lawY k n p.1 p.2)) : ℚ) / (S96 : ℚ) := by
    intro ps hps
    induction ps with
    | nil => simp [classLawExcFastGo]
    | cons p rest ih =>
        simp only [List.map_cons, List.sum_cons, classLawExcFastGo]
        have hp4 := hps p (List.mem_cons_self ..)
        have hih := ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))
        have hyEq : (lawY k n p.1 p.2 : ℚ) * ((2 : ℚ) ^ (D - H) / (2 ^ a : ℚ) ^ k) =
            (lawY k n p.1 p.2 : ℚ) / ((2 ^ (a * k - (D - H)) : ℕ) : ℚ) := by rw [hsc]; ring
        rw [hyEq]
        have hf := classLawExcFValNat_ge (scDen := 2 ^ (a * k - (D - H))) (xLo := xLo)
          (yNat := lawY k n p.1 p.2) hSb hmr (hltOf hp4.1 hp4.2)
        have ht := mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg (lawWt k a n p.1 p.2))
        have hadd : ((lawWt k a n p.1 p.2 * classLawExcFValNat (2 ^ (a * k - (D - H))) xLo bStar meanRest ((2 : ℚ) ^ D - bStar) (lawY k n p.1 p.2) +
            classLawExcFastGo (2 ^ (a * k - (D - H))) xLo bStar meanRest ((2 : ℚ) ^ D - bStar)
              (rest.map fun p => (lawWt k a n p.1 p.2, lawY k n p.1 p.2)) : ℕ) : ℚ) / (S96 : ℚ) =
            (lawWt k a n p.1 p.2 : ℚ) * ((classLawExcFValNat (2 ^ (a * k - (D - H))) xLo bStar meanRest ((2 : ℚ) ^ D - bStar) (lawY k n p.1 p.2) : ℚ) / (S96 : ℚ)) +
            (classLawExcFastGo (2 ^ (a * k - (D - H))) xLo bStar meanRest ((2 : ℚ) ^ D - bStar)
              (rest.map fun p => (lawWt k a n p.1 p.2, lawY k n p.1 p.2)) : ℚ) / (S96 : ℚ) := by
          push_cast; ring
        rw [hadd]; linarith
  have hs1 := hstates (lawStates 4) (by decide)
  have hyT : (lawY k n 4 0 : ℚ) * ((2 : ℚ) ^ (D - H) / (2 ^ a : ℚ) ^ k) =
      (lawY k n 4 0 : ℚ) / ((2 ^ (a * k - (D - H)) : ℕ) : ℚ) := by rw [hsc]; ring
  rw [hyT]
  have hfT := mul_le_mul_of_nonneg_left
    (classLawExcFValNat_ge (scDen := 2 ^ (a * k - (D - H))) (xLo := xLo) (yNat := lawY k n 4 0) hSb hmr (hltOf (by omega) (by omega)))
    (Nat.cast_nonneg ((2 ^ a) ^ (n * k) - lawMass k a n 4))
  set totN := classLawExcFastGo (2 ^ (a * k - (D - H))) xLo bStar meanRest ((2 : ℚ) ^ D - bStar)
      ((lawStates 4).map fun p => (lawWt k a n p.1 p.2, lawY k n p.1 p.2)) +
      ((2 ^ a) ^ (n * k) - lawMass k a n 4) *
      classLawExcFValNat (2 ^ (a * k - (D - H))) xLo bStar meanRest ((2 : ℚ) ^ D - bStar) (lawY k n 4 0)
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
        (classLawExcFastGo (2 ^ (a * k - (D - H))) xLo bStar meanRest ((2 : ℚ) ^ D - bStar)
          ((lawStates 4).map fun p => (lawWt k a n p.1 p.2, lawY k n p.1 p.2)) : ℚ) / (S96 : ℚ) +
        (((2 ^ a) ^ (n * k) - lawMass k a n 4 : ℕ) : ℚ) *
          ((classLawExcFValNat (2 ^ (a * k - (D - H))) xLo bStar meanRest ((2 : ℚ) ^ D - bStar) (lawY k n 4 0) : ℚ) / (S96 : ℚ)) := by
      simp only [totN]; push_cast; ring
    rw [heq]; linarith
  have hdiv := div_le_div_of_nonneg_right hnum (le_of_lt hdenQ)
  have hcdiv := div_le_div_of_nonneg_right (div_le_cdiv_nat totN ((2 ^ a) ^ (n * k)) hdenPos) (le_of_lt hS96)
  have heq2 : (totN : ℚ) / (S96 : ℚ) / ((2 ^ a : ℚ) ^ (n * k)) =
      (totN : ℚ) / (((2 ^ a) ^ (n * k) : ℕ) : ℚ) / (S96 : ℚ) := by push_cast; ring
  linarith

theorem okExactN6Fast_eq {D H k a : ℕ} {bStar S : ℚ} {exactN6 : Option ExactN6Cert}
    (hH : D - H ≤ a * k) :
    okExactN6Fast (mkPrecomp0 D H k a) bStar S exactN6 = okExactN6 D H k a bStar S exactN6 := by
  cases exactN6 with
  | none => rfl
  | some n6 =>
      unfold okExactN6Fast okExactN6
      dsimp only
      have hsc := sc_eq_inv_scDen hH
      have h6 : (((mkPrecomp0 D H k a).cl.getD 2 ⟨[], 0, 0, 1, [], 0, 0⟩).y0 : ℚ) / ((mkPrecomp0 D H k a).scDen : ℚ) =
          (lawY k 6 0 0 : ℚ) * ((2 : ℚ) ^ (D - H) / (2 ^ a : ℚ) ^ k) := by
        simp only [mkPrecomp0, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.getD_some, mkCL, hsc]; ring
      have h7 : (((mkPrecomp0 D H k a).cl.getD 3 ⟨[], 0, 0, 1, [], 0, 0⟩).y0 : ℚ) / ((mkPrecomp0 D H k a).scDen : ℚ) =
          (lawY k 7 0 0 : ℚ) * ((2 : ℚ) ^ (D - H) / (2 ^ a : ℚ) ^ k) := by
        simp only [mkPrecomp0, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.getD_some, mkCL, hsc]; ring
      rw [h6, h7]

def ExactN6NN : Option ExactN6Cert → Prop
  | none => True
  | some n6 => 0 ≤ n6.meanRest ∧ 0 ≤ n6.pBin6 ∧ 0 ≤ n6.pBin7

def exactN6HBar (p0 : Precomp0) (idx : ℕ) (bs : ℚ) : Option ExactN6Cert → ℚ
  | none => 0
  | some n6 => classLawExcHBar p0.scDen (p0.cl.getD idx ⟨[], 0, 0, 1, [], 0, 0⟩) bs n6.meanRest

theorem excN6Val_le_lin {D H b k a xLo : ℕ} {bStar bLoUb uLo binE1 binE2 : ℚ}
    {exactN6 : Option ExactN6Cert}
    (hH : D - H ≤ a * k) (hSb : 0 < (2 : ℚ) ^ D - bStar)
    (hbLo : 0 ≤ bLoUb) (huLo : 0 < uLo) (hbin : binE1 ≤ binE2)
    (hn6 : ExactN6NN exactN6) :
    excN6Val D H b k a xLo bStar bLoUb uLo binE1 exactN6 ≤
      excN6ValLin D b xLo bStar bLoUb uLo binE2
        (exactN6HBar (mkPrecomp0 D H k a) 2 bStar exactN6)
        (exactN6HBar (mkPrecomp0 D H k a) 3 bStar exactN6)
        exactN6 := by
  cases exactN6 with
  | none => exact le_rfl
  | some n6 =>
      rcases hn6 with ⟨hmr, hp6, hp7⟩
      unfold excN6Val excN6ValLin exactN6HBar
      dsimp only
      have hcl6 : ((mkPrecomp0 D H k a).cl.getD 2 ⟨[], 0, 0, 1, [], 0, 0⟩) = mkCL k a 6 := rfl
      have hcl7 : ((mkPrecomp0 D H k a).cl.getD 3 ⟨[], 0, 0, 1, [], 0, 0⟩) = mkCL k a 7 := rfl
      rw [hcl6, hcl7]
      have hf6 := classLawExc_le_lin (n := 6) (xLo := xLo) hH hSb hmr
      have hf7 := classLawExc_le_lin (n := 7) (xLo := xLo) hH hSb hmr
      apply div_le_div_of_nonneg_right _ (by linarith)
      have hm1 := mul_le_mul_of_nonneg_left hf6 hp6
      have hm2 := mul_le_mul_of_nonneg_left hf7 hp7
      have hm3 := mul_le_mul_of_nonneg_left (add_le_add hm1 hm2) (mul_nonneg hbLo (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ b))
      exact add_le_add (add_le_add hm3 le_rfl) hbin

theorem excN6Val_le_tight {D H b k a xLo : ℕ} {bStar bLoUb uLo binE1 binE2 : ℚ}
    {exactN6 : Option ExactN6Cert}
    (hH : D - H ≤ a * k) (hk4 : 4 ≤ k) (hbStar : 0 ≤ bStar) (hSb : 0 < (2 : ℚ) ^ D - bStar)
    (hbLo : 0 ≤ bLoUb) (huLo : 0 < uLo) (hbin : binE1 ≤ binE2)
    (hn6 : ExactN6NN exactN6)
    (hokN6 : okExactN6Fast (mkPrecomp0 D H k a) bStar ((2 : ℚ) ^ D) exactN6 = true) :
    excN6Val D H b k a xLo bStar bLoUb uLo binE1 exactN6 ≤
      excN6ValTight D b (mkPrecomp0 D H k a) xLo bStar bLoUb uLo binE2 exactN6 := by
  cases exactN6 with
  | none => exact le_rfl
  | some n6 =>
      rcases hn6 with ⟨hmr, hp6, hp7⟩
      unfold okExactN6Fast at hokN6
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hokN6
      unfold excN6Val excN6ValTight
      dsimp only
      have hcl6 : ((mkPrecomp0 D H k a).cl.getD 2 ⟨[], 0, 0, 1, [], 0, 0⟩) = mkCL k a 6 := rfl
      have hcl7 : ((mkPrecomp0 D H k a).cl.getD 3 ⟨[], 0, 0, 1, [], 0, 0⟩) = mkCL k a 7 := rfl
      rw [hcl6, hcl7] at hokN6 ⊢
      have hf6 := classLawExc_le_fast (n := 6) (xLo := xLo) hH hk4 hbStar hSb hmr hokN6.1
      have hf7 := classLawExc_le_fast (n := 7) (xLo := xLo) hH hk4 hbStar hSb hmr hokN6.2
      apply div_le_div_of_nonneg_right _ (by linarith)
      have hm1 := mul_le_mul_of_nonneg_left hf6 hp6
      have hm2 := mul_le_mul_of_nonneg_left hf7 hp7
      have hm3 := mul_le_mul_of_nonneg_left (add_le_add hm1 hm2) (mul_nonneg hbLo (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ b))
      exact add_le_add (add_le_add hm3 le_rfl) hbin

theorem staircaseValFast_eq' {rGrid : List ℚ} {dcTree : BinTree (ℕ × ℕ × ℚ)}
    {deltaCands : List DeltaCandCert} {uHi1 : ℚ} {jDel : ℕ}
    (hwf : dcTree.checkWf = some deltaCands.length)
    (hdc : allZipFast (fun (cid, rIdx, keep) dc =>
      decide (cid = dc.cellIdx) &&
      decide (rIdx < rGrid.length) &&
      decide (rGrid.getD rIdx 0 = dc.rEff) &&
      decide (keep = if dc.pCut.val ≤ 1 then 1 - dc.pCut.val else 0)) dcTree.toList deltaCands = true)
    (prevExp : ℚ) (chs : List ℕ)
    (hchs : ∀ j ∈ chs, j < deltaCands.length) :
    staircaseValFast dcTree
      (BinTree.ofList (rGrid.map fun r => 1 - 1 / expLow (uHi1 * (1561 * r)) jDel 64))
      prevExp chs =
    staircaseVal uHi1 jDel deltaCands prevExp chs := by
  induction chs generalizing prevExp with
  | nil => rfl
  | cons j rest ih =>
      have hj := hchs j (List.mem_cons_self ..)
      have hlen : dcTree.toList.length = deltaCands.length := BinTree.checkWf_length hwf
      have hget := allZipFast_getD' (0, 0, 0) ⟨0, 0, defChernoff⟩ hdc j (by omega)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hget
      have htree : dcTree.getD j (0, 0, 0) = dcTree.toList.getD j (0, 0, 0) :=
        BinTree.getD_eq_toList_getD hwf j (0, 0, 0)
      rcases hget with ⟨⟨⟨_, hrIdx⟩, hrEff⟩, hkeep⟩
      have hexp :
          (BinTree.ofList (rGrid.map fun r => 1 - 1 / expLow (uHi1 * (1561 * r)) jDel 64)).getD
            (dcTree.toList.getD j (0, 0, 0)).2.1 0 =
          1 - 1 / expLow (uHi1 * (1561 * (deltaCands.getD j ⟨0, 0, defChernoff⟩).rEff)) jDel 64 := by
        rw [BinTree.ofList_getD, list_getD_map_lt _ rGrid _ 0 0 hrIdx, hrEff]
      simp only [staircaseValFast, staircaseVal, htree, hexp, hkeep]
      congr 1
      exact ih _ (fun j' hj' => hchs j' (List.mem_cons_of_mem _ hj'))

/-! ### Section 3c: Soundness of `checkIntervalsFast2Go` and `intervals_of_fast2` -/

private def IvCacheValid (D H k a : ℕ) (envE envD : PoisEnvCert) (exactN6 : Option ExactN6Cert)
    (aux : UnifiedFastAux) (ca : IvCache) : Prop :=
  (ca.hasCands = true →
    buildAbelWGo aux.dcTree aux.dcLen aux.rGrid.length 0
      (envD.cellPLo.map fun p => (p.num.toNat * S64) / p.den)
      ca.prevCands 0 (List.replicate aux.rGrid.length 0) = some (ca.prevMaxR, ca.prevW)) ∧
  (ca.hasExc = true →
    let (bs, hs) := aux.excVals.getD ca.prevExcIdx (0, [])
    let sb := (2 : ℚ) ^ D - bs
    ca.prevBStar = bs ∧
    ca.prevSbN = sb.num.toNat ∧
    ca.prevSbD = sb.den ∧
    ca.prevHPairs = hs.map (fun h => (h.num.toNat, h.den)) ∧
    ca.prevAllLt = hs.all (fun h => decide (0 ≤ h) && decide (h < sb)) ∧
    ca.prevSumPH = sumPHNat envE.cellP hs ∧
    ca.prevHBar6 = (match exactN6 with
      | none => 0
      | some n6 => classLawExcHBar (mkPrecomp0 D H k a).scDen ((mkPrecomp0 D H k a).cl.getD 2 ⟨[], 0, 0, 1, [], 0, 0⟩) bs n6.meanRest) ∧
    ca.prevHBar7 = (match exactN6 with
      | none => 0
      | some n6 => classLawExcHBar (mkPrecomp0 D H k a).scDen ((mkPrecomp0 D H k a).cl.getD 3 ⟨[], 0, 0, 1, [], 0, 0⟩) bs n6.meanRest))

private theorem fetchExcCache_spec {D H k a : ℕ} {envE envD : PoisEnvCert}
    {exactN6 : Option ExactN6Cert} {aux : UnifiedFastAux} {excIdx : ℕ} {ca : IvCache}
    (hca : IvCacheValid D H k a envE envD exactN6 aux ca) :
    let r := fetchExcCache (mkPrecomp0 D H k a) envE exactN6 aux ((2 : ℚ) ^ D) excIdx ca
    let bs := (aux.excVals.getD excIdx (0, [])).1
    let hs := (aux.excVals.getD excIdx (0, [])).2
    let sb := (2 : ℚ) ^ D - bs
    r.1 = bs ∧
    r.2.1 = sb.num.toNat ∧
    r.2.2.1 = sb.den ∧
    r.2.2.2.1 = hs.map (fun h => (h.num.toNat, h.den)) ∧
    r.2.2.2.2.1 = hs.all (fun h => decide (0 ≤ h) && decide (h < sb)) ∧
    r.2.2.2.2.2.1 = sumPHNat envE.cellP hs ∧
    r.2.2.2.2.2.2.1 = exactN6HBar (mkPrecomp0 D H k a) 2 bs exactN6 ∧
    r.2.2.2.2.2.2.2.1 = exactN6HBar (mkPrecomp0 D H k a) 3 bs exactN6 ∧
    IvCacheValid D H k a envE envD exactN6 aux r.2.2.2.2.2.2.2.2 := by
  unfold fetchExcCache
  dsimp only
  split_ifs with hc
  · simp only [Bool.and_eq_true, beq_iff_eq] at hc
    rcases hc with ⟨hh, heq⟩
    have hcv := hca.2 hh
    rw [heq] at hcv
    refine ⟨hcv.1, hcv.2.1, hcv.2.2.1, hcv.2.2.2.1, hcv.2.2.2.2.1, hcv.2.2.2.2.2.1, ?_, ?_, hca⟩
    · cases exactN6 <;> exact hcv.2.2.2.2.2.2.1
    · cases exactN6 <;> exact hcv.2.2.2.2.2.2.2
  · cases exactN6 with
    | none => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hca.1, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    | some n6 => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hca.1, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

theorem ite_some_eq_some {α : Type} {b : Bool} {x y : α}
    (h : (if b = true then some x else none) = some y) : b = true ∧ x = y := by
  cases b
  · simp at h
  · simp at h; exact ⟨rfl, h⟩

theorem ite_decide_or {p : Prop} [Decidable p] {b : Bool}
    (h : (if decide p = true then true else b) = true) : p ∨ b = true := by
  by_cases hp : p
  · exact Or.inl hp
  · simp [hp] at h; exact Or.inr h

theorem list_mul_sum_rat (c : ℚ) : ∀ (l : List ℚ), c * l.sum = (l.map (c * ·)).sum
  | [] => by simp
  | x :: xs => by simp [list_mul_sum_rat c xs, mul_add]

private theorem fetchCandsCache_spec {D H k a : ℕ} {envE envD : PoisEnvCert}
    {exactN6 : Option ExactN6Cert} {aux : UnifiedFastAux} {candChoices : List (List ℕ)}
    {ca1 : IvCache} {mR : ℕ} {W : List ℕ} {ca2 : IvCache}
    (hca1 : IvCacheValid D H k a envE envD exactN6 aux ca1)
    (hAb : fetchCandsCache aux aux.rGrid.length
      (envD.cellPLo.map fun p => (p.num.toNat * S64) / p.den) candChoices ca1 = some (mR, W, ca2)) :
    buildAbelWGo aux.dcTree aux.dcLen aux.rGrid.length 0
      (envD.cellPLo.map fun p => (p.num.toNat * S64) / p.den)
      candChoices 0 (List.replicate aux.rGrid.length 0) = some (mR, W) ∧
    IvCacheValid D H k a envE envD exactN6 aux ca2 := by
  unfold fetchCandsCache at hAb
  split_ifs at hAb with hc
  · simp only [Bool.and_eq_true, beq_iff_eq] at hc
    simp only [Option.some.injEq, Prod.mk.injEq] at hAb
    rcases hAb with ⟨rfl, rfl, rfl⟩
    have hb := hca1.1 hc.1
    rw [hc.2] at hb
    exact ⟨hb, hca1⟩
  · cases hb : buildAbelWGo aux.dcTree aux.dcLen aux.rGrid.length 0
      (envD.cellPLo.map fun p => (p.num.toNat * S64) / p.den)
      candChoices 0 (List.replicate aux.rGrid.length 0) with
    | none => simp [hb] at hAb
    | some rwPair =>
      rcases rwPair with ⟨mR0, W0⟩
      simp only [hb, Option.some.injEq, Prod.mk.injEq] at hAb
      rcases hAb with ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, ⟨fun _ => hb, hca1.2⟩⟩

private theorem checkIntervalFast2Bellman_sound {D v H b k a N : ℕ}
    {envE envD : PoisEnvCert} {exactN6 : Option ExactN6Cert}
    {excTabs nearTabs p1Tabs : List HingeTableCert}
    {deltaCands : List DeltaCandCert} {aux : UnifiedFastAux}
    {iv : IntervalCert} {binEF binDF wMinLo excRatLin : ℚ}
    {hs0 : List ℚ} {ca1 ca2 : IvCache}
    (hrSorted : rGridSorted aux.rGrid = true)
    (hpDnn : envD.cellPLo.all (fun p => decide (0 ≤ p)) = true)
    (hcovNN : aux.covInfo.all (fun (p, m, v) => decide (0 ≤ p) && decide (0 ≤ m) && decide (0 ≤ m * m + v)) = true)
    (htailE : 0 < 1 - envE.tail) (htailD : 0 < 1 - envD.tail)
    (hdcLen : aux.dcLen = deltaCands.length)
    (hcellPE : envE.cellP.length = envE.cells.length)
    (hcellPD : envD.cellPLo.length = envD.cells.length)
    (hnearZip : allZipFast (fun x tab =>
      decide (x.1 = tab.thr) && decide (tab.certs.length = envE.cells.length) &&
      decide (x.2 = sumZipFast (fun p ch => p * ch.val) envE.cellP tab.certs)) aux.nearSums nearTabs = true)
    (hp1Zip : allZipFast (fun x tab =>
      decide (x.1 = tab.thr) && decide (tab.certs.length = envE.cells.length) &&
      decide (x.2 = sumZipFast (fun p ch => p * ch.val) envE.cellP tab.certs)) aux.p1Sums p1Tabs = true)
    (hcovInfo : checkCovInfo D H b k a envE envE.cellP envE.cells aux.covInfo = true)
    (hwf : aux.dcTree.checkWf = some deltaCands.length)
    (hdcZip : allZipFast (fun (cid, rIdx, keep) dc =>
      decide (cid = dc.cellIdx) && decide (rIdx < aux.rGrid.length) &&
      decide (aux.rGrid.getD rIdx 0 = dc.rEff) &&
      decide (keep = if dc.pCut.val ≤ 1 then 1 - dc.pCut.val else 0)) aux.dcTree.toList deltaCands = true)
    (hBell : iv.useBellman = true)
    (h2xHi : 2 * iv.xHi < 2 ^ D) (hxLoHi : iv.xLo ≤ iv.xHi) :
    let hbStar := (excTabs.getD iv.excIdx ⟨0, []⟩).thr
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
    let excRest := if bLoUb * envE.restProb ≤ uLo * envE.restP then bLoUb * envE.restProb else uLo * envE.restP
    let excCellsOrig := ((List.range envE.cells.length).map fun i =>
      let p := envE.cellP.getD i 0
      let h := ((excTabs.getD iv.excIdx ⟨0, []⟩).certs.getD i defChernoff).val
      let a0 := h / (S - hbStar)
      let lin := (iv.xLo : ℚ) * a0
      let expB := if (iv.xLo : ℚ) * a0 / (1 - a0) < 16 then 1 - 1 / expUp ((iv.xLo : ℚ) * a0 / (1 - a0)) 12 64 else 1
      p * (if lin ≤ expB then lin else expB)).sum
    binE0 ≤ binEF →
    binD0 ≤ binDF →
    0 < uLo →
    wMinLo ≤ 1 / expUp ((2 * (iv.xHi : ℚ)) / (S - (iv.xHi : ℚ) - 1)) 10 64 →
    0 < wMinLo →
    ((bLoUb * excCellsOrig + excRest) / (1 - envE.tail) + binE0) / (2 * uLo) +
        excN6Val D H b k a iv.xLo hbStar bLoUb uLo binE0 exactN6 ≤ excRatLin →
    ((bLoUb * excCellsOrig + excRest) / (1 - envE.tail) + binE0) / (2 * uLo) +
        excN6Val D H b k a iv.xLo hbStar bLoUb uLo binE0 exactN6 ≤
      ((bLoUb * ((excCellsPureNat iv.xLo (S - hbStar).num.toNat (S - hbStar).den
          (envE.cellP.map fun p => (p.num.toNat * S64 + p.den - 1) / p.den)
          (hs0.map fun h => (h.num.toNat, h.den)) : ℚ) / ((S64 : ℚ) * (S96 : ℚ))) + excRest) /
        (1 - envE.tail) + binEF) / (2 * uLo) +
        excN6ValTight D b (mkPrecomp0 D H k a) iv.xLo hbStar bLoUb uLo binEF exactN6 →
    envE.meanPTot / (1 - envE.tail) + S * binE0 ≤ envE.meanPTot / (1 - envE.tail) + S * binEF →
    (lwHi / 2) * ((envE.meanPTot / (1 - envE.tail) + S * binE0) * (1 + ((k + 1 : ℕ) : ℚ) * (iv.bHi / 1561))) ≤
      (lwHi / 2) * ((envE.meanPTot / (1 - envE.tail) + S * binEF) * (1 + ((k + 1 : ℕ) : ℚ) * (iv.bHi / 1561))) →
    (uHi * lwHi / 2) * (envE.meanPTot / (1 - envE.tail) + S * binE0) ≤
      (uHi * lwHi / 2) * (envE.meanPTot / (1 - envE.tail) + S * binEF) →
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
    IvCacheValid D H k a envE envD exactN6 aux ca1 →
    checkIntervalFast2Bellman D v b (mkPrecomp0 D H k a) envE envD exactN6 aux
      S (2 ^ D) aux.rGrid.length ((2 : ℚ) - (1 : ℚ) / (2 : ℚ) ^ (H - b))
      (aux.rGrid.map fun r => (r.num.toNat, r.den))
      (envE.cellP.map fun p => (p.num.toNat * S64 + p.den - 1) / p.den)
      (envD.cellPLo.map fun p => (p.num.toNat * S64) / p.den)
      (mkCovTriples aux.covInfo)
      (((sumCovTriples (mkCovTriples aux.covInfo)).1 : ℚ) / (S128 : ℚ))
      (((sumCovTriples (mkCovTriples aux.covInfo)).2 : ℚ) / (S128 : ℚ))
      (1 - envE.tail) (1 - envD.tail) iv
      uLo uHi lwHi binEF binDF hbStar (S - hbStar).num.toNat (S - hbStar).den
      (hs0.map fun h => (h.num.toNat, h.den))
      bLoUb excRest excRatLin ((1 - iv.bLo) / (2 * uLo))
      (envE.meanPTot / (1 - envE.tail) + S * binEF)
      ((lwHi / 2) * ((envE.meanPTot / (1 - envE.tail) + S * binEF) * (1 + ((k + 1 : ℕ) : ℚ) * (iv.bHi / 1561))))
      ((uHi * lwHi / 2) * (envE.meanPTot / (1 - envE.tail) + S * binEF))
      (1 - 1 / (S - (iv.xHi : ℚ))) wMinLo
      ((N : ℚ) / (2 : ℚ) ^ b + ((iv.xHi + (Mscan - 1) * lmaxHi : ℕ) : ℚ) / S)
      (((N : ℚ) / (2 : ℚ) ^ b + ((iv.xHi + (Mscan - 1) * lmaxHi : ℕ) : ℚ) / S) + uHi * ((2 : ℚ) - (1 : ℚ) / (2 : ℚ) ^ (H - b)))
      ((1 - 1 / (2 : ℚ) ^ 40) * (1 + 1 / (iv.xHi : ℚ)))
      ca1 = some ca2 →
    checkInterval D v H b k a N envE envD exactN6 excTabs nearTabs p1Tabs deltaCands iv = true ∧
    IvCacheValid D H k a envE envD exactN6 aux ca2 := by
  intro hbStar S uLo uHi Mscan lmaxHi denHi lwHi xlw rTilt binE0 binD0 bLoUb excRest excCellsOrig
    hbinELe hbinDLe huLoPos hWMinLoLe hWMinLoPos hExcRatLinLe hExcRatTightLe
    hMeanPLe hGNewLe hPrice2Le hOkCommonOrig hca1 hok
  have hS64 : (0 : ℚ) < (S64 : ℚ) := by rw [S64_cast]; positivity
  have hSpos : (0 : ℚ) < S := by positivity
  have huHiNN : 0 ≤ uHi := by positivity
  have hNearLen : aux.nearSums.length = nearTabs.length := allZipFast_len' hnearZip
  have hP1Len : aux.p1Sums.length = p1Tabs.length := allZipFast_len' hp1Zip
  unfold checkIntervalFast2Bellman at hok
  dsimp only at hok
  have ⟨hCCOk, hok⟩ := ite_not_none_eq_some hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hCCOk
  rcases hCCOk with ⟨hCCNN, hCCLt⟩
  set ccArg := ((iv.xHi : ℚ) * ((v + 1 : ℕ) : ℚ)) / (S - ((v + 1 : ℕ) : ℚ))
  have hCCUpLe : expUp ccArg 10 64 ≤ (expUpN S64 S64m1 ccArg.num.toNat ccArg.den 10 : ℚ) / (S64 : ℚ) := by
    have hlt : ccArg.num.toNat < ccArg.den * 2 ^ 10 := by
      have hd : (0 : ℚ) < (ccArg.den : ℚ) := by exact_mod_cast ccArg.den_pos
      have h1 : (ccArg.num.toNat : ℚ) / (ccArg.den : ℚ) < 16 := by rwa [rat_nonneg_eq_div hCCNN]
      rw [div_lt_iff₀ hd] at h1
      have h2 : (ccArg.num.toNat : ℚ) < ((ccArg.den * 2 ^ 10 : ℕ) : ℚ) := by push_cast; linarith only [h1, hd]
      exact_mod_cast h2
    have h := expUp_le_expUpN 64 ccArg.den_pos (le_of_eq (rat_nonneg_eq_div hCCNN).symm) hlt
    rwa [← S64m1_eq, ← S64_eq, ← S64_cast] at h
  have hCCLoLe : (S64 : ℚ) / ((expUpN S64 S64m1 ccArg.num.toNat ccArg.den 10 : ℕ) : ℚ) ≤ 1 / expUp ccArg 10 64 := by
    have hge1 := expUp_ge_one ccArg 10 64 hCCNN (by linarith only [hCCLt] : ccArg < (2 : ℚ) ^ 10)
    have hle := one_div_le_one_div_of_le (by linarith only [hge1] : (0 : ℚ) < expUp ccArg 10 64) hCCUpLe
    have heq : 1 / ((expUpN S64 S64m1 ccArg.num.toNat ccArg.den 10 : ℚ) / (S64 : ℚ)) =
        (S64 : ℚ) / ((expUpN S64 S64m1 ccArg.num.toNat ccArg.den 10 : ℕ) : ℚ) := by
      have hpos : (0 : ℚ) < (expUpN S64 S64m1 ccArg.num.toNat ccArg.den 10 : ℚ) := by
        have : (1 : ℚ) ≤ _ := le_trans hge1 hCCUpLe
        rw [le_div_iff₀ hS64, one_mul] at this; linarith only [this, hS64]
      field_simp
    rwa [heq] at hle
  have ⟨hokPre, hok⟩ := ite_not_none_eq_some hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hokPre
  rcases hokPre with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hxLo2, hbHiPos⟩, hrCapNN⟩, hrCapLe1⟩, hcANN⟩, hcBNN⟩, hp1ThrNN⟩, hl1QNN⟩, _⟩, hBell1⟩, hBell2⟩, hBell3⟩, hBell4⟩, hBell5⟩, hBell6⟩
  have ⟨hENsOk, hok⟩ := ite_not_none_eq_some hok
  simp only [Bool.and_eq_true] at hENsOk
  rcases hENsOk with ⟨hENsSorted, hENsGe⟩
  set eNs := (aux.rGrid.map fun r => (r.num.toNat, r.den)).map fun (rN, rD) =>
    expLowNat S64 ((iv.xHi - 1) * 1561 * rN) (2 ^ D * rD) iv.jDel
  set efNs := eNs.map fun e => ((e - S64) * S64) / e
  cases hAb : fetchCandsCache aux aux.rGrid.length
      (envD.cellPLo.map fun p => (p.num.toNat * S64) / p.den) iv.candChoices ca1 with
  | none => simp [hAb] at hok
  | some ab =>
    rcases ab with ⟨mR, W, ca2'⟩
    simp only [hAb] at hok
    have ⟨hBuildW, hca2'⟩ := fetchCandsCache_spec hca1 hAb
    have ⟨hokR, hok⟩ := ite_not_none_eq_some hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hokR
    rcases hokR with ⟨hmRLt, hmRLeCap⟩
    have ⟨hdlbNN, hok⟩ := ite_not_none_eq_some hok
    rw [decide_eq_true_eq] at hdlbNN
    have ⟨hokTot, hcaEq⟩ := ite_some_eq_some hok
    subst hcaEq
    -- `expLow` exactness + monotonicity on `rGrid`
    have ⟨hrNN, hrMono⟩ := rGridSorted_spec hrSorted
    set uHi1 : ℚ := ((iv.xHi - 1 : ℕ) : ℚ) / S
    set F : ℕ → ℚ := fun r => 1 - 1 / expLow (uHi1 * (1561 * aux.rGrid.getD r 0)) iv.jDel 64
    set expTree := BinTree.ofList (aux.rGrid.map fun r => 1 - 1 / expLow (uHi1 * (1561 * r)) iv.jDel 64)
    have hENsLen : eNs.length = aux.rGrid.length := by simp [eNs]
    have hEfNsLen : efNs.length = aux.rGrid.length := by simp [efNs, hENsLen]
    have hENsGeAt : ∀ r < aux.rGrid.length, S64 ≤ eNs.getD r 0 := by
      intro r hr
      rw [List.all_eq_true] at hENsGe
      have hm := hENsGe (eNs.getD r 0) (by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : r < eNs.length), Option.getD_some]
        exact List.getElem_mem _)
      exact decide_eq_true_eq.mp hm
    have hENsEqExp : ∀ r < aux.rGrid.length,
        (eNs.getD r 0 : ℚ) / (S64 : ℚ) = expLow (uHi1 * (1561 * aux.rGrid.getD r 0)) iv.jDel 64 := by
      intro r hr
      have hr0 := hrNN r hr
      set rg := aux.rGrid.getD r 0
      have hget : eNs.getD r 0 = expLowNat S64 ((iv.xHi - 1) * 1561 * rg.num.toNat) (2 ^ D * rg.den) iv.jDel := by
        unfold eNs; rw [List.map_map, list_getD_map_lt _ aux.rGrid r 0 0 hr]; rfl
      rw [hget]
      have hargNN : 0 ≤ uHi1 * (1561 * rg) := mul_nonneg (by unfold uHi1; positivity) (mul_nonneg (by norm_num) hr0)
      have h1 := expLow_eq_expLowNat 64 hargNN iv.jDel
      rw [← S64_eq, ← S64_cast] at h1
      have hdivEq : (((iv.xHi - 1) * 1561 * rg.num.toNat : ℕ) : ℚ) / ((2 ^ D * rg.den : ℕ) : ℚ) =
          ((uHi1 * (1561 * rg)).num.toNat : ℚ) / ((uHi1 * (1561 * rg)).den : ℚ) := by
        rw [rat_nonneg_eq_div hargNN]
        conv_rhs => unfold uHi1 S; rw [← rat_nonneg_eq_div hr0]
        push_cast; ring
      have h2 := expLowNat_eq_of_div_eq S64 (p₂ := (uHi1 * (1561 * rg)).num.toNat) (q₂ := (uHi1 * (1561 * rg)).den)
        (Nat.mul_pos (by positivity) rg.den_pos) (uHi1 * (1561 * rg)).den_pos hdivEq iv.jDel
      rw [h2]; exact h1.symm
    have hFexp : ∀ r < aux.rGrid.length, expTree.getD r 0 = F r := by
      intro r hr; unfold expTree F; rw [BinTree.ofList_getD, list_getD_map_lt _ aux.rGrid r 0 0 hr]
    have hFnn : ∀ r < aux.rGrid.length, 0 ≤ F r := by
      intro r hr; unfold F; rw [← hENsEqExp r hr]
      have hgeQ : (S64 : ℚ) ≤ (eNs.getD r 0 : ℚ) := by exact_mod_cast hENsGeAt r hr
      have hinv : 1 / ((eNs.getD r 0 : ℚ) / (S64 : ℚ)) ≤ 1 := by
        rw [div_le_one (div_pos (by linarith only [hgeQ, hS64]) hS64), le_div_iff₀ hS64, one_mul]; exact hgeQ
      linarith only [hinv]
    have hEleF : ∀ r < aux.rGrid.length, (efNs.getD r 0 : ℚ) / (S64 : ℚ) ≤ F r := by
      intro r hr; unfold F; rw [← hENsEqExp r hr]
      have hget : efNs.getD r 0 = ((eNs.getD r 0 - S64) * S64) / eNs.getD r 0 := by
        unfold efNs; rw [list_getD_map_lt _ eNs r 0 0 (by omega)]
      rw [hget]
      have hge := hENsGeAt r hr
      have hePos : 0 < eNs.getD r 0 := Nat.lt_of_lt_of_le (by rw [S64_eq]; positivity) hge
      have hePosQ : (0 : ℚ) < (eNs.getD r 0 : ℚ) := by exact_mod_cast hePos
      have h1 := div_le_div_of_nonneg_right (nat_div_le_div ((eNs.getD r 0 - S64) * S64) (eNs.getD r 0) hePos) (le_of_lt hS64)
      have heq : (((eNs.getD r 0 - S64) * S64 : ℕ) : ℚ) / (eNs.getD r 0 : ℚ) / (S64 : ℚ) =
          1 - 1 / ((eNs.getD r 0 : ℚ) / (S64 : ℚ)) := by
        push_cast; rw [Nat.cast_sub hge]; field_simp
      rwa [heq] at h1
    have hFmono : ∀ r₁ r₂, r₁ ≤ r₂ → r₂ < aux.rGrid.length → F r₁ ≤ F r₂ := by
      intro r₁ r₂ hle hr2; unfold F
      rw [← hENsEqExp r₁ (by omega), ← hENsEqExp r₂ hr2]
      have he1Q : (0 : ℚ) < (eNs.getD r₁ 0 : ℚ) / (S64 : ℚ) := by
        have : (S64 : ℚ) ≤ (eNs.getD r₁ 0 : ℚ) := by exact_mod_cast hENsGeAt r₁ (by omega)
        exact div_pos (by linarith only [this, hS64]) hS64
      have hmQ : (eNs.getD r₁ 0 : ℚ) / (S64 : ℚ) ≤ (eNs.getD r₂ 0 : ℚ) / (S64 : ℚ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast natSorted_mono hENsSorted r₁ r₂ hle (by omega)) (le_of_lt hS64)
      have hinv := one_div_le_one_div_of_le he1Q hmQ
      linarith only [hinv]
    have ⟨hChLen, _, _, hAllChs, hDotLe⟩ :=
      buildAbelWGo_spec hEfNsLen hFexp hFnn hEleF hFmono 0 envD.cellPLo iv.candChoices
        0 (List.replicate aux.rGrid.length 0) W mR hpDnn (List.length_replicate ..) hBuildW
    rw [dotNat_replicate_zero, Nat.cast_zero, zero_div, zero_add] at hDotLe
    -- Lift `okCands`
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
    -- Lift `dlbPois` and `dlbRat`
    set dlbPoisF : ℚ := (iv.bHi / 1561) * ((dotNat W efNs : ℚ) / ((S128 : ℚ) * (S64 : ℚ)))
    set dlbPoisOrig : ℚ := ((List.range envD.cells.length).map fun i =>
      envD.cellPLo.getD i 0 * (iv.bHi / 1561) *
        staircaseVal uHi1 iv.jDel deltaCands 0 (iv.candChoices.getD i [])).sum
    have hDlbPoisLe : dlbPoisF ≤ dlbPoisOrig := by
      have hsumEq : dlbPoisOrig =
          (iv.bHi / 1561) * sumZipFast (fun p chs => p * staircaseValFast aux.dcTree expTree 0 chs) envD.cellPLo iv.candChoices := by
        rw [← sumZipFast_eq_range' _ 0 [] envD.cellPLo iv.candChoices envD.cells.length hcellPD (by omega)]
        rw [list_mul_sum_rat, List.map_map]; unfold dlbPoisOrig
        congr 1; apply List.map_congr_left; intro i hi; rw [List.mem_range] at hi
        simp only [Function.comp_def]
        rw [staircaseValFast_eq' hwf hdcZip 0 _ (fun j hj => (hAllIdxMem i hi j hj).1)]; ring
      rw [hsumEq]
      exact mul_le_mul_of_nonneg_left hDotLe (div_nonneg (le_of_lt hbHiPos) (by norm_num))
    set dcap := iv.bHi / 1561
    set sCap := iv.rCap * iv.bHi
    set dcapRatHi : ℚ := if dcap / (2 * uLo) ≤ sCap / 2 then dcap / (2 * uLo) else sCap / 2
    have hdcapRatNN : 0 ≤ dcapRatHi := by
      unfold dcapRatHi dcap sCap
      split_ifs
      · exact div_nonneg (div_nonneg (le_of_lt hbHiPos) (by norm_num)) (by linarith only [huLoPos])
      · exact div_nonneg (mul_nonneg hrCapNN (le_of_lt hbHiPos)) (by norm_num)
    set dlbPosRatF : ℚ := (((iv.xLo - 1 : ℕ) : ℚ) / (iv.xLo : ℚ)) * (dlbPoisF / (2 * uHi1))
    set dlbPosRat0 : ℚ := (((iv.xLo - 1 : ℕ) : ℚ) / (iv.xLo : ℚ)) * (dlbPoisOrig / (2 * uHi1))
    have hDlbPosLe : dlbPosRatF ≤ dlbPosRat0 := by
      have huHi1Pos : 0 < uHi1 := div_pos (by exact_mod_cast (by omega : 0 < iv.xHi - 1)) hSpos
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hDlbPoisLe (by linarith only [huHi1Pos]))
        (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    set dlbRatF : ℚ :=
      if iv.useMulDelta then dlbPosRatF / (1 - envD.tail) - dcapRatHi * (envD.tail / (1 - envD.tail) + binDF)
      else dlbPosRatF - dcapRatHi * (envD.tail + binDF)
    set dlbRat0 : ℚ :=
      if iv.useMulDelta then dlbPosRat0 / (1 - envD.tail) - dcapRatHi * (envD.tail / (1 - envD.tail) + binD0)
      else dlbPosRat0 - dcapRatHi * (envD.tail + binD0)
    have hDlbRatLe : dlbRatF ≤ dlbRat0 := by
      unfold dlbRatF dlbRat0
      split_ifs
      · have h1 := div_le_div_of_nonneg_right hDlbPosLe (le_of_lt htailD)
        have h2 := mul_le_mul_of_nonneg_left (add_le_add (le_refl (envD.tail / (1 - envD.tail))) hbinDLe) hdcapRatNN
        exact sub_le_sub h1 h2
      · have h2 := mul_le_mul_of_nonneg_left (add_le_add (le_refl envD.tail) hbinDLe) hdcapRatNN
        exact sub_le_sub hDlbPosLe h2
    have hDlbRat0NN : 0 ≤ dlbRat0 := le_trans hdlbNN hDlbRatLe
    -- Match `nearSums` / `p1Sums` and bound `hRat`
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
    have hp1ThrEq :
        (if (decide (iv.nearIdx < aux.nearSums.length) && decide (iv.p1Idx < aux.p1Sums.length) &&
            decide ((aux.nearSums.getD iv.nearIdx (0, 0)).1 = (aux.p1Sums.getD iv.p1Idx (0, 0)).1))
         then (aux.p1Sums.getD iv.p1Idx (0, 0)).1 else 0) =
        (if (decide (iv.nearIdx < nearTabs.length) && decide (iv.p1Idx < p1Tabs.length) &&
            decide ((nearTabs.getD iv.nearIdx ⟨0, []⟩).thr = (p1Tabs.getD iv.p1Idx ⟨0, []⟩).thr))
         then (p1Tabs.getD iv.p1Idx ⟨0, []⟩).thr else 0) := by
      rw [hUseTabsEq]
      split_ifs with hu
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hu
        have hpe := allZipFast_getD' (0, 0) ⟨0, []⟩ hp1Zip iv.p1Idx (by omega)
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hpe; exact hpe.1.1
      · rfl
    set useTabs0 := decide (iv.nearIdx < nearTabs.length) && decide (iv.p1Idx < p1Tabs.length) &&
      decide ((nearTabs.getD iv.nearIdx ⟨0, []⟩).thr = (p1Tabs.getD iv.p1Idx ⟨0, []⟩).thr)
    set p1Thr0 := if useTabs0 then (p1Tabs.getD iv.p1Idx ⟨0, []⟩).thr else 0
    set p1Hinge0 := if useTabs0 then
        (((List.range envE.cells.length).map fun i => envE.cellP.getD i 0 * ((nearTabs.getD iv.nearIdx ⟨0, []⟩).certs.getD i defChernoff).val).sum +
          envE.restP) / (1 - envE.tail) + S * binE0
      else envE.meanPTot / (1 - envE.tail) + S * binE0
    set p1HingeF := if (decide (iv.nearIdx < aux.nearSums.length) && decide (iv.p1Idx < aux.p1Sums.length) &&
          decide ((aux.nearSums.getD iv.nearIdx (0, 0)).1 = (aux.p1Sums.getD iv.p1Idx (0, 0)).1)) then
        ((aux.nearSums.getD iv.nearIdx (0, 0)).2 + envE.restP) / (1 - envE.tail) + S * binEF
      else envE.meanPTot / (1 - envE.tail) + S * binEF
    have hp1HingeLe : p1Hinge0 ≤ p1HingeF := by
      unfold p1Hinge0 p1HingeF; rw [hUseTabsEq]
      split_ifs with hu
      · simp only [useTabs0, Bool.and_eq_true, decide_eq_true_eq] at hu
        have hne := allZipFast_getD' (0, 0) ⟨0, []⟩ hnearZip iv.nearIdx (by omega)
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hne
        rw [hne.2, ← sumZipFast_eq_range' (fun p (ch : ChernoffCert) => p * ch.val) 0 defChernoff
          envE.cellP (nearTabs.getD iv.nearIdx ⟨0, []⟩).certs envE.cells.length hcellPE hne.1.2]
        have h1 := mul_le_mul_of_nonneg_left hbinELe (le_of_lt hSpos); linarith only [h1]
      · exact hMeanPLe
    set p1Prob0 := if useTabs0 then
        (((List.range envE.cells.length).map fun i => envE.cellP.getD i 0 * ((p1Tabs.getD iv.p1Idx ⟨0, []⟩).certs.getD i defChernoff).val).sum +
          envE.restProb) / (1 - envE.tail) + binE0
      else 1
    set p1ProbF := if (decide (iv.nearIdx < aux.nearSums.length) && decide (iv.p1Idx < aux.p1Sums.length) &&
          decide ((aux.nearSums.getD iv.nearIdx (0, 0)).1 = (aux.p1Sums.getD iv.p1Idx (0, 0)).1)) then
        ((aux.p1Sums.getD iv.p1Idx (0, 0)).2 + envE.restProb) / (1 - envE.tail) + binEF
      else 1
    have hp1ProbLe : p1Prob0 ≤ p1ProbF := by
      unfold p1Prob0 p1ProbF; rw [hUseTabsEq]
      split_ifs with hu
      · simp only [useTabs0, Bool.and_eq_true, decide_eq_true_eq] at hu
        have hpe := allZipFast_getD' (0, 0) ⟨0, []⟩ hp1Zip iv.p1Idx (by omega)
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hpe
        rw [hpe.2, ← sumZipFast_eq_range' (fun p (ch : ChernoffCert) => p * ch.val) 0 defChernoff
          envE.cellP (p1Tabs.getD iv.p1Idx ⟨0, []⟩).certs envE.cells.length hcellPE hpe.1.2]
        linarith only [hbinELe]
      · exact le_rfl
    set covAQ : ℚ := (N : ℚ) / (2 : ℚ) ^ b + ((iv.xHi + (Mscan - 1) * lmaxHi : ℕ) : ℚ) / S
    set c1Q : ℚ := (2 : ℚ) - (1 : ℚ) / (2 : ℚ) ^ (H - b)
    set l1Q : ℚ := covAQ + uHi * c1Q
    have hp1ThrEq' :
        (if (iv.nearIdx < aux.nearSums.length ∧ iv.p1Idx < aux.p1Sums.length) ∧
            (aux.nearSums.getD iv.nearIdx (0, 0)).1 = (aux.p1Sums.getD iv.p1Idx (0, 0)).1
         then (aux.p1Sums.getD iv.p1Idx (0, 0)).1 else 0) = p1Thr0 := by
      rw [← hp1ThrEq]
      congr 1; simp only [Bool.and_eq_true, decide_eq_true_eq]
    rw [hp1ThrEq'] at hp1ThrNN hBell5 hBell6
    have hHRatLe : (uHi * p1Hinge0 + (l1Q + uHi * p1Thr0) * p1Prob0) / 2 ≤
        (uHi * p1HingeF + (l1Q + uHi * p1Thr0) * p1ProbF) / 2 := by
      have h1 := mul_le_mul_of_nonneg_left hp1HingeLe huHiNN
      have h2 := mul_le_mul_of_nonneg_left hp1ProbLe (add_nonneg hl1QNN (mul_nonneg huHiNN hp1ThrNN))
      linarith only [h1, h2]
    -- Bellman preconditions
    set pfLo := 1 - 1 / (S - (iv.xHi : ℚ))
    have hpfLoPos : 0 < pfLo := by
      unfold pfLo S
      have hgt : (2 : ℚ) < (2 : ℚ) ^ D - (iv.xHi : ℚ) := by
        have : ((2 + iv.xHi : ℕ) : ℚ) < (2 : ℚ) ^ D := by exact_mod_cast (by omega : 2 + iv.xHi < 2 ^ D)
        push_cast at this; linarith only [this]
      have hinv : 1 / ((2 : ℚ) ^ D - (iv.xHi : ℚ)) < 1 := by rw [div_lt_one (by linarith only [hgt])]; linarith only [hgt]
      linarith only [hinv]
    have hBell2Orig : sCap + 3 * dcap ≤ pfLo * (1 / expUp ccArg 10 64) * iv.bHi := by
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCCLoLe (le_of_lt hpfLoPos)) (le_of_lt hbHiPos)
      linarith only [hBell2, h1]
    have hBell3Orig : covAQ + uHi * (c1Q + 3) + sCap + 2 * dcap ≤ (1 / expUp ((2 * (iv.xHi : ℚ)) / (S - (iv.xHi : ℚ) - 1)) 10 64) * pfLo * iv.bHi := by
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hWMinLoLe (le_of_lt hpfLoPos)) (le_of_lt hbHiPos)
      linarith only [hBell3, h1]
    have hBell4Orig : covAQ + uHi * (c1Q + 3) + sCap + 2 * dcap +
        (1 / expUp ((2 * (iv.xHi : ℚ)) / (S - (iv.xHi : ℚ) - 1)) 10 64) * pfLo * (3 * uHi) ≤
        (1 / expUp ((2 * (iv.xHi : ℚ)) / (S - (iv.xHi : ℚ) - 1)) 10 64) * pfLo := by
      have hcovNN0 : 0 ≤ covAQ := by unfold covAQ; positivity
      have hc1NN : 0 ≤ c1Q := by
        unfold c1Q
        have hle : (1 : ℚ) / (2 : ℚ) ^ (H - b) ≤ 1 := by
          rw [div_le_one (by positivity)]; exact_mod_cast (Nat.one_le_two_pow (n := H - b))
        linarith only [hle]
      have hlhsNN : 0 ≤ covAQ + uHi * (c1Q + 3) + sCap + 2 * dcap := by
        have h1 : 0 ≤ sCap := mul_nonneg hrCapNN (le_of_lt hbHiPos)
        have h2 : 0 ≤ dcap := div_nonneg (le_of_lt hbHiPos) (by norm_num)
        have h3 : 0 ≤ uHi * (c1Q + 3) := mul_nonneg huHiNN (by linarith only [hc1NN])
        linarith only [hcovNN0, h1, h2, h3]
      have h1sub3 : 0 ≤ 1 - 3 * uHi := by
        have hprodPos := mul_pos hWMinLoPos hpfLoPos
        have hnn : (wMinLo * pfLo) * (1 - 3 * uHi) ≥ 0 := by linarith only [hBell4, hlhsNN]
        exact nonneg_of_mul_nonneg_right hnn hprodPos
      have hdiff := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hWMinLoLe (le_of_lt hpfLoPos)) h1sub3
      linarith only [hBell4, hdiff]
    have hBell5Orig : l1Q + uHi * p1Thr0 ≤ (1 / expUp ((2 * (iv.xHi : ℚ)) / (S - (iv.xHi : ℚ) - 1)) 10 64) * pfLo * iv.bHi := by
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hWMinLoLe (le_of_lt hpfLoPos)) (le_of_lt hbHiPos)
      linarith only [hBell5, h1]
    have hBell6Orig : l1Q + uHi * p1Thr0 +
        (1 / expUp ((2 * (iv.xHi : ℚ)) / (S - (iv.xHi : ℚ) - 1)) 10 64) * pfLo * (uHi * p1Thr0) ≤
        (1 / expUp ((2 * (iv.xHi : ℚ)) / (S - (iv.xHi : ℚ) - 1)) 10 64) * pfLo := by
      have hlhsNN : 0 ≤ l1Q + uHi * p1Thr0 := add_nonneg hl1QNN (mul_nonneg huHiNN hp1ThrNN)
      have h1sub : 0 ≤ 1 - uHi * p1Thr0 := by
        have hprodPos := mul_pos hWMinLoPos hpfLoPos
        have hnn : (wMinLo * pfLo) * (1 - uHi * p1Thr0) ≥ 0 := by linarith only [hBell6, hlhsNN]
        exact nonneg_of_mul_nonneg_right hnn hprodPos
      have hdiff := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hWMinLoLe (le_of_lt hpfLoPos)) h1sub
      linarith only [hBell6, hdiff]
    -- Coverage bounds
    set cA := (covAQ / 2 + uHi * c1Q / 6) * uHi
    set cB := uHi * uHi / 6
    set covCellsOrig := ((List.range envE.cells.length).map fun i =>
      let p := envE.cellP.getD i 0
      let c := envE.cells.getD i defUCell
      let m := cellMeanHi D H b k a 0 envE c
      let v := cellVarHi D H b k a 0 envE c
      let lin := (covAQ / 2 + uHi * c1Q / 6) * (uHi * m) + (uHi * uHi / 6) * (m * m + v)
      p * (if lin ≤ 1 then lin else 1)).sum
    have hCovInfoEq : covCellsOrig = (aux.covInfo.map fun (p, m, v) =>
        let lin := cA * m + cB * (m * m + v)
        p * (if lin ≤ 1 then lin else 1)).sum := by
      have h1 := checkCovInfo_sum_eq' (fun p m v =>
        let lin := (covAQ / 2 + uHi * c1Q / 6) * (uHi * m) + (uHi * uHi / 6) * (m * m + v)
        p * (if lin ≤ 1 then lin else 1)) envE.cellP envE.cells aux.covInfo hcovInfo
      unfold covCellsOrig
      rw [h1]; congr 1; apply List.map_congr_left; intro ⟨p, m, v⟩ _
      have : (covAQ / 2 + uHi * c1Q / 6) * (uHi * m) + (uHi * uHi / 6) * (m * m + v) =
          cA * m + cB * (m * m + v) := by unfold cA cB; ring
      dsimp only; rw [this]
    have hCovLinLe : covCellsOrig ≤
        cA * (((sumCovTriples (mkCovTriples aux.covInfo)).1 : ℚ) / (S128 : ℚ)) +
        cB * (((sumCovTriples (mkCovTriples aux.covInfo)).2 : ℚ) / (S128 : ℚ)) := by
      rw [hCovInfoEq]
      have h := covCells_le_lin hcANN hcBNN aux.covInfo hcovNN
      convert h using 1; ring
    have hCovTightLe : covCellsOrig ≤
        (covCellsPureNat ((cA.num.toNat * S64 + cA.den - 1) / cA.den)
          ((cB.num.toNat * S64 + cB.den - 1) / cB.den) (mkCovTriples aux.covInfo) : ℚ) / ((S128 : ℚ) * (S64 : ℚ)) := by
      rw [hCovInfoEq]; exact covCells_le_pureNat hcANN hcBNN aux.covInfo hcovNN
    have hCovRatMono : ∀ ccF, covCellsOrig ≤ ccF →
        ((covCellsOrig + envE.restProb) / (1 - envE.tail) + binE0) / 2 ≤
        ((ccF + envE.restProb) / (1 - envE.tail) + binEF) / 2 := by
      intro ccF hcc
      have h1 := div_le_div_of_nonneg_right (add_le_add hcc (le_refl envE.restProb)) (le_of_lt htailE)
      exact div_le_div_of_nonneg_right (add_le_add h1 hbinELe) (by norm_num)
    -- Combine 3-tier `okTot`
    have hTotOrig :
        (1 - iv.bLo) / (2 * uLo) - dlbRat0 +
        (((bLoUb * excCellsOrig + excRest) / (1 - envE.tail) + binE0) / (2 * uLo) +
          excN6Val D H b k a iv.xLo hbStar bLoUb uLo binE0 exactN6) +
        ((covCellsOrig + envE.restProb) / (1 - envE.tail) + binE0) / 2 +
        (uHi * p1Hinge0 + (l1Q + uHi * p1Thr0) * p1Prob0) / 2 +
        (lwHi / 2) * ((envE.meanPTot / (1 - envE.tail) + S * binE0) * (1 + ((k + 1 : ℕ) : ℚ) * (iv.bHi / 1561))) +
        (uHi * lwHi / 2) * (envE.meanPTot / (1 - envE.tail) + S * binE0) +
        ((2 : ℚ) ^ 32 / S) * (sCap + 3 * dcap) / 2 ≤
        (1 - 1 / (2 : ℚ) ^ 40) * (1 + 1 / (iv.xHi : ℚ)) := by
      rw [hp1ThrEq] at hokTot
      rcases ite_decide_or hokTot with h1 | hokTot2
      · have hcov := hCovRatMono _ hCovLinLe
        exact le_trans (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
          (sub_le_sub_left hDlbRatLe _) hExcRatLinLe) hcov) hHRatLe) hGNewLe) hPrice2Le) le_rfl) h1
      · rcases ite_decide_or hokTot2 with h2 | hokTot3
        · have hcov := hCovRatMono _ hCovTightLe
          exact le_trans (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
            (sub_le_sub_left hDlbRatLe _) hExcRatLinLe) hcov) hHRatLe) hGNewLe) hPrice2Le) le_rfl) h2
        · rw [decide_eq_true_eq] at hokTot3
          have hcov := hCovRatMono _ hCovTightLe
          exact le_trans (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
            (sub_le_sub_left hDlbRatLe _) hExcRatTightLe) hcov) hHRatLe) hGNewLe) hPrice2Le) le_rfl) hokTot3
    refine ⟨?_, hca2'⟩
    unfold checkInterval
    dsimp only
    rw [hBell]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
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
                      decide_eq_true hBell1⟩,
                    decide_eq_true hBell2Orig⟩,
                  decide_eq_true hBell3Orig⟩,
                decide_eq_true hBell4Orig⟩,
              decide_eq_true hBell5Orig⟩,
            decide_eq_true hBell6Orig⟩,
          hokCandsOrig⟩,
        decide_eq_true hDlbRat0NN⟩,
      decide_eq_true hTotOrig⟩

private theorem checkIntervalFast2Body_sound {D v H b k a N : ℕ}
    {envE envD : PoisEnvCert} {exactN6 : Option ExactN6Cert}
    {excTabs nearTabs p1Tabs : List HingeTableCert}
    {deltaCands : List DeltaCandCert} {aux : UnifiedFastAux}
    {iv : IntervalCert} {binEF binDF : ℚ} {ca1 ca2 : IvCache}
    (hH : D - H ≤ a * k) (hk4 : 4 ≤ k)
    (haux : checkFastAux D H b k a envE envD excTabs nearTabs p1Tabs deltaCands aux = true)
    (hrSorted : rGridSorted aux.rGrid = true)
    (hpDnn : envD.cellPLo.all (fun p => decide (0 ≤ p)) = true)
    (hcovNN : aux.covInfo.all (fun (p, m, v) => decide (0 ≤ p) && decide (0 ≤ m) && decide (0 ≤ m * m + v)) = true)
    (htailE : 0 < 1 - envE.tail) (htailD : 0 < 1 - envD.tail)
    (hn6nn : ExactN6NN exactN6) :
    let S : ℚ := (2 : ℚ) ^ D
    let uLo : ℚ := (iv.xLo : ℚ) / S
    let uHi : ℚ := (iv.xHi : ℚ) / S
    let Mscan := scanMb H b
    let lmaxHi := lmaxB H b iv.xHi
    let denHi : ℚ := S - ((iv.xHi + 2 ^ 32 + (Mscan - 1) * lmaxHi : ℕ) : ℚ)
    let lwHi : ℚ := (2 * (Mscan : ℚ) - 1) / ((Mscan : ℚ) * denHi)
    let xlw := (iv.xHi : ℚ) * lwHi
    let rTilt := binTilt D iv.xHi
    let bs0 := (aux.excVals.getD iv.excIdx (0, [])).1
    let hs0 := (aux.excVals.getD iv.excIdx (0, [])).2
    let sb0 := S - bs0
    ((rTilt - 1 : ℕ) : ℚ) * xlw < 4096 →
    expUp (((rTilt - 1 : ℕ) : ℚ) * xlw) 12 64 / (rTilt : ℚ) ^ (envE.kMax + 1) ≤ binEF →
    expUp (((rTilt - 1 : ℕ) : ℚ) * xlw) 12 64 / (rTilt : ℚ) ^ (envD.kMax + 1) ≤ binDF →
    IvCacheValid D H k a envE envD exactN6 aux ca1 →
    checkIntervalFast2Body D v b k N (mkPrecomp0 D H k a) envE envD exactN6 aux
      S (2 ^ D) Mscan aux.rGrid.length ((2 : ℚ) - (1 : ℚ) / (2 : ℚ) ^ (H - b))
      (aux.rGrid.map fun r => (r.num.toNat, r.den))
      (envE.cellP.map fun p => (p.num.toNat * S64 + p.den - 1) / p.den)
      (envD.cellPLo.map fun p => (p.num.toNat * S64) / p.den)
      (mkCovTriples aux.covInfo)
      (((sumCovTriples (mkCovTriples aux.covInfo)).1 : ℚ) / (S128 : ℚ))
      (((sumCovTriples (mkCovTriples aux.covInfo)).2 : ℚ) / (S128 : ℚ))
      (1 - envE.tail) (1 - envD.tail)
      iv uLo uHi lmaxHi lwHi binEF binDF bs0 sb0.num.toNat sb0.den
      (hs0.map fun h => (h.num.toNat, h.den))
      (hs0.all fun h => decide (0 ≤ h) && decide (h < sb0))
      (sumPHNat envE.cellP hs0)
      (exactN6HBar (mkPrecomp0 D H k a) 2 bs0 exactN6)
      (exactN6HBar (mkPrecomp0 D H k a) 3 bs0 exactN6)
      ((1 - uLo) / expLow uLo 16 64) ca1 = some ca2 →
    checkInterval D v H b k a N envE envD exactN6 excTabs nearTabs p1Tabs deltaCands iv = true ∧
    IvCacheValid D H k a envE envD exactN6 aux ca2 := by
  intro S uLo uHi Mscan lmaxHi denHi lwHi xlw rTilt bs0 hs0 sb0 hTiltLt hbinELe hbinDLe hca1 hok
  have haux' := haux
  unfold checkFastAux at haux'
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
  have ha1 := Bool.and_eq_true _ _ |>.mp ha2.1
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
    | some n => simp only [h, decide_eq_true_eq] at hwfRaw; subst hwfRaw; rfl
  have hExcLen : aux.excVals.length = excTabs.length := allZipFast_len' hexcZip
  clear haux' ha1 ha2 ha3 ha4 ha5 ha6 ha7 ha8 ha9 ha10 ha11 ha12 hwfRaw
  have hS64 : (0 : ℚ) < (S64 : ℚ) := by rw [S64_cast]; positivity
  unfold checkIntervalFast2Body at hok
  dsimp only at hok
  have ⟨hWMinOk, hok⟩ := ite_not_none_eq_some hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hWMinOk
  rcases hWMinOk with ⟨hWMinNN, hWMinLt⟩
  set wMinArg := (2 * (iv.xHi : ℚ)) / (S - (iv.xHi : ℚ) - 1)
  have hWMinUpLe : expUp wMinArg 10 64 ≤ (expUpN S64 S64m1 wMinArg.num.toNat wMinArg.den 10 : ℚ) / (S64 : ℚ) := by
    have hlt : wMinArg.num.toNat < wMinArg.den * 2 ^ 10 := by
      have hd : (0 : ℚ) < (wMinArg.den : ℚ) := by exact_mod_cast wMinArg.den_pos
      have h1 : (wMinArg.num.toNat : ℚ) / (wMinArg.den : ℚ) < 16 := by rwa [rat_nonneg_eq_div hWMinNN]
      rw [div_lt_iff₀ hd] at h1
      have h2 : (wMinArg.num.toNat : ℚ) < ((wMinArg.den * 2 ^ 10 : ℕ) : ℚ) := by push_cast; linarith only [h1, hd]
      exact_mod_cast h2
    have h := expUp_le_expUpN 64 wMinArg.den_pos (le_of_eq (rat_nonneg_eq_div hWMinNN).symm) hlt
    rwa [← S64m1_eq, ← S64_eq, ← S64_cast] at h
  have hWMinLoPos : 0 < (S64 : ℚ) / ((expUpN S64 S64m1 wMinArg.num.toNat wMinArg.den 10 : ℕ) : ℚ) := by
    have hge1 := expUp_ge_one wMinArg 10 64 hWMinNN (by linarith only [hWMinLt] : wMinArg < (2 : ℚ) ^ 10)
    have hpos : (0 : ℚ) < (expUpN S64 S64m1 wMinArg.num.toNat wMinArg.den 10 : ℚ) := by
      have : (1 : ℚ) ≤ _ := le_trans hge1 hWMinUpLe
      rw [le_div_iff₀ hS64, one_mul] at this; linarith only [this, hS64]
    exact div_pos hS64 hpos
  have hWMinLoLe : (S64 : ℚ) / ((expUpN S64 S64m1 wMinArg.num.toNat wMinArg.den 10 : ℕ) : ℚ) ≤ 1 / expUp wMinArg 10 64 := by
    have hge1 := expUp_ge_one wMinArg 10 64 hWMinNN (by linarith only [hWMinLt] : wMinArg < (2 : ℚ) ^ 10)
    have hle := one_div_le_one_div_of_le (by linarith only [hge1] : (0 : ℚ) < expUp wMinArg 10 64) hWMinUpLe
    have heq : 1 / ((expUpN S64 S64m1 wMinArg.num.toNat wMinArg.den 10 : ℚ) / (S64 : ℚ)) =
        (S64 : ℚ) / ((expUpN S64 S64m1 wMinArg.num.toNat wMinArg.den 10 : ℕ) : ℚ) := by
      have hpos : (0 : ℚ) < (expUpN S64 S64m1 wMinArg.num.toNat wMinArg.den 10 : ℚ) := by
        have : (1 : ℚ) ≤ _ := le_trans hge1 hWMinUpLe
        rw [le_div_iff₀ hS64, one_mul] at this; linarith only [this, hS64]
      field_simp
    rwa [heq] at hle
  have ⟨hokCom, hok⟩ := ite_not_none_eq_some hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hokCom
  rcases hokCom with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hxLo1, hxLoHi⟩, h2xHi⟩, hDenOk⟩, hexcIdxLt⟩, hbs0NN⟩, hbs0Lt⟩, hcStarNN⟩, hucLt⟩, hcStarOr⟩, hbLoUbNN⟩, hbLoNN⟩, hbLoOr⟩, hbHiNN⟩, hbHiOr⟩, hallHsLt⟩, hokN6⟩
  have hexcGet := allZipFast_getD' (0, []) ⟨0, []⟩ hexcZip iv.excIdx hexcIdxLt
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hexcGet
  rcases hexcGet with ⟨⟨hbStarEq, hHsLen⟩, hHsZip⟩
  have hHsEq : ∀ i < envE.cells.length, hs0.getD i 0 = ((excTabs.getD iv.excIdx ⟨0, []⟩).certs.getD i defChernoff).val := by
    intro i hi; exact decide_eq_true_eq.mp (allZipFast_getD' 0 defChernoff hHsZip i (by omega))
  have hSpos : (0 : ℚ) < S := by positivity
  have huLoPos : 0 < uLo := div_pos (by exact_mod_cast (by omega : 0 < iv.xLo)) hSpos
  have huLoLt1 : uLo < 1 := by
    change (iv.xLo : ℚ) / (2 : ℚ) ^ D < 1
    rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : iv.xLo < 2 ^ D)
  have hSbPos : 0 < sb0 := sub_pos.mpr hbs0Lt
  have hMscan1 : 1 ≤ Mscan := Nat.one_le_two_pow
  have hDenHiPos : 0 < denHi := by
    change 0 < (2 : ℚ) ^ D - ((iv.xHi + 2 ^ 32 + (Mscan - 1) * lmaxHi : ℕ) : ℚ)
    have hltQ : ((iv.xHi + 2 ^ 32 + (Mscan - 1) * lmaxHi : ℕ) : ℚ) < (2 : ℚ) ^ D := by
      exact_mod_cast (by omega : iv.xHi + 2 ^ 32 + (Mscan - 1) * lmaxHi < 2 ^ D)
    linarith only [hltQ]
  have hLwHiNN : 0 ≤ lwHi := by
    have hMpos : (0 : ℚ) < (Mscan : ℚ) := by exact_mod_cast (by omega : 0 < Mscan)
    have hnum : (0 : ℚ) ≤ 2 * (Mscan : ℚ) - 1 := by
      have : (1 : ℚ) ≤ (Mscan : ℚ) := by exact_mod_cast hMscan1
      linarith only [this]
    exact div_nonneg hnum (mul_nonneg (le_of_lt hMpos) (le_of_lt hDenHiPos))
  have hcStarOrig : (bs0 / (1 - bs0 / S) - 1 ≤ 1) ∨ ((1 - uLo) * expUp (uLo * (bs0 / (1 - bs0 / S) - 1)) 14 64 ≤ 1) := by
    rcases hcStarOr with h1 | h2
    · exact Or.inl h1
    · right
      set uc := uLo * (bs0 / (1 - bs0 / S) - 1)
      have hucNN : 0 ≤ uc := mul_nonneg (le_of_lt huLoPos) hcStarNN
      have hlt : uc.num.toNat < uc.den * 2 ^ 14 := by
        have hd : (0 : ℚ) < (uc.den : ℚ) := by exact_mod_cast uc.den_pos
        have h1 : (uc.num.toNat : ℚ) / (uc.den : ℚ) < 16 := by rwa [rat_nonneg_eq_div hucNN]
        rw [div_lt_iff₀ hd] at h1
        have h2' : (uc.num.toNat : ℚ) < ((uc.den * 2 ^ 14 : ℕ) : ℚ) := by push_cast; linarith only [h1, hd]
        exact_mod_cast h2'
      have hexp := expUp_le_expUpN 64 uc.den_pos (le_of_eq (rat_nonneg_eq_div hucNN).symm) hlt
      rw [← S64m1_eq, ← S64_eq, ← S64_cast] at hexp
      exact le_trans (mul_le_mul_of_nonneg_left hexp (by linarith only [huLoLt1])) h2
  have hbLoOrig : (iv.bLo ≤ (1 - uLo) * (1 - uLo)) ∨
      ((iv.xLo : ℚ) / (S - 1) < 16 ∧ iv.bLo * expUp ((iv.xLo : ℚ) / (S - 1)) 14 64 ≤ 1 - uLo) := by
    rcases hbLoOr with h1 | ⟨h1, h2⟩
    · exact Or.inl h1
    · right; refine ⟨h1, ?_⟩
      have hSm1 : 0 < 2 ^ D - 1 := by omega
      have heq : (iv.xLo : ℚ) / (S - 1) = (iv.xLo : ℚ) / ((2 ^ D - 1 : ℕ) : ℚ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ D)]; push_cast; rfl
      have hlt : iv.xLo < (2 ^ D - 1) * 2 ^ 14 := by
        rw [heq] at h1
        have hd : (0 : ℚ) < ((2 ^ D - 1 : ℕ) : ℚ) := by exact_mod_cast hSm1
        rw [div_lt_iff₀ hd] at h1
        have h2' : (iv.xLo : ℚ) < (((2 ^ D - 1) * 2 ^ 14 : ℕ) : ℚ) := by push_cast; linarith only [h1, hd]
        exact_mod_cast h2'
      have hexp := expUp_le_expUpN 64 hSm1 (le_of_eq heq) hlt
      rw [← S64m1_eq, ← S64_eq, ← S64_cast] at hexp
      exact le_trans (mul_le_mul_of_nonneg_left hexp hbLoNN) h2
  have hbHiOrig : (iv.bHi ≤ (1 - 1 / S) * (1 - uHi) * (1 - uHi)) ∨
      ((iv.xHi : ℚ) / (S - 1) < 16 ∧ iv.bHi * expUp ((iv.xHi : ℚ) / (S - 1)) 14 64 ≤ (1 - 1 / S) * (1 - uHi)) := by
    rcases hbHiOr with h1 | ⟨h1, h2⟩
    · exact Or.inl h1
    · right; refine ⟨h1, ?_⟩
      have hSm1 : 0 < 2 ^ D - 1 := by omega
      have heq : (iv.xHi : ℚ) / (S - 1) = (iv.xHi : ℚ) / ((2 ^ D - 1 : ℕ) : ℚ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ D)]; push_cast; rfl
      have hlt : iv.xHi < (2 ^ D - 1) * 2 ^ 14 := by
        rw [heq] at h1
        have hd : (0 : ℚ) < ((2 ^ D - 1 : ℕ) : ℚ) := by exact_mod_cast hSm1
        rw [div_lt_iff₀ hd] at h1
        have h2' : (iv.xHi : ℚ) < (((2 ^ D - 1) * 2 ^ 14 : ℕ) : ℚ) := by push_cast; linarith only [h1, hd]
        exact_mod_cast h2'
      have hexp := expUp_le_expUpN 64 hSm1 (le_of_eq heq) hlt
      rw [← S64m1_eq, ← S64_eq, ← S64_cast] at hexp
      exact le_trans (mul_le_mul_of_nonneg_left hexp hbHiNN) h2
  have hAllHsOrig : ((List.range envE.cells.length).all fun i =>
      decide (((excTabs.getD iv.excIdx ⟨0, []⟩).certs.getD i defChernoff).val < S - (excTabs.getD iv.excIdx ⟨0, []⟩).thr)) = true := by
    rw [List.all_eq_true]
    intro i hi; rw [List.mem_range] at hi
    rw [decide_eq_true_eq, ← hHsEq i hi, ← hbStarEq]
    rw [List.all_eq_true] at hallHsLt
    have hm := hallHsLt (hs0.getD i 0) (by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hHsLen.symm ▸ hi), Option.getD_some]
      exact List.getElem_mem _)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
    exact hm.2
  have hOkN6Orig : okExactN6 D H k a (excTabs.getD iv.excIdx ⟨0, []⟩).thr S exactN6 = true := by
    rw [← hbStarEq, ← okExactN6Fast_eq hH]; exact hokN6
  -- Bound `excCellsOrig`
  set bLoUb := (1 - uLo) / expLow uLo 16 64
  set binE0 := expUp (((rTilt - 1 : ℕ) : ℚ) * xlw) 12 64 / (rTilt : ℚ) ^ (envE.kMax + 1)
  set excRest := if bLoUb * envE.restProb ≤ uLo * envE.restP then bLoUb * envE.restProb else uLo * envE.restP
  set excCellsOrig := ((List.range envE.cells.length).map fun i =>
    let p := envE.cellP.getD i 0
    let h := ((excTabs.getD iv.excIdx ⟨0, []⟩).certs.getD i defChernoff).val
    let a0 := h / (S - (excTabs.getD iv.excIdx ⟨0, []⟩).thr)
    let lin := (iv.xLo : ℚ) * a0
    let expB := if (iv.xLo : ℚ) * a0 / (1 - a0) < 16 then 1 - 1 / expUp ((iv.xLo : ℚ) * a0 / (1 - a0)) 12 64 else 1
    p * (if lin ≤ expB then lin else expB)).sum
  have hexcZipEq : excCellsOrig = sumZipFast (fun p h =>
      let a0 := h / sb0
      let lin := (iv.xLo : ℚ) * a0
      let expB := if (iv.xLo : ℚ) * a0 / (1 - a0) < 16 then 1 - 1 / expUp ((iv.xLo : ℚ) * a0 / (1 - a0)) 12 64 else 1
      p * (if lin ≤ expB then lin else expB)) envE.cellP hs0 := by
    rw [← sumZipFast_eq_range' _ 0 0 envE.cellP hs0 envE.cells.length hcellPE hHsLen]
    unfold excCellsOrig; congr 1; apply List.map_congr_left; intro i hi
    rw [List.mem_range] at hi; rw [← hHsEq i hi, ← hbStarEq]
  have hExcLinLe : excCellsOrig ≤ (iv.xLo : ℚ) * ((sumPHNat envE.cellP hs0 : ℕ) : ℚ) / (S96 : ℚ) / sb0 := by
    rw [hexcZipEq]; exact sumPHNat_ge hSbPos envE.cellP hs0 hcellPnn hallHsLt
  have hExcTightLe : excCellsOrig ≤
      (excCellsPureNat iv.xLo sb0.num.toNat sb0.den
        (envE.cellP.map fun p => (p.num.toNat * S64 + p.den - 1) / p.den)
        (hs0.map fun h => (h.num.toNat, h.den)) : ℚ) / ((S64 : ℚ) * (S96 : ℚ)) := by
    rw [hexcZipEq]; exact excCells_le_pureNat hSbPos envE.cellP hs0 hcellPnn hallHsLt
  have hExcRatMono : ∀ (ecF en6F : ℚ),
      excCellsOrig ≤ ecF →
      excN6Val D H b k a iv.xLo bs0 bLoUb uLo binE0 exactN6 ≤ en6F →
      ((bLoUb * excCellsOrig + excRest) / (1 - envE.tail) + binE0) / (2 * uLo) +
        excN6Val D H b k a iv.xLo bs0 bLoUb uLo binE0 exactN6 ≤
      ((bLoUb * ecF + excRest) / (1 - envE.tail) + binEF) / (2 * uLo) + en6F := by
    intro ecF en6F hec hen6
    have h1 := mul_le_mul_of_nonneg_left hec hbLoUbNN
    have h2 := div_le_div_of_nonneg_right (add_le_add h1 (le_refl excRest)) (le_of_lt htailE)
    have h3 := div_le_div_of_nonneg_right (add_le_add h2 hbinELe) (by linarith only [huLoPos] : (0 : ℚ) ≤ 2 * uLo)
    exact add_le_add h3 hen6
  have hExcN6LinLe := excN6Val_le_lin (b := b) (xLo := iv.xLo) hH hSbPos hbLoUbNN huLoPos hbinELe hn6nn
  have hExcN6TightLe := excN6Val_le_tight (b := b) (xLo := iv.xLo) hH hk4 hbs0NN hSbPos hbLoUbNN huLoPos hbinELe hn6nn hokN6
  have hExcLinLe' : excCellsOrig ≤ (iv.xLo : ℚ) * ((sumPHNat envE.cellP hs0 : ℚ) / (S96 : ℚ)) / (S - bs0) := by
    have heq : (iv.xLo : ℚ) * ((sumPHNat envE.cellP hs0 : ℚ) / (S96 : ℚ)) / (S - bs0) =
        (iv.xLo : ℚ) * (sumPHNat envE.cellP hs0 : ℚ) / (S96 : ℚ) / sb0 := by dsimp only [sb0]; ring
    rw [heq]; exact hExcLinLe
  have hExcRatLinLe := hExcRatMono _ _ hExcLinLe' hExcN6LinLe
  have hExcRatTightLe := hExcRatMono _ _ hExcTightLe hExcN6TightLe
  have hMeanPLe : envE.meanPTot / (1 - envE.tail) + S * binE0 ≤ envE.meanPTot / (1 - envE.tail) + S * binEF := by
    have h1 := mul_le_mul_of_nonneg_left hbinELe (le_of_lt hSpos); linarith only [h1]
  have hPrice2Le : (uHi * lwHi / 2) * (envE.meanPTot / (1 - envE.tail) + S * binE0) ≤
      (uHi * lwHi / 2) * (envE.meanPTot / (1 - envE.tail) + S * binEF) :=
    mul_le_mul_of_nonneg_left hMeanPLe (div_nonneg (mul_nonneg (by positivity) hLwHiNN) (by norm_num))
  have hOkCommonOrig :
      (decide (1 ≤ iv.xLo) && decide (iv.xLo ≤ iv.xHi) && decide (2 * iv.xHi < 2 ^ D) &&
       decide (iv.xHi + 2 ^ 32 + (Mscan - 1) * lmaxHi + (2 * Mscan - 1) ≤ 2 ^ D) &&
       decide (((rTilt - 1 : ℕ) : ℚ) * xlw < 4096) && decide (wMinArg < 16) &&
       decide (iv.excIdx < excTabs.length) &&
       decide (0 ≤ (excTabs.getD iv.excIdx ⟨0, []⟩).thr) &&
       decide ((excTabs.getD iv.excIdx ⟨0, []⟩).thr < S) &&
       decide (0 ≤ (excTabs.getD iv.excIdx ⟨0, []⟩).thr / (1 - (excTabs.getD iv.excIdx ⟨0, []⟩).thr / S) - 1) &&
       decide (uLo * ((excTabs.getD iv.excIdx ⟨0, []⟩).thr / (1 - (excTabs.getD iv.excIdx ⟨0, []⟩).thr / S) - 1) < 16) &&
       (decide ((excTabs.getD iv.excIdx ⟨0, []⟩).thr / (1 - (excTabs.getD iv.excIdx ⟨0, []⟩).thr / S) - 1 ≤ 1) ||
         decide ((1 - uLo) * expUp (uLo * ((excTabs.getD iv.excIdx ⟨0, []⟩).thr / (1 - (excTabs.getD iv.excIdx ⟨0, []⟩).thr / S) - 1)) 14 64 ≤ 1)) &&
       decide (0 ≤ iv.bLo) &&
       (decide (iv.bLo ≤ (1 - uLo) * (1 - uLo)) ||
         (decide ((iv.xLo : ℚ) / (S - 1) < 16) && decide (iv.bLo * expUp ((iv.xLo : ℚ) / (S - 1)) 14 64 ≤ 1 - uLo))) &&
       decide (0 ≤ iv.bHi) &&
       (decide (iv.bHi ≤ (1 - 1 / S) * (1 - uHi) * (1 - uHi)) ||
         (decide ((iv.xHi : ℚ) / (S - 1) < 16) && decide (iv.bHi * expUp ((iv.xHi : ℚ) / (S - 1)) 14 64 ≤ (1 - 1 / S) * (1 - uHi)))) &&
       ((List.range envE.cells.length).all fun i =>
         decide (((excTabs.getD iv.excIdx ⟨0, []⟩).certs.getD i defChernoff).val < S - (excTabs.getD iv.excIdx ⟨0, []⟩).thr)) &&
       okExactN6 D H k a (excTabs.getD iv.excIdx ⟨0, []⟩).thr S exactN6) = true := by
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hxLo1, hxLoHi⟩, h2xHi⟩, hDenOk⟩, hTiltLt⟩, hWMinLt⟩, by omega⟩,
      by rwa [← hbStarEq]⟩, by rwa [← hbStarEq]⟩, by rwa [← hbStarEq]⟩, by rwa [← hbStarEq]⟩,
      by rwa [← hbStarEq]⟩, hbLoNN⟩, hbLoOrig⟩, hbHiNN⟩, hbHiOrig⟩, hAllHsOrig⟩, hOkN6Orig⟩
  cases hBell : iv.useBellman
  · simp only [hBell, Bool.not_false, ↓reduceIte] at hok
    have ⟨hokTot, hcaEq⟩ := ite_some_eq_some hok
    subst hcaEq
    have hGNewLe0 : (lwHi / 2) * ((envE.meanPTot / (1 - envE.tail) + S * binE0) * (1 + 0)) ≤
        (lwHi / 2) * ((envE.meanPTot / (1 - envE.tail) + S * binEF) * (1 + 0)) := by
      rw [add_zero, mul_one, mul_one]; exact mul_le_mul_of_nonneg_left hMeanPLe (by linarith only [hLwHiNN])
    have hTotOrig : (1 - iv.bLo) / (2 * uLo) +
        (((bLoUb * excCellsOrig + excRest) / (1 - envE.tail) + binE0) / (2 * uLo) +
          excN6Val D H b k a iv.xLo (excTabs.getD iv.excIdx ⟨0, []⟩).thr bLoUb uLo binE0 exactN6) +
        (lwHi / 2) * ((envE.meanPTot / (1 - envE.tail) + S * binE0) * (1 + 0)) ≤
        (1 - 1 / (2 : ℚ) ^ 40) * (1 + 1 / (iv.xHi : ℚ)) := by
      rw [← hbStarEq]
      rcases ite_decide_or hokTot with hlin | htight
      · exact le_trans (add_le_add (add_le_add le_rfl hExcRatLinLe) hGNewLe0) hlin
      · rw [decide_eq_true_eq] at htight
        exact le_trans (add_le_add (add_le_add le_rfl hExcRatTightLe) hGNewLe0) htight
    refine ⟨?_, hca1⟩
    unfold checkInterval; dsimp only; rw [hBell]
    simp only [Bool.not_false, ↓reduceIte]
    rw [Bool.and_eq_true]
    exact ⟨hOkCommonOrig, decide_eq_true hTotOrig⟩
  · simp only [hBell, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    have hGNewLe1 : (lwHi / 2) * ((envE.meanPTot / (1 - envE.tail) + S * binE0) * (1 + ((k + 1 : ℕ) : ℚ) * (iv.bHi / 1561))) ≤
        (lwHi / 2) * ((envE.meanPTot / (1 - envE.tail) + S * binEF) * (1 + ((k + 1 : ℕ) : ℚ) * (iv.bHi / 1561))) := by
      have hfac : (0 : ℚ) ≤ 1 + ((k + 1 : ℕ) : ℚ) * (iv.bHi / 1561) := by
        have h1 : 0 ≤ ((k + 1 : ℕ) : ℚ) * (iv.bHi / 1561) := mul_nonneg (Nat.cast_nonneg _) (div_nonneg hbHiNN (by norm_num))
        linarith only [h1]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hMeanPLe hfac) (by linarith only [hLwHiNN])
    have hbStarEq' : bs0 = (excTabs.getD iv.excIdx ⟨0, []⟩).thr := hbStarEq
    dsimp only [sb0] at hExcRatLinLe hExcRatTightLe hok
    rw [hbStarEq'] at hExcRatLinLe hExcRatTightLe hok
    exact checkIntervalFast2Bellman_sound hrSorted hpDnn hcovNN htailE htailD
      hdcLen hcellPE hcellPD hnearZip hp1Zip hcovInfo hwf hdcZip
      hBell h2xHi hxLoHi hbinELe hbinDLe huLoPos hWMinLoLe hWMinLoPos
      hExcRatLinLe hExcRatTightLe hMeanPLe hGNewLe1 hPrice2Le hOkCommonOrig hca1 hok

private theorem checkIntervalFast2Step_sound {D v H b k a N : ℕ}
    {envE envD : PoisEnvCert} {exactN6 : Option ExactN6Cert}
    {excTabs nearTabs p1Tabs : List HingeTableCert}
    {deltaCands : List DeltaCandCert} {aux : UnifiedFastAux}
    {iv : IntervalCert} {ca ca' : IvCache}
    (hH : D - H ≤ a * k) (hk4 : 4 ≤ k)
    (haux : checkFastAux D H b k a envE envD excTabs nearTabs p1Tabs deltaCands aux = true)
    (hrSorted : rGridSorted aux.rGrid = true)
    (hpDnn : envD.cellPLo.all (fun p => decide (0 ≤ p)) = true)
    (hcovNN : aux.covInfo.all (fun (p, m, v) => decide (0 ≤ p) && decide (0 ≤ m) && decide (0 ≤ m * m + v)) = true)
    (htailE : 0 < 1 - envE.tail) (htailD : 0 < 1 - envD.tail)
    (hn6nn : ExactN6NN exactN6)
    (hca : IvCacheValid D H k a envE envD exactN6 aux ca)
    (hok : checkIntervalFast2Step D v H b k N (mkPrecomp0 D H k a) envE envD exactN6 aux
      ((2 ^ D : ℕ) : ℚ) (2 ^ D) (scanMb H b) aux.rGrid.length
      ((2 : ℚ) - (1 : ℚ) / (2 : ℚ) ^ (H - b))
      (aux.rGrid.map fun r => (r.num.toNat, r.den))
      (envE.cellP.map fun p => (p.num.toNat * S64 + p.den - 1) / p.den)
      (envD.cellPLo.map fun p => (p.num.toNat * S64) / p.den)
      (mkCovTriples aux.covInfo)
      (((sumCovTriples (mkCovTriples aux.covInfo)).1 : ℚ) / (S128 : ℚ))
      (((sumCovTriples (mkCovTriples aux.covInfo)).2 : ℚ) / (S128 : ℚ))
      (1 - envE.tail) (1 - envD.tail) iv ca = some ca') :
    checkInterval D v H b k a N envE envD exactN6 excTabs nearTabs p1Tabs deltaCands iv = true ∧
    IvCacheValid D H k a envE envD exactN6 aux ca' := by
  have hSeq : ((2 ^ D : ℕ) : ℚ) = (2 : ℚ) ^ D := by push_cast; rfl
  unfold checkIntervalFast2Step at hok
  dsimp only at hok
  rw [hSeq] at hok
  have ⟨hTiltOk, hok⟩ := ite_not_none_eq_some hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hTiltOk
  rcases hTiltOk with ⟨hTiltNN, hTiltLt⟩
  set S : ℚ := (2 : ℚ) ^ D
  set uLo : ℚ := (iv.xLo : ℚ) / S
  set Mscan := scanMb H b
  set lmaxHi := lmaxB H b iv.xHi
  set denHi : ℚ := S - ((iv.xHi + 2 ^ 32 + (Mscan - 1) * lmaxHi : ℕ) : ℚ)
  set lwHi : ℚ := (2 * (Mscan : ℚ) - 1) / ((Mscan : ℚ) * denHi)
  set xlw := (iv.xHi : ℚ) * lwHi
  set rTilt : ℕ := binTilt D iv.xHi
  set rTiltArg := ((rTilt - 1 : ℕ) : ℚ) * xlw
  have hTiltExpLe : expUp rTiltArg 12 64 ≤ (expUpN S64 S64m1 rTiltArg.num.toNat rTiltArg.den 12 : ℚ) / (S64 : ℚ) := by
    have hlt : rTiltArg.num.toNat < rTiltArg.den * 2 ^ 12 := by
      have hd : (0 : ℚ) < (rTiltArg.den : ℚ) := by exact_mod_cast rTiltArg.den_pos
      have h1 : (rTiltArg.num.toNat : ℚ) / (rTiltArg.den : ℚ) < 4096 := by rwa [rat_nonneg_eq_div hTiltNN]
      rw [div_lt_iff₀ hd] at h1
      have h2 : (rTiltArg.num.toNat : ℚ) < ((rTiltArg.den * 2 ^ 12 : ℕ) : ℚ) := by push_cast; linarith only [h1, hd]
      exact_mod_cast h2
    have h := expUp_le_expUpN 64 rTiltArg.den_pos (le_of_eq (rat_nonneg_eq_div hTiltNN).symm) hlt
    rwa [← S64m1_eq, ← S64_eq, ← S64_cast] at h
  have hbinELe := div_le_div_of_nonneg_right hTiltExpLe (by positivity : (0 : ℚ) ≤ (rTilt : ℚ) ^ (envE.kMax + 1))
  have hbinDLe := div_le_div_of_nonneg_right hTiltExpLe (by positivity : (0 : ℚ) ≤ (rTilt : ℚ) ^ (envD.kMax + 1))
  have ⟨heT1, heT2, heT3, heT4, heT5, heT6, heT7, heT8, hca1⟩ :=
    fetchExcCache_spec (excIdx := iv.excIdx) hca
  have hExpLoU : ((expLowNat S64 iv.xLo (2 ^ D) 16 : ℕ) : ℚ) / (S64 : ℚ) = expLow uLo 16 64 := by
    have huNN : 0 ≤ uLo := by unfold uLo; positivity
    have h := expLow_eq_expLowNat 64 huNN 16
    rw [← S64_eq, ← S64_cast] at h
    have huEq : (iv.xLo : ℚ) / ((2 ^ D : ℕ) : ℚ) = uLo := by simp only [uLo, S]; push_cast; rfl
    have h2 := expLowNat_eq_of_div_eq S64 (p₂ := uLo.num.toNat) (q₂ := uLo.den)
      (by positivity : 0 < 2 ^ D) uLo.den_pos (by rw [huEq, rat_nonneg_eq_div huNN]) 16
    rw [h2]; exact h.symm
  have hbLoUbEq : (1 - uLo) * (S64 : ℚ) / ((expLowNat S64 iv.xLo (2 ^ D) 16 : ℕ) : ℚ) =
      (1 - uLo) / expLow uLo 16 64 := by
    rw [← hExpLoU]; field_simp
  rw [heT1, heT2, heT3, heT4, heT5, heT6, heT7, heT8, hbLoUbEq] at hok
  exact checkIntervalFast2Body_sound hH hk4 haux hrSorted hpDnn hcovNN htailE htailD hn6nn
    hTiltLt hbinELe hbinDLe hca1 hok

private theorem checkIntervalsFast2Go_sound {D v H b k a N : ℕ}
    {envE envD : PoisEnvCert} {exactN6 : Option ExactN6Cert}
    {excTabs nearTabs p1Tabs : List HingeTableCert}
    {deltaCands : List DeltaCandCert} {aux : UnifiedFastAux}
    (hH : D - H ≤ a * k) (hk4 : 4 ≤ k)
    (haux : checkFastAux D H b k a envE envD excTabs nearTabs p1Tabs deltaCands aux = true)
    (hrSorted : rGridSorted aux.rGrid = true)
    (hpDnn : envD.cellPLo.all (fun p => decide (0 ≤ p)) = true)
    (hcovNN : aux.covInfo.all (fun (p, m, v) => decide (0 ≤ p) && decide (0 ≤ m) && decide (0 ≤ m * m + v)) = true)
    (htailE : 0 < 1 - envE.tail) (htailD : 0 < 1 - envD.tail)
    (hn6nn : ExactN6NN exactN6) :
    ∀ (ivs : List IntervalCert) (ca : IvCache),
      IvCacheValid D H k a envE envD exactN6 aux ca →
      checkIntervalsFast2Go D v H b k N (mkPrecomp0 D H k a) envE envD exactN6 aux
        ((2 ^ D : ℕ) : ℚ) (2 ^ D) (scanMb H b) aux.rGrid.length
        ((2 : ℚ) - (1 : ℚ) / (2 : ℚ) ^ (H - b))
        (aux.rGrid.map fun r => (r.num.toNat, r.den))
        (envE.cellP.map fun p => (p.num.toNat * S64 + p.den - 1) / p.den)
        (envD.cellPLo.map fun p => (p.num.toNat * S64) / p.den)
        (mkCovTriples aux.covInfo)
        (((sumCovTriples (mkCovTriples aux.covInfo)).1 : ℚ) / (S128 : ℚ))
        (((sumCovTriples (mkCovTriples aux.covInfo)).2 : ℚ) / (S128 : ℚ))
        (1 - envE.tail) (1 - envD.tail) ivs ca = true →
      ivs.all (checkInterval D v H b k a N envE envD exactN6 excTabs nearTabs p1Tabs deltaCands) = true
  | [], _, _, _ => rfl
  | iv :: rest, ca, hca, hok => by
      unfold checkIntervalsFast2Go at hok
      cases hs : checkIntervalFast2Step D v H b k N (mkPrecomp0 D H k a) envE envD exactN6 aux
          ((2 ^ D : ℕ) : ℚ) (2 ^ D) (scanMb H b) aux.rGrid.length
          ((2 : ℚ) - (1 : ℚ) / (2 : ℚ) ^ (H - b))
          (aux.rGrid.map fun r => (r.num.toNat, r.den))
          (envE.cellP.map fun p => (p.num.toNat * S64 + p.den - 1) / p.den)
          (envD.cellPLo.map fun p => (p.num.toNat * S64) / p.den)
          (mkCovTriples aux.covInfo)
          (((sumCovTriples (mkCovTriples aux.covInfo)).1 : ℚ) / (S128 : ℚ))
          (((sumCovTriples (mkCovTriples aux.covInfo)).2 : ℚ) / (S128 : ℚ))
          (1 - envE.tail) (1 - envD.tail) iv ca with
      | none => rw [hs] at hok; simp at hok
      | some ca' =>
          simp only [hs] at hok
          have ⟨hiv, hca'⟩ := checkIntervalFast2Step_sound hH hk4 haux hrSorted hpDnn hcovNN htailE htailD hn6nn hca hs
          have hrest := checkIntervalsFast2Go_sound hH hk4 haux hrSorted hpDnn hcovNN htailE htailD hn6nn rest ca' hca' hok
          simp only [List.all_cons, Bool.and_eq_true]
          exact ⟨hiv, hrest⟩

theorem exactN6_nn {exactN6 : Option ExactN6Cert}
    (h : (match exactN6 with
      | none => true
      | some n6 => decide (0 ≤ n6.meanRest) && decide (0 ≤ n6.pBin6) && decide (0 ≤ n6.pBin7)) = true) :
    ExactN6NN exactN6 := by
  cases exactN6 with
  | none => trivial
  | some n6 =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1, h.1.2, h.2⟩

theorem intervals_of_fast2 {D v H b k a N : ℕ} {p0 : Precomp0}
    {envE envD : PoisEnvCert} {exactN6 : Option ExactN6Cert}
    {excTabs nearTabs p1Tabs : List HingeTableCert}
    {deltaCands : List DeltaCandCert} {aux : UnifiedFastAux} {ivs : List IntervalCert}
    (hH : D - H ≤ a * k) (hk4 : 4 ≤ k) (hp0 : p0 = mkPrecomp0 D H k a)
    (haux : checkFastAux D H b k a envE envD excTabs nearTabs p1Tabs deltaCands aux = true)
    (hok : checkIntervalsFast2 D v H b k a N p0 envE envD exactN6 aux ivs = true) :
    ivs.all (checkInterval D v H b k a N envE envD exactN6 excTabs nearTabs p1Tabs deltaCands) = true := by
  subst hp0
  unfold checkIntervalsFast2 at hok
  dsimp only at hok
  have ⟨hhdr, hok⟩ := ite_not_false_bool hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hhdr
  rcases hhdr with ⟨⟨⟨⟨⟨hrSorted, hpDnn⟩, hcovNN⟩, htailE⟩, htailD⟩, hn6⟩
  have hca0 : IvCacheValid D H k a envE envD exactN6 aux
      ⟨false, [], 0, [], false, 0, 0, 0, 1, [], false, 0, 0, 0⟩ :=
    ⟨fun h => by simp at h, fun h => by simp at h⟩
  exact checkIntervalsFast2Go_sound hH hk4 haux hrSorted hpDnn hcovNN htailE htailD (exactN6_nn hn6) ivs _ hca0 hok

end leanSphincs.Security.Unified
