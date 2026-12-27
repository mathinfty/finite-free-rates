import SharpOptimality

/-! # Three nonzero roots and sharp upper envelopes -/

/-! ## RefinedGram -/
section
/-! A leading two-by-two block of the cofactor Gram matrix, indexed
from the bottom of a polynomial divisible by X^(m+1). -/
noncomputable section
open Finset Polynomial FiniteFree
open scoped BigOperators
namespace HHS.RefinedPeak
variable {n m : ℕ}


open HHS.PeakRegular

def probe (m : ℕ) (z p : ℝ) : Obs :=
  z • lcoeff ℝ m - p • lcoeff ℝ (m+1)

@[simp] lemma probe_apply (m : ℕ) (z p : ℝ) (P : ℝ[X]) :
    probe m z p P = z * P.coeff m - p * P.coeff (m+1) := by
  simp [probe]

lemma bottom (a b : Vec n) (h : ∀ k ≤ m, (full a b).coeff k = 0) (k : ℕ) :
    gram a b k m = (full a b).coeff (k+1) * ((full a b).coeff (m+1) * ((m:ℝ)+1)) := by
  induction m generalizing k with
  | zero =>
    rw [gram_zero, h 0 le_rfl, zero_mul, sub_zero, cell_sum]
  | succ m ih =>
    rw [gram_next, ih (fun k hk ↦ h k (by omega)), h (m+1) le_rfl, cell_sum]
    ring

lemma next_gram (a b : Vec n) (h : ∀ k ≤ m, (full a b).coeff k = 0) :
    gram a b (m+1) (m+1) =
      ((m:ℝ)+2)*((full a b).coeff (m+2))^2 -
      2*(full a b).coeff (m+1)*(full a b).coeff (m+3) := by
  rw [gram_next, bottom a b h, cell_sum,cell_sum]
  push_cast
  ring

lemma gram_len (a b : Vec n) (h : ∀ k ≤ m, (full a b).coeff k = 0) (z p : ℝ) :
    let l := (full a b).coeff (m+1)
    let u := (full a b).coeff (m+2)
    let v := (full a b).coeff (m+3)
    let M := (m:ℝ)
    len0 (obsOut a b (probe m z p)) =
      z^2 * ((M+1)*l^2) - 2*z*p*((M+1)*u*l) + p^2*((M+2)*u^2 - 2*l*v) -
        (z*((M+1)*l) - p*((M+2)*u))^2/n := by
  intro l u v M
  have he : sq (obsOut a b (probe m z p)) =
      z^2 * gram a b m m - 2*z*p * gram a b (m+1) m + p^2 * gram a b (m+1) (m+1) := by
    unfold sq gram
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [obsOut, probe_apply]
    unfold cell
    ring
  rw [len0, PeakTest.balance_sq, he, bottom a b h, bottom a b h, next_gram a b h,
    sum_obsOut, probe_apply, coeff_derivative, coeff_derivative]
  unfold M l u v
  push_cast
  ring

end HHS.RefinedPeak
end
end

/-! ## RefinedTest -/
section
/-!
  The optimized two-coefficient test. In fact this lemma accepts arbitrary
  linear observations and arbitrary multiplicities. All limits are of
  quadratic forms. No choice of a Jacobian at a collision is necessary.
-/

noncomputable section
open Finset FiniteFree
open scoped BigOperators
namespace HHS.RefinedPeak

variable {n : ℕ}

def slope (a b : Vec n) (φ : Obs) := Fintype.balance (obsSlope a b φ)

def projected (a b : Vec n) (φ : Obs) :=
  (len0 a + len0 b) * (sq (slope a b φ) + sq (slope b a φ)) -
    (dot a (slope a b φ) + dot b (slope b a φ)) ^ 2

lemma balance_right (x y : Vec n) (hx : Centered x) :
    dot x (Fintype.balance y) = dot x y := by
  rw [Bridge.dot_symm, PeakTest.balance_pair _ _ hx, Bridge.dot_symm]

lemma out_len (a b : Vec n) (φ : Obs) :
    len0 (obsOut a b φ) =
      dualLoss a b φ + sq (slope a b φ) + sq (slope b a φ) := by
  unfold len0 dualLoss slope
  rw [PeakTest.balance_sq, PeakTest.balance_sq, PeakTest.balance_sq, sum_obsOut,
    sum_obsSlope, sum_obsSlope, full_swap a b]
  ring

lemma out_len_cont (φ : Obs) : Continuous fun z : Vec n × Vec n ↦ len0 (obsOut z.1 z.2 φ) := by
  simp_rw [out_len]
  have h0 : Continuous fun z : Vec n × Vec n ↦ obsSlope z.1 z.2 φ :=
    continuous_pi fun i ↦ PeakRegular.slope_cont φ i
  have h : Continuous fun z : Vec n × Vec n ↦ sq (slope z.1 z.2 φ) :=
    PeakRegular.len_cont.comp h0
  have hr := h.comp continuous_swap
  dsimp only [Function.comp_def, Prod.swap] at hr
  exact ((PeakRegular.loss_cont φ).add h).add hr

lemma simple {k : ℝ} (hn : 3 ≤ n) (hc : IsStabilityConstant n k)
    {a b u v : Vec n} (ha : Function.Injective a) (hb : Function.Injective b)
    (hu : Centered u) (hv : Centered v) (φ : Obs) :
    k * (4 * len0 a * len0 b) * ((len0 a + len0 b) * (sq u + sq v) -
      (dot a u + dot b v)^2) ≤ (len0 a + len0 b)^3 *
        (len0 (obsOut a b φ) + sq u + sq v -
          2 * (dot u (obsSlope a b φ) + dot v (obsSlope b a φ))) := by
  have hmem : (u, v) ∈ separatelyCentered n := mem_separatelyCentered.2 ⟨hu,hv⟩
  have h := hc a b ha hb u v hmem
  have hμ : (𝔼 i, u i) = 0 := by rw [Fintype.expect_eq_sum_div_card, hu, zero_div]
  rw [← Bridge.variance_ratio hn, sqDistSplitLocus_eq hmem, defect, hμ,
    mul_zero, zero_mul, add_zero] at h
  change k * (4 * len0 a * len0 b / (len0 a + len0 b)^2) *
      (sq u + sq v - (dot (Fintype.balance a) u + dot (Fintype.balance b) v)^2 /
      (len0 a + len0 b)) ≤ sq u + sq v - sq (jacobian a b (u,v)) at h
  rw [PeakTest.balance_pair _ _ hu, PeakTest.balance_pair _ _ hv] at h
  have ho := simpleRooted_conv_of_injective_left ha b
  have hw : Centered (jacobian a b (u, v)) := by
    unfold Centered
    rw [sum_jacobian ho, hu, hv, add_zero]
  have hs := Bridge.sq_nonneg_vec (Fintype.balance (obsOut a b φ) - jacobian a b (u,v))
  rw [PeakTest.sub_sq, PeakTest.balance_pair _ _ hw, PeakTest.pair ho] at hs
  have hA : 0 < len0 a := sum_sq_balance_pos ha (by omega)
  have hB : 0 < len0 b := sum_sq_balance_pos hb (by omega)
  have hH := add_pos hA hB
  have ht : k * (4 * len0 a * len0 b / (len0 a + len0 b)^2) *
      (sq u + sq v - (dot a u + dot b v)^2 / (len0 a + len0 b)) ≤
      len0 (obsOut a b φ) + sq u + sq v -
        2 * (dot u (obsSlope a b φ) + dot v (obsSlope b a φ)) := by
    refine h.trans ?_
    unfold len0
    linarith only [hs]
  field_simp at ht
  linarith only [ht]

lemma arbitrary {k : ℝ} (hn : 3 ≤ n) (hc : IsStabilityConstant n k)
    (a b : Vec n) {u v : Vec n} (hu : Centered u) (hv : Centered v) (φ : Obs) :
    k * (4 * len0 a * len0 b) * ((len0 a + len0 b) * (sq u + sq v) -
      (dot a u + dot b v)^2) ≤ (len0 a + len0 b)^3 *
        (len0 (obsOut a b φ) + sq u + sq v -
          2 * (dot u (obsSlope a b φ) + dot v (obsSlope b a φ))) := by
  let F := fun z : Vec n × Vec n ↦
    k * (4 * len0 z.1 * len0 z.2) * ((len0 z.1 + len0 z.2) * (sq u + sq v) -
      (dot z.1 u + dot z.2 v)^2)
  let G := fun z : Vec n × Vec n ↦
    (len0 z.1 + len0 z.2)^3 * (len0 (obsOut z.1 z.2 φ) + sq u + sq v -
      2 * (dot u (obsSlope z.1 z.2 φ) + dot v (obsSlope z.2 z.1 φ)))
  have hl : Continuous fun z : Vec n × Vec n ↦ len0 z.1 :=
    PeakRegular.len_cont.comp continuous_fst
  have hr : Continuous fun z : Vec n × Vec n ↦ len0 z.2 :=
    PeakRegular.len_cont.comp continuous_snd
  have hd (x : Vec n) : Continuous fun y : Vec n ↦ dot y x :=
    continuous_finsetSum _ fun i _ ↦ (continuous_apply i).mul continuous_const
  have hs (x : Vec n) : Continuous fun z : Vec n × Vec n ↦ dot x (obsSlope z.1 z.2 φ) :=
    continuous_finsetSum _ fun i _ ↦ continuous_const.mul (PeakRegular.slope_cont φ i)
  have hf : Continuous F := by
    unfold F
    apply Continuous.mul
    · exact continuous_const.mul ((continuous_const.mul hl).mul hr)
    refine ((hl.add hr).mul continuous_const).sub ?_
    exact (((hd u).comp continuous_fst).add ((hd v).comp continuous_snd)).pow 2
  have hg : Continuous G := by
    unfold G
    refine ((hl.add hr).pow 3).mul ?_
    refine (((out_len_cont φ).add continuous_const).add continuous_const).sub ?_
    apply Continuous.mul continuous_const
    have hx := (hs v).comp continuous_swap
    dsimp only [Function.comp_def, Prod.swap] at hx
    exact (hs u).add hx
  exact PeakRegular.extend hf hg (fun _ _ ha hb ↦ simple hn hc ha hb hu hv φ) a b

def adjust (a u : Vec n) (t e : ℝ) := t • u - e • Fintype.balance a

lemma adjust_centered (a : Vec n) {u : Vec n} (hu : Centered u) (t e : ℝ) :
    Centered (adjust a u t e) := by
  unfold Centered at hu ⊢
  simp only [adjust, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sum_sub_distrib, ← mul_sum,
    hu, Fintype.sum_balance, mul_zero, sub_zero]

lemma adjust_dot (a u y : Vec n) (t e : ℝ) (hy : Centered y) :
    dot (adjust a u t e) y = t * dot u y - e * dot a y := by
  rw [adjust, Bridge.shift_dot, PeakTest.balance_pair _ _ hy]
  simp only [dot, Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc]

lemma adjust_base (a : Vec n) {u : Vec n} (t e : ℝ) (hu : Centered u) :
    dot a (adjust a u t e) = t * dot a u - e * len0 a := by
  rw [← PeakTest.balance_pair a _ (adjust_centered a hu t e), Bridge.dot_symm,
    adjust_dot _ _ _ _ _ (Fintype.sum_balance _), balance_right _ _ hu,
    Bridge.dot_symm u a, Bridge.dot_symm a (Fintype.balance a), PeakTest.balance_self, len0]

lemma adjust_sq (a : Vec n) {u : Vec n} (t e : ℝ) (hu : Centered u) :
    sq (adjust a u t e) = t^2 * sq u - 2*t*e*dot a u + e^2 * len0 a := by
  have hm : sq (t • u) = t^2 * sq u := by
    simp only [sq, Pi.smul_apply, smul_eq_mul, mul_pow, mul_sum]
  have hd : dot (Fintype.balance a) (t • u) = t * dot a u := by
    rw [← PeakTest.balance_pair a u hu]
    simp only [dot, Pi.smul_apply, smul_eq_mul, mul_sum, mul_left_comm t]
  rw [adjust, Bridge.shift_sq, hm, hd, len0]
  ring

lemma scale {k : ℝ} (hn : 3 ≤ n) (hc : IsStabilityConstant n k)
    (a b : Vec n) (φ : Obs) (hH : 0 < len0 a + len0 b) (t : ℝ) :
    k * (4 * len0 a * len0 b) * (t^2 * projected a b φ) ≤ (len0 a + len0 b)^2 *
      ((len0 a + len0 b) * dualLoss a b φ + (t-1)^2 * projected a b φ) := by
  let u := slope a b φ
  let v := slope b a φ
  let e := (t-1) * (dot a u + dot b v) / (len0 a + len0 b)
  have he : e * (len0 a + len0 b) = (t-1) * (dot a u + dot b v) := div_mul_cancel₀ _ hH.ne'
  have hu : Centered u := Fintype.sum_balance _
  have hv : Centered v := Fintype.sum_balance _
  have ha := adjust_centered a hu t e
  have hb := adjust_centered b hv t e
  have h := arbitrary hn hc a b ha hb φ
  rw [← balance_right _ _ ha, ← balance_right _ _ hb, out_len] at h
  change k * (4 * len0 a * len0 b) * ((len0 a + len0 b) *
      (sq (adjust a u t e) + sq (adjust b v t e)) -
      (dot a (adjust a u t e) + dot b (adjust b v t e))^2) ≤ (len0 a + len0 b)^3 *
       (dualLoss a b φ + sq u + sq v + sq (adjust a u t e) + sq (adjust b v t e) -
         2 * (dot (adjust a u t e) u + dot (adjust b v t e) v)) at h
  rw [adjust_sq a t e hu, adjust_sq b t e hv, adjust_base a t e hu, adjust_base b t e hv,
    adjust_dot _ _ _ _ _ hu, adjust_dot _ _ _ _ _ hv, Bridge.dot_self, Bridge.dot_self] at h
  change k * (4 * len0 a * len0 b) *
      (t^2 * ((len0 a + len0 b)*(sq u + sq v) - (dot a u + dot b v)^2)) ≤
      (len0 a + len0 b)^2 * ((len0 a + len0 b) * dualLoss a b φ +
       (t-1)^2 * ((len0 a + len0 b)*(sq u + sq v) - (dot a u + dot b v)^2))
  have hz : ((len0 a + len0 b) * e - (t-1) * (dot a u + dot b v))^2 = 0 := by
    rw [mul_comm (len0 a + len0 b) e, he, sub_self, zero_pow (by decide : 2 ≠ 0)]
  linear_combination h + (len0 a + len0 b)^2 * hz

lemma finish {K H N D : ℝ} (hH : 0 < H) (hN : 0 < N)
    (h : ∀ t : ℝ, K * (t^2 * N) ≤ H^2 * (H * D + (t-1)^2 * N)) :
    K * (N + H * D) ≤ H^3 * D := by
  have hp : 0 < H^2-K := by
    by_contra! hx
    let t := 1 + H*D/(2*N)
    have hr : 2*t*N = 2*N + H*D := by unfold t; field_simp
    have hlt : 0 < H^2*N := by positivity
    apply hlt.not_ge
    have hh := mul_nonpos_of_nonpos_of_nonneg hx (show 0 ≤ t^2*N by positivity)
    linear_combination h t + hh - H^2 * hr
  have ht := h (H^2/(H^2-K))
  field_simp at ht
  apply le_of_mul_le_mul_right _ hp
  linear_combination ht

/-- The projected norm is scaled by the sum of the input squared norms.
    The test is valid at all multiplicities. -/
theorem optimized {k : ℝ} (hn : 3 ≤ n) (hc : IsStabilityConstant n k)
    (a b : Vec n) (φ : Obs) (hH : 0 < len0 a + len0 b)
    (hN : 0 < projected a b φ) :
    k * (4 * len0 a * len0 b) * (projected a b φ + (len0 a + len0 b) * dualLoss a b φ) ≤
      (len0 a + len0 b)^3 * dualLoss a b φ :=
  finish hH hN (scale hn hc a b φ hH)

end HHS.RefinedPeak
end
end

/-! ## RefinedPoly -/
section
/-! Convolution by the one-outlier configuration and coefficients
of polynomials with at most two marked coordinates. -/
noncomputable section
open Finset Polynomial FiniteFree
open scoped BigOperators
namespace HHS.RefinedPeak
variable {n m : ℕ}


open PeakContrastAux

lemma one_conv (m : ℕ) (q : ℝ[X]) (h : q.natDegree ≤ m+4) :
    q ⊞[m+4] rootPoly (spike m 1 0) = q - normDeriv (m+4) q := by
  have h' : (normDeriv (m+4) q).natDegree ≤ m+3 :=
    (natDegree_normDeriv_le _ _).trans (by omega)
  have hb : rootPoly (spike m 1 0) = X^(m+4) - X^(m+3) := by
    rw [spike_poly, map_one, map_zero, sub_zero, ← pow_succ', sub_mul, one_mul, ← pow_succ']
  rw [conv_comm, hb, conv_sub_left, X_pow_conv h,
    conv_succ (natDegree_X_pow_le (m+3)), X_pow_conv h']

lemma base_low (m : ℕ) (x y : ℝ) (i : ℕ) (hi : i < m+2) :
    (rootPoly (spike m x y)).coeff i = 0 := by
  rw [spike_poly, ← mul_assoc, coeff_mul_X_pow', ite_eq_right (by omega)]

lemma base_middle (m : ℕ) (x y : ℝ) :
    (rootPoly (spike m x y)).coeff (m+2) = x*y := by
  have h := two_mul_coeff_rootPoly (spike m x y)
  rw [spike_sum, spike_sq] at h
  linarith only [h]

lemma base_high (m : ℕ) (x y : ℝ) :
    (rootPoly (spike m x y)).coeff (m+3) = -(x+y) := by
  rw [coeff_rootPoly_succ, spike_sum]

lemma full_spikes (m : ℕ) (x y : ℝ) :
    full (spike m x y) (spike m 1 0) =
      rootPoly (spike m x y) - normDeriv (m+4) (rootPoly (spike m x y)) :=
  one_conv _ _ (natDegree_rootPoly _).le

lemma cubic_low (m : ℕ) (x y : ℝ) :
    ∀ i ≤ m, (full (spike m x y) (spike m 1 0)).coeff i = 0 := by
  intro i hi
  rw [full_spikes, coeff_sub, coeff_normDeriv, base_low m x y i (by omega),
    base_low m x y (i+1) (by omega), zero_mul, mul_zero, sub_zero]

def ratio (m : ℕ) : ℝ := (((m+4:ℕ):ℝ))⁻¹

lemma ratio_eq (m : ℕ) : ratio m = ((m:ℝ)+4)⁻¹ := by simp [ratio]

lemma cubic_1 (m : ℕ) (x y : ℝ) :
    (full (spike m x y) (spike m 1 0)).coeff (m+1) =
       -(1 - 2*ratio m) * (x*y) := by
  rw [full_spikes, coeff_sub, coeff_normDeriv, base_low m x y (m+1) (by omega),
    base_middle, ratio_eq]
  push_cast
  field_simp
  ring

lemma cubic_2 (m : ℕ) (x y : ℝ) :
    (full (spike m x y) (spike m 1 0)).coeff (m+2) =
       x*y + (1-ratio m)*(x+y) := by
  rw [full_spikes,coeff_sub,coeff_normDeriv, base_middle, base_high,ratio_eq]
  push_cast
  field_simp
  ring

lemma cubic_3 (m : ℕ) (x y : ℝ) :
    (full (spike m x y) (spike m 1 0)).coeff (m+3) = -(1+x+y) := by
  rw [full_spikes,coeff_sub,coeff_normDeriv,base_high,coeff_rootPoly_self]
  push_cast
  field_simp
  ring

end HHS.RefinedPeak
end
end

/-! ## RefinedSlopes -/
section
/-! Exact slopes of the tilted probe at the two marked inputs. -/
noncomputable section
open Finset Polynomial FiniteFree
open scoped BigOperators
namespace HHS.RefinedPeak
variable {n m : ℕ}

open PeakContrastAux

def truncQ (m : ℕ) (x y : ℝ) : ℝ[X] := (X - C x) * (X - C y) * X^(m+1)

lemma omit_zero (m : ℕ) (x y : ℝ) :
    omitRoot (spike m x y) 0 = truncQ m 0 y := by
  apply mul_left_cancel₀ (X_sub_C_ne_zero (spike m x y 0))
  rw [factor_at, spike_poly, truncQ, map_zero, sub_zero]
  change _ = (X-C x) * _
  rw [mul_comm X (X-C y), mul_assoc (X-C y), ← pow_succ']

lemma omit_one (m : ℕ) (x y : ℝ) :
    omitRoot (spike m x y) 1 = truncQ m x 0 := by
  apply mul_left_cancel₀ (X_sub_C_ne_zero (spike m x y 1))
  rw [factor_at, spike_poly, truncQ, map_zero, sub_zero]
  change _ = (X-C y) * _
  rw [mul_assoc (X-C x) X, ← pow_succ', mul_left_comm (X-C y)]

lemma omit_rest (m : ℕ) (x y : ℝ) (i : Fin (m+2)) :
    omitRoot (spike m x y) i.succ.succ = truncQ m x y := by
  apply mul_left_cancel₀ (X_sub_C_ne_zero (spike m x y i.succ.succ))
  rw [factor_at, spike_poly, truncQ]
  have he : spike m x y i.succ.succ = 0 := by simp [spike]
  rw [he,map_zero, sub_zero,mul_left_comm X,← pow_succ',mul_assoc]

lemma short_value (m : ℕ) (z p x y : ℝ) :
    probe m z p (truncQ m x y - normDeriv (m+4) (truncQ m x y)) =
      -z * (1-3*ratio m) * (x*y) - p * (x*y + (1-2*ratio m)*(x+y)) := by
  have h0 : (truncQ m x y).coeff m = 0 := by
    rw [truncQ, coeff_mul_X_pow', ite_eq_right (by omega)]
  have h1 : (truncQ m x y).coeff (m+1) = x*y := by
    simp [truncQ, coeff_mul_X_pow']
  have h2 : (truncQ m x y).coeff (m+2) = -(x+y) := by
    have h := coeff_mul_X_pow ((X-C x)*(X-C y)) (m+1) 1
    rw [show 1+(m+1)=m+2 by omega] at h
    rw [truncQ,h, sub_mul,coeff_sub,coeff_X_mul,coeff_C_mul]
    simp
    ring
  simp only [probe_apply, coeff_sub, coeff_normDeriv, h0,h1,h2,ratio_eq]
  push_cast
  field_simp
  ring

lemma obs_at (m : ℕ) (x y z p s t : ℝ) (i : Fin (m+4))
    (hi : omitRoot (spike m x y) i = truncQ m s t) :
    obsSlope (spike m x y) (spike m 1 0) (probe m z p) i =
      -z * (1-3*ratio m) * (s*t) - p * (s*t + (1-2*ratio m)*(s+t)) := by
  rw [obsSlope, slopeP, one_conv _ _ ((nat_omit _ _).trans (by omega)), hi, short_value]

lemma balance_shift (hn : 0 < n) (f g : Vec n) (p t : ℝ)
    (he : ∀ i, f i = p * g i + t) :
    Fintype.balance f = p • Fintype.balance g := by
  funext i
  simp only [Pi.smul_apply, Fintype.balance_apply, he, smul_eq_mul, Fintype.expect_eq_sum_div_card,
    Fintype.card_fin, sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  field_simp
  ring

lemma left_slope (m : ℕ) (x y z : ℝ) :
    let Y := x*y + (1-3*ratio m)*z
    let c := 1-2*ratio m
    slope (spike m x y) (spike m 1 0) (probe m z (x*y)) =
      (x*y) • Fintype.balance (spike m (Y+c*x) (Y+c*y)) := by
  intro Y c
  apply balance_shift (by omega) _ _ _ (-(x*y)*(Y+c*(x+y)))
  intro i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · rw [obs_at _ _ _ _ _ _ _ _ (omit_zero m x y)]
    simp only [spike, Fin.cons_zero]
    ring
  · refine Fin.cases ?_ (fun k ↦ ?_) j
    · change obsSlope _ _ _ 1 = _
      rw [obs_at _ _ _ _ _ _ _ _ (omit_one m x y)]
      simp only [spike, Fin.cons_zero, Fin.cons_succ]
      ring
    · rw [obs_at _ _ _ _ _ _ _ _ (omit_rest m x y k)]
      simp only [spike, Fin.cons_succ]
      unfold Y c
      ring

lemma ratio_lt (m : ℕ) : ratio m < 1 := by
  rw [ratio_eq]
  exact inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])

lemma p_twice (m : ℕ) (x y z : ℝ) :
    probe m z (x*y) (X ^ (m+2) ⊞[m+4] rootPoly (spike m x y)) =
      x*y * ((1-2*ratio m)*((1-3*ratio m)*z/(1-ratio m)+(x+y))) := by
  rw [twice,probe_apply]
  simp only [coeff_normDeriv, base_middle, base_high]
  have he : 1 - ratio m = ((m:ℝ)+3)/((m:ℝ)+4) := by
    rw [ratio_eq]
    field_simp
    ring
  rw [he,ratio_eq]
  push_cast
  field_simp
  ring

lemma right_slope (m : ℕ) (x y z : ℝ) :
    let L := (1-2*ratio m)*((1-3*ratio m)*z/(1-ratio m)+(x+y))
    slope (spike m 1 0) (spike m x y) (probe m z (x*y)) =
      (x*y) • Fintype.balance (spike m L 0) := by
  intro L
  let f := obsSlope (spike m 1 0) (spike m x y) (probe m z (x*y))
  apply balance_shift (by omega) _ _ _ (f 1)
  intro i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · have h : f 0 - f 1 = x*y*L := by
      unfold f L
      rw [slope_diff,p_twice,sub_zero,one_mul]
    change f 0 = x*y*L+f 1
    exact (sub_eq_iff_eq_add.mp h)
  · refine Fin.cases ?_ (fun k ↦ ?_) j
    · change f 1 = x*y*0 + f 1
      ring
    · simp only [show spike m L 0 k.succ.succ = 0 by simp [spike],mul_zero,zero_add]
      unfold f obsSlope slopeP
      rw [omit_rest,omit_one]

end HHS.RefinedPeak
end
end

/-! ## RefinedOutput -/
section
/-! Centering removes the contribution of the high multiplicity.
Only a two-by-two Gram block is needed. -/
noncomputable section
open Finset Polynomial FiniteFree
open scoped BigOperators
namespace HHS.RefinedPeak
variable {n m : ℕ}

def fTerm (r z p e a : ℝ) : ℝ :=
  let c := 1 - 2*r
  3*c^2*z^2 + 4*c*z*e + 2*e^2 + 2*a*c*p - r*(3*c*z+2*e)^2

lemma reduce_f (m : ℕ) (z p e a : ℝ) :
    let l := -(1-2*ratio m)*p
    let M := (m:ℝ)
    z^2 * ((M+1)*l^2) - 2*z*p*((M+1)*e*l) + p^2*((M+2)*e^2 - 2*l*a) -
        (z*((M+1)*l) - p*((M+2)*e))^2/((m+4:ℕ):ℝ)
      = p^2 * fTerm (ratio m) z p e a := by
  intro l M
  have h : ratio m * ((m:ℝ)+4) = 1 := by rw [ratio_eq]; field_simp
  rw [div_eq_mul_inv]
  change _ - _ * ratio m = _
  unfold fTerm l M
  linear_combination -p^2 * ((m:ℝ)*((1-2*ratio m)*z+e)^2 - 2*((1-2*ratio m)*z+e)*
    ((1-2*ratio m)*z)) * h

lemma output_len (m : ℕ) (x y z : ℝ) :
    len0 (obsOut (spike m x y) (spike m 1 0) (probe m z (x*y))) =
      (x*y)^2 * fTerm (ratio m) z (x*y) (x*y+(1-ratio m)*(x+y)) (-(1+x+y)) := by
  rw [gram_len _ _ (cubic_low m x y), cubic_1,cubic_2,cubic_3]
  exact reduce_f _ _ _ _ _

end HHS.RefinedPeak
end
end

/-! ## RefinedData -/
section
/-! Averages, squared lengths and radial pairings of the two observations. -/
noncomputable section
open Finset Polynomial FiniteFree
open scoped BigOperators
namespace HHS.RefinedPeak
variable {n m : ℕ}


lemma spike_len (m : ℕ) (p x y : ℝ) :
    sq (p • Fintype.balance (spike m x y)) =
      p^2 * (x^2+y^2 - ratio m * (x+y)^2) := by
  have hs (u : Vec (m+4)) : sq (p • u) = p^2 * sq u := by
    simp only [sq, Pi.smul_apply, smul_eq_mul, mul_pow, mul_sum]
  rw [hs, ← len0, len0_spike,ratio]
  ring

lemma spike_dot (m : ℕ) (p x y a b : ℝ) :
    dot (spike m x y) (p • Fintype.balance (spike m a b)) =
      p * (x*a + y*b - ratio m * (x+y)*(a+b)) := by
  have he : (𝔼 i, spike m a b i) = ratio m * (a+b) := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, PeakAux.spike_total,ratio]
    ring
  simp only [dot, Fintype.balance_apply, Pi.smul_apply, smul_eq_mul, he]
  simp only [Fin.sum_univ_succ, spike, Fin.cons_zero, Fin.cons_succ, zero_mul,
    sum_const_zero, add_zero]
  ring

def S (r b v : ℝ) := (1-2*r)*b^2 + v
def Y (r b v z : ℝ) := b^2 - v + (1-3*r)*z
def L (r b z : ℝ) := (1-r)*(1+2*b) - (1-3*r)*z
def V0 (r b z : ℝ) := (1-2*r)*((1-3*r)*z/(1-r)-2*b)

def qLen (r b v z : ℝ) :=
  let c := 1-2*r
  2*c*(Y r b v z - c*b)^2 + 2*c^2*v + (1-r)*(V0 r b z)^2

def qRad (r b v z : ℝ) :=
  let c := 1-2*r
  2*c*(-b*(Y r b v z-c*b)+v) + (1-r)*V0 r b z

def numA (r b v z : ℝ) :=
  2*(1-r)*(v+r*b^2) + 2*(1-r)*(1-3*r)*(z-b)^2 - r*(1-3*r)*z^2

def numB (r b v z : ℝ) :=
  (1-2*r)*v*(L r b z)^2 + ((1-r)*Y r b v z-b*(1-2*r)*L r b z)^2 +
    2*(1-r)*v*(Y r b v z)^2

lemma length_left (m : ℕ) (b h : ℝ) :
    len0 (spike m (-b+h) (-b-h)) = 2 * S (ratio m) b (h^2) := by
  rw [len0_spike, ratio, S]
  ring

lemma length_right (m : ℕ) :
    len0 (spike m 1 0) = 1-ratio m := by
  rw [len0_spike, ratio]
  ring

end HHS.RefinedPeak
end
end

/-! ## RefinedIdentities -/
section
noncomputable section
open Finset Polynomial FiniteFree
open scoped BigOperators
namespace HHS.RefinedPeak
variable {n m : ℕ}


lemma fgap (r b v z : ℝ) (hr : r < 1) :
    fTerm r z (b^2-v) (b^2-v-2*(1-r)*b) (2*b-1) - qLen r b v z =
      r * (2*(1-2*r)/(1-r)) * numA r b v z := by
  have hw : 0 < 1-r := sub_pos.mpr hr
  unfold fTerm qLen V0 Y numA
  dsimp only
  field_simp
  ring

lemma proj_eq (r b v z : ℝ) (hr : r < 1) :
    (2*S r b v + (1-r))*qLen r b v z - (qRad r b v z)^2 =
      (2*(1-2*r)/(1-r)) * numB r b v z := by
  have hw : 0 < 1-r := sub_pos.mpr hr
  unfold qLen qRad V0 numB L S
  dsimp only
  field_simp
  ring

end HHS.RefinedPeak
end
end

/-! ## RefinedValues -/
section
noncomputable section
open Finset Polynomial FiniteFree
open scoped BigOperators
namespace HHS.RefinedPeak
variable {n m : ℕ}


lemma norm_sum (m : ℕ) (b h z : ℝ) :
    let x := -b+h
    let y := -b-h
    let a := spike m x y
    let η := spike m 1 0
    let φ := probe m z (x*y)
    sq (slope a η φ)+sq (slope η a φ) = (x*y)^2 * qLen (ratio m) b (h^2) z := by
  dsimp only
  simp only [left_slope, right_slope, spike_len]
  unfold qLen Y V0
  ring

lemma radial_sum (m : ℕ) (b h z : ℝ) :
    let x := -b+h
    let y := -b-h
    let a := spike m x y
    let η := spike m 1 0
    let φ := probe m z (x*y)
    dot a (slope a η φ)+dot η (slope η a φ) = (x*y)*qRad (ratio m) b (h^2) z := by
  dsimp only
  simp only [left_slope, right_slope, spike_dot]
  unfold qRad Y V0
  ring

end HHS.RefinedPeak
end
end

/-! ## RefinedQuotient -/
section
noncomputable section
open Finset Polynomial FiniteFree
open scoped BigOperators
namespace HHS.RefinedPeak
variable {n m : ℕ}

/-- A common positive factor which will cancel from the two sides. -/
def fac (r b h : ℝ) := (b^2-h^2)^2 * (2*(1-2*r)/(1-r))

lemma loss_formula (m : ℕ) (b h z : ℝ) :
    let x := -b+h
    let y := -b-h
    let r := ratio m
    dualLoss (spike m x y) (spike m 1 0) (probe m z (x*y)) =
      fac r b h * (r * numA r b (h^2) z) := by
  intro x y r
  have he := out_len (spike m x y) (spike m 1 0) (probe m z (x*y))
  rw [output_len, add_assoc (dualLoss _ _ _), norm_sum m b h z] at he
  rw [eq_sub_of_add_eq he.symm, ← mul_sub]
  have hxy : x*y = b^2-h^2 := by unfold x y; ring
  have hs : x+y = -2*b := by unfold x y; ring
  rw [hxy, hs, show b^2-h^2+(1-r)*(-2*b)=b^2-h^2-2*(1-r)*b by ring,
    show -(1+x+y)=2*b-1 by unfold x y; ring, fgap _ _ _ _ (ratio_lt m), fac]
  unfold r
  ring

lemma projected_formula (m : ℕ) (b h z : ℝ) :
    let x := -b+h
    let y := -b-h
    let r := ratio m
    projected (spike m x y) (spike m 1 0) (probe m z (x*y)) =
      fac r b h * numB r b (h^2) z := by
  intro x y r
  rw [projected, length_left m b h, length_right m, norm_sum m b h z, radial_sum m b h z,
    mul_pow (x*y) (qRad _ _ _ _) 2, mul_left_comm (2 * S _ _ _ + _), ← mul_sub, proj_eq _ _ _ _ (ratio_lt m)]
  rw [show x*y=b^2-h^2 by unfold x y; ring, fac, ← mul_assoc]

end HHS.RefinedPeak
end
end

/-! ## RefinedTrial -/
section
noncomputable section
open Finset Polynomial FiniteFree
open scoped BigOperators
namespace HHS.RefinedPeak
variable {n m : ℕ}


def trialBounds (m : ℕ) (k : ℝ) : Prop :=
  ∀ b h z : ℝ, 0 < h → 0 < b^2-h^2 → 0 < z →
    let r := ratio m
    let v := h^2
    let H := 2*S r b v + (1-r)
    8*S r b v*(1-r)*(numB r b v z + r*H*numA r b v z)*(((m+4:ℕ):ℝ)*k) ≤
      H^3*numA r b v z

end HHS.RefinedPeak
end
end

/-! ## RefinedNecessary -/
section
noncomputable section
open Finset Polynomial FiniteFree
open scoped BigOperators
namespace HHS.RefinedPeak
variable {n m : ℕ}

lemma root_ratio (m : ℕ) : ratio m ≤ 1/4 := by
  rw [ratio_eq, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m])

lemma testing_aux (k α N S w B A : ℝ) (hα : 0 < α) (hN : 0 < N)
    (h : k * (4 * (2*S) * w) *
      (α * B + (2*S+w) * (α * (N⁻¹ * A))) ≤ (2*S+w)^3 * (α * (N⁻¹ * A))) :
    8*S*w*(B+N⁻¹*(2*S+w)*A)*(N*k) ≤ (2*S+w)^3*A := by
  apply le_of_mul_le_mul_left _ hα
  have he : N*N⁻¹=1 := mul_inv_cancel₀ hN.ne'
  linear_combination N * h + α*(2*S+w)^3*A*he

theorem trial_of_stability (m : ℕ) (k : ℝ) (hc : IsStabilityConstant (m+4) k) :
    trialBounds m k := by
  intro b h z hh hp hz
  have hw : 0 < 1-ratio m := sub_pos.mpr (ratio_lt m)
  have hc2 : 0 < 1-2*ratio m := by linarith only [root_ratio m]
  have hc3 : 0 < 1-3*ratio m := by linarith only [root_ratio m]
  have hfac : 0 < fac (ratio m) b h := by unfold fac; positivity
  have hY : 0 < Y (ratio m) b (h^2) z := add_pos hp (mul_pos hc3 hz)
  have hB : 0 < numB (ratio m) b (h^2) z := by unfold numB; positivity
  have hS : 0 < S (ratio m) b (h^2) := by unfold S; positivity
  have h0 := optimized (by omega : 3 ≤ m+4) hc (spike m (-b+h) (-b-h)) (spike m 1 0)
    (probe m z ((-b+h)*(-b-h))) (by rw [length_left, length_right]; positivity)
      (by rw [projected_formula]; exact mul_pos hfac hB)
  rw [length_left, length_right, projected_formula, loss_formula] at h0
  exact testing_aux k _ ((m+4:ℕ):ℝ) _ _ _ _ hfac (by positivity) h0

end HHS.RefinedPeak
end
end

/-! ## RefinedScalar -/
section
/-! A Bernstein certificate for the two-coefficient upper bound.
    Polynomial products are reduced using q² = 3.  The only strict
    positivity check is on the 17 Bernstein coefficients of T/u³. -/

noncomputable section
namespace HHS.RefinedPeak

def T (u : ℝ) : ℝ :=
  let q := Real.sqrt 3
  let a := (1+q)/2
  let m := 6*(q-1)
  let k := 4-2*q
  let r := m*u^2
  let b := a*(1-u)
  let v := a^2*u*(1-2*u)
  let z := b+(2*q/3-1)*u
  let c := 1-2*r
  let w := 1-r
  let g := 1-3*r
  let P := b^2-v
  let S := c*b^2+v
  let H := 2*S+w
  let Y := P+g*z
  let L := w*(1+2*b)-g*z
  let A := 2*w*(v+r*b^2)+2*w*g*(z-b)^2-r*g*z^2
  let B := c*v*L^2+(w*Y-b*c*L)^2+2*w*v*Y^2
  let C := k*(1+m*u)+9*r/10
  8*S*w*(B+r*H*A)*C-H^3*A

namespace Certificate

set_option maxHeartbeats 1500000

private def redS (q u : ℝ) : ℝ :=
  ((q+2) + (-q-2)*u + (-13*q-14)*u^2 + (24*q+24)*u^3 + (-12*q-12)*u^4)/2

private theorem reduceS (q u : ℝ) (h : q^2 = 3) :
  let a := (1+q)/2
  let m := 6*(q-1)
  let r := m*u^2
  let b := a*(1-u)
  let v := a^2*u*(1-2*u)
  let c := 1-2*r
  c*b^2+v = redS q u := by
  dsimp only
  unfold redS
  linear_combination
    (((1) + (-1)*u + (-12*q-13)*u^2 + (24*q+24)*u^3 + (-12*q-12)*u^4)/4) * h

private def redH (q u : ℝ) : ℝ :=
  (q+3) + (-q-2)*u + (-19*q-8)*u^2 + (24*q+24)*u^3 + (-12*q-12)*u^4

private theorem reduceH (q u : ℝ) (h : q^2 = 3) :
  let a := (1+q)/2
  let m := 6*(q-1)
  let r := m*u^2
  let b := a*(1-u)
  let v := a^2*u*(1-2*u)
  let c := 1-2*r
  let w := 1-r
  let S := c*b^2+v
  2*S+w = redH q u := by
  dsimp only
  rw [reduceS q u h]
  unfold redH redS
  ring

private def redA (q u : ℝ) : ℝ :=
  ((3*q+6)*u + (11-5*q)*u^2 + (-60*q)*u^3 + (1143-525*q)*u^4 + (1728-1080*q)*u^5 +
    (15012-8640*q)*u^6)/3

private theorem reduceA (q u : ℝ) (h : q^2 = 3) :
  let a := (1+q)/2
  let m := 6*(q-1)
  let r := m*u^2
  let b := a*(1-u)
  let v := a^2*u*(1-2*u)
  let z := b+(2*q/3-1)*u
  let w := 1-r
  let g := 1-3*r
  2*w*(v+r*b^2)+2*w*g*(z-b)^2-r*g*z^2 = redA q u := by
  dsimp only
  unfold redA
  linear_combination
    (((9)*u + (27*q+25)*u^2 + (-180*q)*u^3 + (162*q^2-225*q+1917)*u^4 + (972*q^2-3240*q+4212)*u^5
      + (1458*q^2-9720*q+27378)*u^6)/18) * h

private def redY (q u : ℝ) : ℝ :=
  ((6*q+9) + (-8*q-27)*u + (9*q-90)*u^2 + (180*q-216)*u^3)/6

private theorem reduceY (q u : ℝ) (h : q^2 = 3) :
  let a := (1+q)/2
  let m := 6*(q-1)
  let r := m*u^2
  let b := a*(1-u)
  let v := a^2*u*(1-2*u)
  let z := b+(2*q/3-1)*u
  let g := 1-3*r
  let P := b^2-v
  P+g*z = redY q u := by
  dsimp only
  unfold redY
  linear_combination
    (((1) + (-3)*u + (-33)*u^2 + (-12)*u^3)/4) * h

private def redL (q u : ℝ) : ℝ :=
  ((3*q+9) + (3-7*q)*u + (72-36*q)*u^2 + (288-180*q)*u^3)/6

private theorem reduceL (q u : ℝ) (h : q^2 = 3) :
  let a := (1+q)/2
  let m := 6*(q-1)
  let r := m*u^2
  let b := a*(1-u)
  let z := b+(2*q/3-1)*u
  let w := 1-r
  let g := 1-3*r
  w*(1+2*b)-g*z = redL q u := by
  dsimp only
  unfold redL
  linear_combination
    ((3)*u^2 + (9)*u^3) * h

private def redC (q u : ℝ) : ℝ :=
  ((20-10*q) + (180*q-300)*u + (27*q-27)*u^2)/5

private theorem reduceC (q u : ℝ) (h : q^2 = 3) :
  let m := 6*(q-1)
  let k := 4-2*q
  let r := m*u^2
  k*(1+m*u)+9*r/10 = redC q u := by
  dsimp only
  unfold redC
  linear_combination
    ((-12)*u) * h

private def redV (q u : ℝ) : ℝ :=
  ((40) + (240*q-280)*u + (1028-852*q)*u^2 + (9492*q-18348)*u^3 + (36564-20508*q)*u^4 +
    (118080*q-195120)*u^5 + (340272-197568*q)*u^6 + (72576*q-141696)*u^7 + (15552*q-15552)*u^8)/5

private theorem reduceV (q u : ℝ) (h : q^2 = 3) :
  let a := (1+q)/2
  let m := 6*(q-1)
  let k := 4-2*q
  let r := m*u^2
  let b := a*(1-u)
  let v := a^2*u*(1-2*u)
  let c := 1-2*r
  let w := 1-r
  let S := c*b^2+v
  let C := k*(1+m*u)+9*r/10
  8*S*w*C = redV q u := by
  dsimp only
  rw [reduceS q u h, reduceC q u h]
  unfold redV redS redC
  linear_combination
    (((-40) + (760)*u + (240*q-332)*u^2 + (-4560*q-7308)*u^3 + (552*q+19476)*u^4 +
      (62568*q-106848)*u^5 + (169488-98136*q)*u^6 + (36288*q-70848)*u^7 + (7776*q-7776)*u^8)/5) *
      h

private def redW (q u : ℝ) : ℝ :=
  ((171*q+297)*u + (-960*q-1629)*u^2 + (163*q+555)*u^3 + (7984*q+16084)*u^4 + (-20481*q-26172)*u^5
    + (13758*q-57276)*u^6 + (85770*q+71010)*u^7 + (1209564*q-2268468)*u^8 + (93312-89856*q)*u^9 +
    (12221280*q-21070368)*u^10 + (23576832-13623552*q)*u^11)/12

private theorem reduceW (q u : ℝ) (h : q^2 = 3) :
  let a := (1+q)/2
  let m := 6*(q-1)
  let r := m*u^2
  let b := a*(1-u)
  let v := a^2*u*(1-2*u)
  let z := b+(2*q/3-1)*u
  let c := 1-2*r
  let w := 1-r
  let g := 1-3*r
  let P := b^2-v
  let S := c*b^2+v
  let H := 2*S+w
  let Y := P+g*z
  let L := w*(1+2*b)-g*z
  let A := 2*w*(v+r*b^2)+2*w*g*(z-b)^2-r*g*z^2
  let B := c*v*L^2+(w*Y-b*c*L)^2+2*w*v*Y^2
  B+r*H*A = redW q u := by
  dsimp only
  rw [reduceY q u h, reduceL q u h, reduceH q u h, reduceA q u h]
  unfold redW redY redL redH redA
  linear_combination
    (((9*q^2-27) + (21*q^2+432*q+1395)*u + (-216*q^3-686*q^2-1812*q-5322)*u^2 +
      (900*q^3-1547*q^2-8948*q+279)*u^3 + (1296*q^4+7104*q^3+18103*q^2+23240*q+26791)*u^4 +
      (-8640*q^4-3468*q^3+55518*q^2-61548*q-297096)*u^5 +
      (-10656*q^4-111360*q^3+128580*q^2+448680*q-651912)*u^6 +
      (-40896*q^4-374508*q^3+271620*q^2+2354904*q-1174536)*u^7 +
      (691344*q^4-1198152*q^3-3202920*q^2+6764688*q-9374688)*u^8 +
      (684288*q^4-1000512*q^3-5769792*q^2+10710144*q-4603392)*u^9 +
      (1482624*q^4+4800384*q^3-15686784*q^2+53644032*q-97334784)*u^10 +
      (-7464960*q^4+13810176*q^3+10077696*q^2-95551488*q+138848256)*u^11 +
      (4665600*q^4-14929920*q^3+16609536*q^2+14929920*q-21275136)*u^12)/144) * h

private def redJ (q u : ℝ) : ℝ :=
  (30*q+54) + (-72*q-126)*u + (-771*q-1215)*u^2 + (2547*q+4276)*u^3 + (3018*q+7671)*u^4 +
    (-24489*q-46266)*u^5 + (20307*q+54172)*u^6 + (64800*q+77760)*u^7 + (-193068*q-294444)*u^8 +
    (238464*q+384480)*u^9 + (-164160*q-270432)*u^10 + (62208*q+103680)*u^11 +
    (-10368*q-17280)*u^12

private theorem reduceJ (q u : ℝ) (h : q^2 = 3) :
  let a := (1+q)/2
  let m := 6*(q-1)
  let r := m*u^2
  let b := a*(1-u)
  let v := a^2*u*(1-2*u)
  let c := 1-2*r
  let w := 1-r
  let S := c*b^2+v
  let H := 2*S+w
  H^3 = redJ q u := by
  dsimp only
  rw [reduceH q u h]
  unfold redJ redH
  linear_combination
    ((q+9) + (-3*q-24)*u + (-54*q-345)*u^2 + (185*q+1116)*u^3 + (846*q+2793)*u^4 +
      (-3675*q-14382)*u^5 + (15204-1063*q)*u^6 + (21168*q+27648)*u^7 + (-43668*q-94356)*u^8 +
      (46224*q+119232)*u^9 + (-28944*q-82080)*u^10 + (10368*q+31104)*u^11 + (-1728*q-5184)*u^12) *
      h

private def redT (q u : ℝ) : ℝ :=
  ((10141*q+13515)*u^3 + (-73629*q-169928)*u^4 + (213161*q-120758)*u^5 + (3175658*q+966125)*u^6 +
    (-6624045*q-11804700)*u^7 + (47608513*q-100662187)*u^8 + (828863514-337841250*q)*u^9 +
    (1341977397*q-2700740025)*u^10 + (27087697944-15903809028*q)*u^11 +
    (36632295684*q-61354170792)*u^12 + (415910486808-241470850248*q)*u^13 +
    (560279668032*q-969958715328)*u^14 + (2704973714496-1561299515136*q)*u^15 +
    (3432921409152*q-5946009876864)*u^16 + (5434793210880-3138144519168*q)*u^17 +
    (780972544512*q-1352318934528)*u^18 + (144635092992*q-250571833344)*u^19)/15

private theorem T_reduce (u : ℝ) :
  T u = redT (Real.sqrt 3) u := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  dsimp only [T]
  rw [mul_right_comm (8 * _ * _)]
  rw [reduceV (Real.sqrt 3) u h, reduceW (Real.sqrt 3) u h, reduceJ (Real.sqrt 3) u h, reduceA (Real.sqrt 3) u h]
  unfold redT redV redW redJ redA
  linear_combination
    (((-150)*u + (4030)*u^2 + (-25086)*u^3 + (206571)*u^4 + (-983457)*u^5 + (2505799)*u^6 +
      (-4695441)*u^7 + (-17143702)*u^8 + (158498046)*u^9 + (-355758063)*u^10 + (1306178154)*u^11 +
      (-2512165968)*u^12 + (22112933904)*u^13 + (-54412724160)*u^14 + (155637824544)*u^15 +
      (-336503761344)*u^16 + (298973140992)*u^17 + (-66705762816)*u^18 + (-17656123392)*u^19)/5) *
      h

private def bernstein (q u : ℝ) : ℝ :=
  (10141*q+13515)*u^3*(1-4*u)^16 +
  (575395*q+695032)*u^4*(1-4*u)^15 +
  (15266141*q+15632362)*u^5*(1-4*u)^14 +
  (254869394*q+193102237)*u^6*(1-4*u)^13 +
  (3049690827*q+1211215592)*u^7*(1-4*u)^12 +
  (28288745745*q-1204057995)*u^8*(1-4*u)^11 +
  (213731083050*q-108565501258)*u^9*(1-4*u)^10 +
  (1346047792725*q-1245508387449)*u^10*(1-4*u)^9 +
  (7050239221776*q-8760836846220)*u^11*(1-4*u)^8 +
  (30023757323716*q-43593961036008)*u^12*(1-4*u)^7 +
  (99949365058984*q-157494089122376)*u^13*(1-4*u)^6 +
  (243981201212864*q-400781803507712)*u^14*(1-4*u)^5 +
  (380891011242368*q-637471733114432)*u^15*(1-4*u)^4 +
  (202393830220416*q-334719557488000)*u^16*(1-4*u)^3 +
  (910189319422464-521327962971648*q)*u^17*(1-4*u)^2 +
  (2024148772239872-1167620502738432*q)*u^18*(1-4*u)^1 +
  (1322443034683392-763432074639360*q)*u^19*(1-4*u)^0

private theorem bernstein_eq (q u : ℝ) : 15*redT q u = bernstein q u := by
  unfold redT bernstein
  ring

private theorem bernstein_pos (q u : ℝ) (hl : 17320/10000 < q) (hr : q < 17321/10000)
    (hu : 0 < u) (h4 : u ≤ 1/4) : 0 < bernstein q u := by
  have hx : 0 ≤ 1-4*u := by linarith only [h4]
  have c0 : 0 < 10141*q+13515 := by linarith only [hl, hr]
  have c1 : 0 < 575395*q+695032 := by linarith only [hl, hr]
  have c2 : 0 < 15266141*q+15632362 := by linarith only [hl, hr]
  have c3 : 0 < 254869394*q+193102237 := by linarith only [hl, hr]
  have c4 : 0 < 3049690827*q+1211215592 := by linarith only [hl, hr]
  have c5 : 0 < 28288745745*q-1204057995 := by linarith only [hl, hr]
  have c6 : 0 < 213731083050*q-108565501258 := by linarith only [hl, hr]
  have c7 : 0 < 1346047792725*q-1245508387449 := by linarith only [hl, hr]
  have c8 : 0 < 7050239221776*q-8760836846220 := by linarith only [hl, hr]
  have c9 : 0 < 30023757323716*q-43593961036008 := by linarith only [hl, hr]
  have c10 : 0 < 99949365058984*q-157494089122376 := by linarith only [hl, hr]
  have c11 : 0 < 243981201212864*q-400781803507712 := by linarith only [hl, hr]
  have c12 : 0 < 380891011242368*q-637471733114432 := by linarith only [hl, hr]
  have c13 : 0 < 202393830220416*q-334719557488000 := by linarith only [hl, hr]
  have c14 : 0 < 910189319422464-521327962971648*q := by linarith only [hl, hr]
  have c15 : 0 < 2024148772239872-1167620502738432*q := by linarith only [hl, hr]
  have c16 : 0 < 1322443034683392-763432074639360*q := by linarith only [hl, hr]
  unfold bernstein
  positivity


end Certificate

theorem T_pos (u : ℝ) (hu : 0 < u) (h4 : u ≤ 1/4) : 0 < T u := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hp := Real.sqrt_nonneg 3
  have hl : (17320:ℝ)/10000 < Real.sqrt 3 := by nlinarith only [hs,hp]
  have hr : Real.sqrt 3 < (17321:ℝ)/10000 := by nlinarith only [hs,hp]
  have h := Certificate.bernstein_pos _ _ hl hr hu h4
  rw [← Certificate.bernstein_eq, ← Certificate.T_reduce] at h
  exact pos_of_mul_pos_right h (by norm_num)

end HHS.RefinedPeak
end
end

/-! ## RefinedBridge -/
section
/-! From the projected observation test to the explicit finite-degree bound. -/

noncomputable section
namespace HHS.RefinedPeak

lemma loss_positive {r v : ℝ} (hr : 0 < r) (hs : r ≤ 1/4) (hv : 0 < v) (b z : ℝ) :
    0 < 2*(1-r)*(v+r*b^2)+2*(1-r)*(1-3*r)*(z-b)^2-r*(1-3*r)*z^2 := by
  have hw : 0 < 1-r := by linarith
  have hg : 0 < 1-3*r := by linarith
  have hc : 0 < 2-3*r := by linarith
  apply pos_of_mul_pos_right _ hc.le
  rw [show (2-3*r)*(2*(1-r)*(v+r*b^2)+2*(1-r)*(1-3*r)*(z-b)^2-r*(1-3*r)*z^2) =
       2*(1-r)*(2-3*r)*v + 2*(1-r)*r*b^2 + (1-3*r)*((2-3*r)*z-2*(1-r)*b)^2 by ring]
  positivity

lemma sqrt_bounds : (17320:ℝ)/10000 < Real.sqrt 3 ∧ Real.sqrt 3 < (17321:ℝ)/10000 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hp := Real.sqrt_nonneg 3
  constructor <;> nlinarith only [hs,hp]

/-- Every family of sparse bounds yields the nonasymptotic upper estimate. -/
theorem trial_upper (m : ℕ) (k : ℝ) (h : trialBounds m k) :
    let N : ℝ := ((m+4:ℕ):ℝ)
    N*k < (4-2*Real.sqrt 3)*(1+Real.sqrt (6*(Real.sqrt 3-1)/N)) + 9/(10*N) := by
  let N : ℝ := ((m+4:ℕ):ℝ)
  have hN : 4 ≤ N := by unfold N; exact_mod_cast (show 4 ≤ m+4 by omega)
  let q := Real.sqrt 3
  let a := (1+q)/2
  let M := 6*(q-1)
  let u := (Real.sqrt (M*N))⁻¹
  have hm4 : 4 < M := by unfold M q; linarith only [sqrt_bounds.1]
  have hm : 0 < M := by linarith
  have hn : 0 < N := by linarith
  have hs0 := Real.sq_sqrt (show 0 ≤ M*N by positivity)
  have ht : 4 ≤ Real.sqrt (M*N) := by
    nlinarith only [Real.sqrt_nonneg (M*N), hs0, mul_le_mul hm4.le hN (by norm_num) hm.le]
  have ht0 : 0 < Real.sqrt (M*N) := by linarith
  have hu : 0 < u := by unfold u; positivity
  have h4 : u ≤ 1/4 := by
    unfold u
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) ht
  have hr : M*u^2 = N⁻¹ := by
    unfold u
    rw [inv_pow, hs0]
    field_simp
  have hmu : M*u = Real.sqrt (M/N) := by
    have heq : (M*u)^2 = M/N := by
      rw [mul_pow, pow_two M, mul_assoc, hr, div_eq_mul_inv]
    exact (Real.sqrt_sq (show 0 ≤ M*u by positivity)).symm.trans (congrArg Real.sqrt heq)
  let b := a*(1-u)
  let v := a^2*u*(1-2*u)
  let z := b+(2*q/3-1)*u
  let r := M*u^2
  let c := 1-2*r
  let w := 1-r
  let g := 1-3*r
  let P := b^2-v
  let S := c*b^2+v
  let H := 2*S+w
  let Y := P+g*z
  let L := w*(1+2*b)-g*z
  let A := 2*w*(v+r*b^2)+2*w*g*(z-b)^2-r*g*z^2
  let B := c*v*L^2+(w*Y-b*c*L)^2+2*w*v*Y^2
  let C := (4-2*q)*(1+M*u)+9*r/10
  have ha : 0 < a := by unfold a q; positivity
  have h1 : 0 < 1-u := by linarith
  have h2 : 0 < 1-2*u := by linarith
  have hv : 0 < v := by unfold v; positivity
  have hz : 0 < z := by
    have hl : 0 < 2*q/3-1 := by unfold q; linarith only [sqrt_bounds.1]
    unfold z b
    positivity
  have hP : 0 < P := by
    have heq : P = a^2 * (1-3*u+3*u^2) := by unfold P b v; ring
    rw [heq]
    exact mul_pos (by positivity) (by nlinarith only [h4, sq_nonneg u])
  have hr0 : 0 < r := by unfold r; positivity
  have hr4 : r ≤ 1/4 := by
    unfold r
    rw [hr, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hN
  have hc : 0 < c := by unfold c; linarith only [hr4]
  have hw : 0 < w := by unfold w; linarith only [hr4]
  have hg : 0 < g := by unfold g; linarith only [hr4]
  have hS : 0 < S := by unfold S; positivity
  have hH : 0 < H := by unfold H; positivity
  have hY : 0 < Y := by unfold Y; positivity
  have hA : 0 < A := loss_positive hr0 hr4 hv b z
  have hB : 0 < B := by unfold B; positivity
  have hden : 0 < 8*S*w*(B+r*H*A) := by positivity
  have hhv := Real.sq_sqrt hv.le
  have hbound := h b (Real.sqrt v) z (Real.sqrt_pos_of_pos hv) (by rw [hhv]; exact hP) hz
  have hratio : ratio m = M*u^2 := hr.symm
  dsimp only at hbound
  rw [hhv, hratio] at hbound
  change 8*S*w*(B+r*H*A)*(N*k) ≤ H^3*A at hbound
  have hp := T_pos u hu h4
  change 0 < 8*S*w*(B+r*H*A)*C - H^3*A at hp
  have hk : N*k < C := lt_of_mul_lt_mul_left (hbound.trans_lt (sub_pos.mp hp)) hden.le
  apply hk.trans_eq
  change (4-2*q)*(1+M*u)+9*(M*u^2)/10 = (4-2*q)*(1+Real.sqrt (M/N)) + 9/(10*N)
  rw [hmu, hr]
  ring

end HHS.RefinedPeak
end
end

/-! ## RefinedBest -/
section
/-! An explicit upper envelope for every degree and its optimal remainder
coefficient, including the exceptional cubic case. -/
noncomputable section
open FiniteFree
namespace HHS
open RefinedPeak
variable {n : ℕ}

def mainTwo (n : ℕ) : ℝ :=
  (4-2*Real.sqrt 3)*(1+Real.sqrt (6*(Real.sqrt 3-1)/(n:ℝ)))

def cubicRemainder : ℝ := 9/2 - 3 * mainTwo 3

theorem cubic_best : best 3 = 1/2 :=
  (best_greatest (by decide : 3 ≤ 3)).unique isGreatest_isStabilityConstant_three

theorem finite_upper (hn : 4 ≤ n) :
    (n:ℝ)*best n < mainTwo n + 9/(10*(n:ℝ)) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact trial_upper m (best (m+4))
    (trial_of_stability m _ (best_greatest (by omega)).1)

lemma cubicRemainder_bounds : 9/10 < cubicRemainder ∧ cubicRemainder < 19/20 := by
  let x := 6*(Real.sqrt 3 - 1)/((3:ℕ):ℝ)
  have hx : 0 ≤ x := by unfold x; norm_num; linarith only [sqrt_bounds.1]
  have hs := Real.sq_sqrt hx
  have h0 := Real.sqrt_nonneg x
  have he : x = 2*(Real.sqrt 3-1) := by unfold x; norm_num; ring
  have h1 : 1.209 < Real.sqrt x := by nlinarith only [he,hs,h0,sqrt_bounds.1]
  have h2 : Real.sqrt x < 1.22 := by nlinarith only [he,hs,h0,sqrt_bounds.2]
  have hk : 0.5358 < 4-2*Real.sqrt 3 := by linarith only [sqrt_bounds.2]
  have hl : 4-2*Real.sqrt 3 < 0.536 := by linarith only [sqrt_bounds.1]
  have hl' := mul_lt_mul_of_pos_right hl (by positivity : 0 < 1+Real.sqrt x)
  have hk' := mul_lt_mul_of_pos_right hk (by positivity : 0 < 1+Real.sqrt x)
  change 9/10 < 9/2 - 3*((4-2*Real.sqrt 3)*(1+Real.sqrt x)) ∧
    9/2 - 3*((4-2*Real.sqrt 3)*(1+Real.sqrt x)) < 19/20
  constructor
  · linarith only [hl',h2]
  · linarith only [hk',h1]

theorem best_remainder (hn : 3 ≤ n) :
    (n:ℝ)*((n:ℝ)*best n - mainTwo n) ≤ cubicRemainder := by
  rcases hn.eq_or_lt with h|h
  · subst n
    rw [cubic_best,cubicRemainder]
    push_cast
    exact le_of_eq (by ring)
  · have he := finite_upper (n := n) h
    rw [← sub_lt_iff_lt_add', lt_div_iff₀ (by positivity)] at he
    linarith only [he, cubicRemainder_bounds.1]

theorem remainder_greatest :
    IsGreatest ((fun n : ℕ ↦ (n:ℝ)*((n:ℝ)*best n - mainTwo n)) '' Set.Ici (3:ℕ))
      cubicRemainder := by
  constructor
  · refine ⟨3,Set.mem_Ici.mpr le_rfl,?_⟩
    dsimp only
    rw [cubic_best,cubicRemainder]
    push_cast
    ring
  · rintro _ ⟨n,hn,rfl⟩
    exact best_remainder hn

end HHS
end
end

/-! ## RefinedRemainder -/
section
/-! The two optimized upper envelopes are tight at degree three only. -/
noncomputable section
open FiniteFree
namespace HHS
variable {n : ℕ}

def thirdCoeff : ℝ := (6619*Real.sqrt 3-11443)/108

def envelopeThree (n : ℕ) : ℝ := mainTwo n + thirdCoeff / (n:ℝ)

def cubicRemainderThree : ℝ := Real.sqrt 3 * (cubicRemainder-thirdCoeff)

lemma root_bounds_extra : 1.73205 < Real.sqrt 3 ∧ Real.sqrt 3 < 1.73206 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have h0 := Real.sqrt_nonneg 3
  constructor <;> nlinarith only [h,h0]

lemma third_range : 0.198 < thirdCoeff ∧ thirdCoeff < 0.2 := by
  unfold thirdCoeff
  constructor
  · linarith only [root_bounds_extra.1]
  · linarith only [root_bounds_extra.2]

lemma cubicRemainder_strong : 0.94 < cubicRemainder := by
  let x := 6*(Real.sqrt 3 - 1)/((3:ℕ):ℝ)
  have hx : 0 ≤ x := by unfold x; norm_num; linarith only [root_bounds_extra.1]
  have hs := Real.sq_sqrt hx
  have h0 := Real.sqrt_nonneg x
  have he : x = 2*(Real.sqrt 3-1) := by unfold x; norm_num; ring
  have h2 : Real.sqrt x < 1.211 := by nlinarith only [he,hs,h0,root_bounds_extra.2]
  have hl : 4-2*Real.sqrt 3 < 0.536 := by linarith only [root_bounds_extra.1]
  have hl' := mul_lt_mul_of_pos_right hl (by positivity : 0 < 1+Real.sqrt x)
  change 0.94 < 9/2 - 3*((4-2*Real.sqrt 3)*(1+Real.sqrt x))
  linarith only [hl',h2]

theorem third_threshold : 5/4 < cubicRemainderThree := by
  have h : 0.74 < cubicRemainder - thirdCoeff :=
    by linarith only [cubicRemainder_strong, third_range.2]
  unfold cubicRemainderThree
  have h0 := mul_le_mul root_bounds_extra.1.le h.le (by norm_num) (Real.sqrt_nonneg 3)
  linarith only [h0]

theorem third_cubic :
    (3:ℝ)*Real.sqrt 3*(3*best 3 - envelopeThree 3) = cubicRemainderThree := by
  rw [cubic_best, envelopeThree, cubicRemainderThree, cubicRemainder]
  push_cast
  ring

theorem second_strict (hn : 4 ≤ n) :
    (n:ℝ)*((n:ℝ)*best n - mainTwo n) < cubicRemainder := by
  have he := finite_upper hn
  rw [← sub_lt_iff_lt_add', lt_div_iff₀ (by positivity)] at he
  linarith only [he,cubicRemainder_bounds.1]

theorem second_equality (hn : 3 ≤ n) :
    (n:ℝ)*((n:ℝ)*best n - mainTwo n) = cubicRemainder ↔ n = 3 := by
  constructor
  · intro h
    by_contra hn'
    exact (second_strict (by omega : 4 ≤ n)).ne h
  · intro e
    subst n
    rw [cubic_best,cubicRemainder]
    push_cast
    ring

end HHS
end
end

/-! ## RefinedHighScalar -/
section
/-!
Polynomial certificate for the refined peak trial.
Each product is reduced modulo q² - 3 before the next multiplication.
The last identity expands the degree-22 remainder in the Bernstein basis
on [0, 6/25], clearing a common positive denominator.
-/

noncomputable section
namespace HHS.RefinedPeak.High

def rate (q : ℝ) : ℝ := 6*(q-1)

def center (q u : ℝ) : ℝ := (1+q)/2 - (2+q/2)*u + 6*u^2

def heightSq (q u : ℝ) : ℝ := ((1+q)/2)^2*u*(1-4*u+8*u^2)

def shift (q u : ℝ) : ℝ := center q u + (2*q/3-1)*u + 2*u^2

def bound (q u : ℝ) : ℝ :=
  (4-2*q)*(1+rate q*u) + rate q*u^2*((6619*q-11443)/108 + 157/60*u)

namespace Cert

set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

private def rawS (q u : ℝ) : ℝ :=
  S (rate q*u^2) (center q u) (heightSq q u)

private def redS (q u : ℝ) : ℝ :=
  ((2*q+4) + (-8*q-10)*u + (3)*u^2 + (40*q+128)*u^3 + (-132*q-492)*u^4 + (864*q-288)*u^5 +
    (1728-1728*q)*u^6)/4

private theorem reduceS (q u : ℝ) (h : q^2 = 3) :
    rawS q u = redS q u := by
  unfold rawS
  unfold redS S center heightSq rate
  linear_combination
    ((1) + (-1)*u + (-12*q-15)*u^2 + (24*q+104)*u^3 + (-12*q-372)*u^4 + (288)*u^5)/4 * h

private def rawH (q u : ℝ) : ℝ :=
  2*rawS q u + (1-rate q*u^2)

private def redH (q u : ℝ) : ℝ :=
  ((2*q+6) + (-8*q-10)*u + (15-12*q)*u^2 + (40*q+128)*u^3 + (-132*q-492)*u^4 + (864*q-288)*u^5 +
    (1728-1728*q)*u^6)/2

private theorem reduceH (q u : ℝ) (h : q^2 = 3) :
    rawH q u = redH q u := by
  unfold rawH
  rw [reduceS q u h]
  unfold redH redS rate
  ring

private def rawY (q u : ℝ) : ℝ :=
  Y (rate q*u^2) (center q u) (heightSq q u) (shift q u)

private def redY (q u : ℝ) : ℝ :=
  ((12*q+18) + (-34*q-90)*u + (120*q+57)*u^2 + (564*q-1140)*u^3 + (2160-1728*q)*u^4)/12

private theorem reduceY (q u : ℝ) (h : q^2 = 3) :
    rawY q u = redY q u := by
  unfold rawY
  unfold redY Y shift center heightSq rate
  linear_combination
    ((1) + (-3)*u + (-31)*u^2 + (-20)*u^3)/4 * h

private def rawL (q u : ℝ) : ℝ :=
  L (rate q*u^2) (center q u) (shift q u)

private def redL (q u : ℝ) : ℝ :=
  ((3*q+9) + (-7*q-6)*u + (96-36*q)*u^2 + (342-234*q)*u^3 + (432*q-432)*u^4)/6

private theorem reduceL (q u : ℝ) (h : q^2 = 3) :
    rawL q u = redL q u := by
  unfold rawL
  unfold redL L shift center rate
  linear_combination
    ((3)*u^2 + (9)*u^3) * h

private def rawA (q u : ℝ) : ℝ :=
  numA (rate q*u^2) (center q u) (heightSq q u) (shift q u)

private def redA (q u : ℝ) : ℝ :=
  ((6*q+12)*u + (-22*q-2)*u^2 + (-40*q-60)*u^3 + (3045-1077*q)*u^4 + (-648*q-1224)*u^5 +
    (42552-22356*q)*u^6 + (82944*q-150336)*u^7 + (124416-62208*q)*u^8)/6

private theorem reduceA (q u : ℝ) (h : q^2 = 3) :
    rawA q u = redA q u := by
  unfold rawA
  unfold redA numA shift center heightSq rate
  linear_combination
    ((9)*u + (27*q+7)*u^2 + (-180*q-90)*u^3 + (162*q^2-117*q+2835)*u^4 + (972*q^2-4644*q+864)*u^5 +
      (1458*q^2-4860*q+33696)*u^6 + (23328*q-124416)*u^7 + (93312)*u^8)/18 * h

private def rawK (q u : ℝ) : ℝ :=
  (1-rate q*u^2)*rawY q u - center q u*(1-2*(rate q*u^2))*rawL q u

private def redK (q u : ℝ) : ℝ :=
  ((-9)*u + (13*q+12)*u^2 + (186*q-360)*u^3 + (990-690*q)*u^4 + (2484*q-5220)*u^5 +
    (19440-7128*q)*u^6 + (51840*q-101088)*u^7 + (124416-62208*q)*u^8)/6

private theorem reduceK (q u : ℝ) (h : q^2 = 3) :
    rawK q u = redK q u := by
  unfold rawK
  rw [reduceY q u h, reduceL q u h]
  unfold redK redY redL center rate
  linear_combination
    ((-3) + (10)*u + (36*q+65)*u^2 + (114-120*q)*u^3 + (522-348*q)*u^4 + (288-2376*q)*u^5 +
      (7992*q+4320)*u^6 + (-5184*q-44064)*u^7 + (62208)*u^8)/12 * h

private def rawB (q u : ℝ) : ℝ :=
  (1-2*(rate q*u^2))*heightSq q u*(rawL q u)^2 + (rawK q u)^2 +
    2*(1-rate q*u^2)*heightSq q u*(rawY q u)^2

private def redB (q u : ℝ) : ℝ :=
  ((684*q+1188)*u + (-7260*q-12456)*u^2 + (35734*q+62556)*u^3 + (-104812*q-162968)*u^4 +
    (113955*q+178446)*u^5 + (43596*q+934560)*u^6 + (-363050*q-4842882)*u^7 +
    (18100008-4287384*q)*u^8 + (26777904*q-52162512)*u^9 + (277119360-168309504*q)*u^10 +
    (596950272*q-1027747584)*u^11 + (3562631424-1996462080*q)*u^12 + (6176507904*q-11000365056)*u^13
    + (34371661824-19564167168*q)*u^14 + (33968553984*q-59337474048)*u^15 +
    (36118462464-20639121408*q)*u^16)/48

private theorem reduceB (q u : ℝ) (h : q^2 = 3) :
    rawB q u = redB q u := by
  unfold rawB
  rw [reduceL q u h, reduceK q u h, reduceY q u h]
  unfold redB redL redK redY heightSq rate
  linear_combination
    ((162*q^2+864*q+2214)*u + (-1548*q^2-8964*q-23328)*u^2 + (-1080*q^3+3630*q^2+38244*q+113928)*u^3
      + (10224*q^3+31536*q^2-54756*q-289852)*u^4 + (-52464*q^3-287256*q^2-376728*q+168129)*u^5 +
      (117408*q^3+1371864*q^2+2394168*q+2078892)*u^6 +
      (101568*q^3-2886024*q^2-8121798*q-9384198)*u^7 +
      (-2744064*q^3+513648*q^2+17473752*q+25639272)*u^8 +
      (8882496*q^3+22180032*q^2-31675824*q-49990320)*u^9 +
      (2287872*q^3-92389248*q^2+57756672*q+227743488)*u^10 +
      (-88487424*q^3+248071680*q^2-139000320*q-841688064)*u^11 +
      (221958144*q^3-394647552*q^2+250324992*q+2787291648)*u^12 +
      (-179159040*q^3+250822656*q^2-188116992*q-8142778368)*u^13 + (28593782784)*u^14 +
      (-51597803520)*u^15 + (30958682112)*u^16)/288 * h

private def rawX (q u : ℝ) : ℝ :=
  rate q*u^2*rawH q u

private def redX (q u : ℝ) : ℝ :=
  ((12*q)*u^2 + (-6*q-42)*u^3 + (81*q-153)*u^4 + (264*q-24)*u^5 + (288-1080*q)*u^6 +
    (8640-3456*q)*u^7 + (10368*q-20736)*u^8)

private theorem reduceX (q u : ℝ) (h : q^2 = 3) :
    rawX q u = redX q u := by
  unfold rawX
  rw [reduceH q u h]
  unfold redX redH rate
  linear_combination
    ((6)*u^2 + (-24)*u^3 + (-36)*u^4 + (120)*u^5 + (-396)*u^6 + (2592)*u^7 + (-5184)*u^8) * h

private def rawW (q u : ℝ) : ℝ :=
  rawB q u + rawX q u*rawA q u

private def redW (q u : ℝ) : ℝ :=
  ((684*q+1188)*u + (-7260*q-12456)*u^2 + (36886*q+64284)*u^3 + (-107596*q-174200)*u^4 +
    (116115*q+167742)*u^5 + (402060*q+645696)*u^6 + (-344618*q-6168738)*u^7 +
    (3295992*q+7000776)*u^8 + (23413488*q-44435472)*u^9 + (227317536-150954336*q)*u^10 +
    (359212032*q-551379456)*u^11 + (3717342720-2172013056*q)*u^12 + (5225472000*q-9077391360)*u^13 +
    (6378061824-3654844416*q)*u^14)/48

private theorem reduceW (q u : ℝ) (h : q^2 = 3) :
    rawW q u = redW q u := by
  unfold rawW
  rw [reduceB q u h, reduceX q u h, reduceA q u h]
  unfold redW redB redX redA
  linear_combination
    ((24)*u^3 + (-100)*u^4 + (46)*u^5 + (-4294)*u^6 + (-5614)*u^7 + (-119719)*u^8 + (324696)*u^9 +
      (-717588)*u^10 + (1732320)*u^11 + (10692000)*u^12 + (-11819520)*u^13 + (-150418944)*u^14 +
      (358318080)*u^15 + (-214990848)*u^16)/2 * h

private def rawV (q u : ℝ) : ℝ :=
  8*rawS q u*(1-rate q*u^2)*bound q u

private def redV (q u : ℝ) : ℝ :=
  ((360) + (1080*q-1440)*u + (63620-40140*q)*u^2 + (585466-329874*q)*u^3 + (1093878-630636*q)*u^4 +
    (19885249-11565081*q)*u^5 + (16914180*q-28877268)*u^6 + (80798988*q-140533608)*u^7 +
    (251633664-145484928*q)*u^8 + (2889645840*q-5002287408)*u^9 + (12162089088-7024703616*q)*u^10 +
    (87899904*q-146499840)*u^11)/45

private theorem reduceV (q u : ℝ) (h : q^2 = 3) :
    rawV q u = redV q u := by
  unfold rawV
  rw [reduceS q u h]
  unfold redV redS bound rate
  linear_combination
    ((-360) + (3600-2160*q)*u + (76990*q-65520)*u^2 + (12960*q^2-299320*q+399036)*u^3 +
      (-448980*q^2+785940*q-49179)*u^4 + (1588560*q^2-2425696*q+4945380)*u^5 +
      (259200*q^2-6179466*q-61278)*u^6 + (-8798160*q^2+35826960*q-56896110)*u^7 +
      (31809960*q^2-83694960*q+104959368)*u^8 + (-182761920*q^2+754025976*q-1627584840)*u^9 +
      (343128960*q^2-1629916992*q+3855480768)*u^10 + (14649984*q-43949952)*u^11)/45 * h

private def rawJ (q u : ℝ) : ℝ :=
  (rawH q u)^3

private def redJ (q u : ℝ) : ℝ :=
  ((240*q+432) + (-1872*q-3168)*u + (3984*q+7704)*u^2 + (12696*q+25280)*u^3 + (-138426*q-230058)*u^4
    + (453528*q+785058)*u^5 + (-477588*q-875313)*u^6 + (-2047608*q-4508688)*u^7 +
    (13828500*q+23189148)*u^8 + (-36636384*q-59773600)*u^9 + (37266336*q+87504768)*u^10 +
    (37946880*q+99802368)*u^11 + (-459333504*q-549922176)*u^12 + (1606210560*q+982637568)*u^13 +
    (-1401919488*q-4537202688)*u^14 + (10439000064-644972544*q)*u^15 +
    (9244606464-10534551552*q)*u^16 + (36118462464*q-56757583872)*u^17 +
    (51597803520-30958682112*q)*u^18)/8

private theorem reduceJ (q u : ℝ) (h : q^2 = 3) :
    rawJ q u = redJ q u := by
  unfold rawJ
  rw [reduceH q u h]
  unfold redJ redH
  linear_combination
    ((2*q+18) + (-24*q-174)*u + (60*q+357)*u^2 + (280*q+1488)*u^3 + (-1716*q-11616)*u^4 +
      (5376*q+44856)*u^5 + (-19776*q-77952)*u^6 + (11712*q-117936)*u^7 + (268200*q+1188720)*u^8 +
      (-1113248*q-5205576)*u^9 + (2878128*q+12819348)*u^10 + (-6838560*q-3521664)*u^11 +
      (2079216*q-52950672)*u^12 + (56329344*q+162269568)*u^13 + (-212937984*q-451816704)*u^14 +
      (546435072*q+653930496)*u^15 + (1101828096-1263071232*q)*u^16 + (1934917632*q-4514807808)*u^17
      + (3869835264-1289945088*q)*u^18)/2 * h

private def rawT (q u : ℝ) : ℝ :=
  rawV q u*rawW q u - rawJ q u*rawA q u

private def redT (q u : ℝ) : ℝ :=
  ((5144400-2077224*q)*u^4 + (16735938-25587446*q)*u^5 + (686166562-269368928*q)*u^6 +
    (2589889244-2089958309*q)*u^7 + (404931263*q+2701793739)*u^8 + (66074334488*q-124519397149)*u^9
    + (1168407591932*q-1995838941531)*u^10 + (4054380712590*q-7049580586806)*u^11 +
    (32906045566862*q-57350844167688)*u^12 + (115128610310592-64899037569384*q)*u^13 +
    (75420287615580*q-141356784657612)*u^14 + (6160767242720976-3541799373652368*q)*u^15 +
    (169936751814048-115558671712320*q)*u^16 + (3482575335544896-2043062973321408*q)*u^17 +
    (82132438478001408-47185623819330048*q)*u^18 + (1165799359469256192*q-2020456011199868928)*u^19
    + (7938401415961890816-4581729271809626112*q)*u^20 +
    (16780210825553068032*q-29068421064588066816)*u^21 +
    (92548478452600406016-53429760078046101504*q)*u^22 +
    (82238557662176477184*q-142446810852298063872)*u^23 +
    (78090036730197442560-45082864689365385216*q)*u^24 +
    (166468053419163648*q-290673790713593856)*u^25 +
    (158884909987921920*q-274437571797319680)*u^26)/1080

private theorem reduceT (q u : ℝ) (h : q^2 = 3) :
    rawT q u = redT q u := by
  unfold rawT
  rw [reduceV q u h, reduceW q u h, reduceJ q u h, reduceA q u h]
  unfold redT redV redW redJ redA
  linear_combination
    ((-21600)*u + (493920)*u^2 + (-12597840)*u^3 + (38132568)*u^4 + (113369892)*u^5 +
      (-3637407476)*u^6 + (33939278136)*u^7 + (-158285158906)*u^8 + (332554276048)*u^9 +
      (812635148575)*u^10 + (-14542837454400)*u^11 + (62708064760326)*u^12 + (-193635149799824)*u^13
      + (294300320843272)*u^14 + (993691174666368)*u^15 + (-3039703201654176)*u^16 +
      (8447789405947392)*u^17 + (16922214450432)*u^18 + (-231367112612338176)*u^19 +
      (922555345144799232)*u^20 + (-3286014286779629568)*u^21 + (10302749525742649344)*u^22 +
      (-15795523374094614528)*u^23 + (8646023592586248192)*u^24 + (-34866410802905088)*u^25 +
      (-28888165452349440)*u^26)/720 * h

private def bernstein (q u : ℝ) : ℝ :=
  (428700-173102*q)*u^4*(6-25*u)^22 +
  (244152969-107999823*q)*u^5*(6-25*u)^21 +
  (68345245911-32516412609*q)*u^6*(6-25*u)^20 +
  (12489757530642-6286115660312*q)*u^7*(6-25*u)^19 +
  (1665755798066262-874283089065546*q)*u^8*(6-25*u)^18 +
  (171511248174898473-92779078345918101*q)*u^9*(6-25*u)^17 +
  (14059663054594749747-7767677423519425059*q)*u^10*(6-25*u)^16 +
  (932946532395834933432-522878484268307764080*q)*u^11*(6-25*u)^15 +
  (50469295538700072308016-28556982329996257377084*q)*u^12*(6-25*u)^14 +
  (2224050387824881277883186-1266272361995729255186422*q)*u^13*(6-25*u)^13 +
  (79059380931456759402526974-45190400295397723492632810*q)*u^14*(6-25*u)^12 +
  (2212274005633319602483128588-1267497252513809088844860384*q)*u^15*(6-25*u)^11 +
  (45950242258947616280303293044-26352982857318183840845533060*q)*u^16*(6-25*u)^10 +
  (585451293425408649279974270778-335329128001886323921000870794*q)*u^17*(6-25*u)^9 +
  (488666549553050248199003837466*q-787302385574525608297001475186)*u^18*(6-25*u)^8 +
  (147276439628947954487987208274416*q-254466619426791541260173890596744)*u^19*(6-25*u)^7 +
  (4090937304943743210911175386974794*q-7080334630915987739789744428585692)*u^20*(6-25*u)^6 +
  (68328525455057231030153939583048021*q-118311506057835814772537180549925723)*u^21*(6-25*u)^5 +
  (776690165713157143495188811246317403*q-1345071405098009170278878954006793237)*u^22*(6-25*u)^4 +
  (6042972487794218468062781085427038072*q-10465987066271847044688690863428213326)*u^23*(6-25*u)^3 +
  (30756660362878186887598540623594105582*q-53270228901883719836159917807407024570)*u^24*(6-25*u)^2 +
  (91915075851794738343381443232787389199*q-159199153387375294822072223342931345603)*u^25*(6-25*u)^1 +
  (121714805291626708650746406453222992985*q-210815563239565636718847329203346036865)*u^26*(6-25*u)^0

private theorem bernstein_eq (q u : ℝ) : 11845953345804042240*redT q u = bernstein q u := by
  unfold redT bernstein
  ring

private theorem bernstein_pos (q u : ℝ) (hl : 173205/100000 < q) (hr : q < 173206/100000)
    (hu : 0 < u) (h6 : u ≤ 6/25) : 0 < bernstein q u := by
  have hx : 0 ≤ 6-25*u := by linarith only [h6]
  have c0 : 0 < 428700-173102*q := by
    linarith only [hl, hr]
  have c1 : 0 < 244152969-107999823*q := by
    linarith only [hl, hr]
  have c2 : 0 < 68345245911-32516412609*q := by
    linarith only [hl, hr]
  have c3 : 0 < 12489757530642-6286115660312*q := by
    linarith only [hl, hr]
  have c4 : 0 < 1665755798066262-874283089065546*q := by
    linarith only [hl, hr]
  have c5 : 0 < 171511248174898473-92779078345918101*q := by
    linarith only [hl, hr]
  have c6 : 0 < 14059663054594749747-7767677423519425059*q := by
    linarith only [hl, hr]
  have c7 : 0 < 932946532395834933432-522878484268307764080*q := by
    linarith only [hl, hr]
  have c8 : 0 < 50469295538700072308016-28556982329996257377084*q := by
    linarith only [hl, hr]
  have c9 : 0 < 2224050387824881277883186-1266272361995729255186422*q := by
    linarith only [hl, hr]
  have c10 : 0 < 79059380931456759402526974-45190400295397723492632810*q := by
    linarith only [hl, hr]
  have c11 : 0 < 2212274005633319602483128588-1267497252513809088844860384*q := by
    linarith only [hl, hr]
  have c12 : 0 < 45950242258947616280303293044-26352982857318183840845533060*q := by
    linarith only [hl, hr]
  have c13 : 0 < 585451293425408649279974270778-335329128001886323921000870794*q := by
    linarith only [hl, hr]
  have c14 : 0 < 488666549553050248199003837466*q-787302385574525608297001475186 := by
    linarith only [hl, hr]
  have c15 : 0 < 147276439628947954487987208274416*q-254466619426791541260173890596744 := by
    linarith only [hl, hr]
  have c16 : 0 < 4090937304943743210911175386974794*q-7080334630915987739789744428585692 := by
    linarith only [hl, hr]
  have c17 : 0 < 68328525455057231030153939583048021*q-118311506057835814772537180549925723 := by
    linarith only [hl, hr]
  have c18 : 0 < 776690165713157143495188811246317403*q-1345071405098009170278878954006793237 := by
    linarith only [hl, hr]
  have c19 : 0 < 6042972487794218468062781085427038072*q-10465987066271847044688690863428213326 := by
    linarith only [hl, hr]
  have c20 : 0 < 30756660362878186887598540623594105582*q-53270228901883719836159917807407024570 := by
    linarith only [hl, hr]
  have c21 : 0 < 91915075851794738343381443232787389199*q-159199153387375294822072223342931345603 := by
    linarith only [hl, hr]
  have c22 : 0 < 121714805291626708650746406453222992985*q-210815563239565636718847329203346036865 := by
    linarith only [hl, hr]
  unfold bernstein
  positivity

theorem certificate (q u : ℝ) (hs : q^2 = 3) (hl : 173205/100000 < q)
    (hr : q < 173206/100000) (hu : 0 < u) (h6 : u ≤ 6/25) :
    let r := rate q*u^2
    let b := center q u
    let v := heightSq q u
    let z := shift q u
    let H := 2*S r b v + (1-r)
    H^3*numA r b v z < 8*S r b v*(1-r)*(numB r b v z + r*H*numA r b v z)*bound q u := by
  have hp := bernstein_pos q u hl hr hu h6
  rw [← bernstein_eq, ← reduceT q u hs] at hp
  have ht : 0 < rawT q u := pos_of_mul_pos_right hp (by norm_num)
  dsimp only
  apply sub_pos.mp
  rw [mul_right_comm (8 * _ * _)]
  exact ht

end Cert
end HHS.RefinedPeak.High
end
end

/-! ## RefinedHigh -/
section
/-! A finite-degree upper bound with an explicit term of order N^(-3/2). -/

noncomputable section
namespace HHS.RefinedPeak.High

private lemma sqrt_three_bounds :
    (173205:ℝ)/100000 < Real.sqrt 3 ∧ Real.sqrt 3 < (173206:ℝ)/100000 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hp := Real.sqrt_nonneg 3
  constructor <;> nlinarith only [hs,hp]

private lemma admissible (q u : ℝ) (hl : 173205/100000 < q) (hr : q < 173206/100000)
    (hu : 0 < u) (h6 : u ≤ 6/25) :
    0 < heightSq q u ∧ 0 < (center q u)^2 - heightSq q u ∧ 0 < shift q u := by
  have hb : 9/10 < center q u := by
    unfold center
    have hqu : 0 ≤ (1-q/2)*u := mul_nonneg (by linarith only [hr]) hu.le
    linarith only [hl, hqu, sq_nonneg (u-1/4)]
  have hz : 0 < shift q u := by
    have hc : 0 < 2*q/3-1 := by linarith only [hl]
    have hb0 : 0 < center q u := by linarith only [hb]
    unfold shift
    positivity
  have ha : 0 < (1+q)/2 := by linarith only [hl]
  have ha2 : ((1+q)/2)^2 ≤ 2 := by nlinarith only [ha, hr]
  have hv : 0 < 1-4*u+8*u^2 := by linarith only [sq_nonneg (u-1/4)]
  have hv1 : 1-4*u+8*u^2 ≤ 1 := by nlinarith only [hu,h6]
  have hv2 : heightSq q u ≤ 1/2 := by
    unfold heightSq
    calc
      _ ≤ (2*(6/25))*1 := mul_le_mul (mul_le_mul ha2 h6 hu.le (by norm_num))
        hv1 hv.le (by norm_num)
      _ ≤ 1/2 := by norm_num
  refine ⟨?_, ?_, hz⟩
  · unfold heightSq
    positivity
  · nlinarith only [hb, hv2]

private lemma denominator_pos (r b v z : ℝ) (hr : 0 < r) (hr4 : r ≤ 1/4) (hv : 0 < v) :
    let H := 2*S r b v + (1-r)
    0 < 8*S r b v*(1-r)*(numB r b v z + r*H*numA r b v z) := by
  have hw : 0 < 1-r := by linarith only [hr4]
  have hc : 0 < 1-2*r := by linarith only [hr4]
  have hg : 0 < 1-3*r := by linarith only [hr4]
  have ha : 0 < numA r b v z := by
    rw [show numA r b v z =
      2*(1-r)*v + 4*r^2*b^2 + 2*(1-3*r)*(1-2*r)*(z-b)^2 +
        r*(1-3*r)*(z-2*b)^2 by unfold numA; ring]
    positivity
  have hb : 0 ≤ numB r b v z := by unfold numB; positivity
  have hs : 0 < S r b v := by unfold S; positivity
  dsimp only
  positivity

private lemma parameter_bounds (q N : ℝ) (hl : 173205/100000 < q) (hN : 4 ≤ N) :
    let u := (Real.sqrt (rate q*N))⁻¹
    0 < u ∧ u ≤ 6/25 ∧ rate q*u^2 = N⁻¹ ∧
      bound q u < (4-2*q)*(1+Real.sqrt (rate q/N)) +
        (6619*q-11443)/(108*N) + 5/(4*N*Real.sqrt N) := by
  let M := rate q
  let u := (Real.sqrt (M*N))⁻¹
  have hM : 439/100 < M := by unfold M rate; linarith only [hl]
  have hm : 0 < M := by linarith only [hM]
  have hn : 0 < N := by linarith only [hN]
  have hu : 0 < u := by unfold u; positivity
  have hs0 := Real.sq_sqrt (show 0 ≤ M*N by positivity)
  have ht : 25/6 ≤ Real.sqrt (M*N) := by
    nlinarith only [Real.sqrt_nonneg (M*N), hs0, mul_le_mul hM.le hN (by norm_num) hm.le]
  have h6 : u ≤ 6/25 := by
    unfold u
    rw [← one_div]
    exact (one_div_le_one_div_of_le (by norm_num) ht).trans (by norm_num)
  have hr : M*u^2 = N⁻¹ := by
    unfold u
    rw [inv_pow, hs0]
    field_simp
  have hmu : M*u = Real.sqrt (M/N) := by
    have heq : (M*u)^2 = M/N := by
      rw [mul_pow, pow_two M, mul_assoc, hr, div_eq_mul_inv]
    exact (Real.sqrt_sq (show 0 ≤ M*u by positivity)).symm.trans (congrArg Real.sqrt heq)
  have huN : u*Real.sqrt N < 75/157 := by
    have he : M*(u*Real.sqrt N)^2 = 1 := by
      rw [mul_pow, Real.sq_sqrt hn.le, ← mul_assoc, hr, inv_mul_cancel₀ hn.ne']
    nlinarith only [he, mul_le_mul_of_nonneg_right hM.le (sq_nonneg (u*Real.sqrt N))]
  refine ⟨hu, h6, hr, ?_⟩
  change (4-2*q)*(1+M*u) + M*u^2*((6619*q-11443)/108 + 157/60*u) <
    (4-2*q)*(1+Real.sqrt (M/N)) + (6619*q-11443)/(108*N) + 5/(4*N*Real.sqrt N)
  rw [hmu, hr]
  have hlast : 157/60*u/N < 5/(4*N*Real.sqrt N) := by
    have hsn : 0 < Real.sqrt N := by positivity
    field_simp
    linarith only [huN]
  calc
    _ = (4-2*q)*(1+Real.sqrt (M/N)) + (6619*q-11443)/(108*N) + 157/60*u/N := by ring
    _ < _ := add_lt_add_of_le_of_lt le_rfl hlast

/-- All admissible two-coefficient tests imply this strict bound for every degree at least four. -/
theorem trial_upper_high (m : ℕ) (k : ℝ) (h : HHS.RefinedPeak.trialBounds m k) :
    let N : ℝ := ((m+4:ℕ):ℝ)
    N*k < (4-2*Real.sqrt 3)*(1+Real.sqrt (6*(Real.sqrt 3-1)/N)) +
      (6619*Real.sqrt 3-11443)/(108*N) + 5/(4*N*Real.sqrt N) := by
  let N : ℝ := ((m+4:ℕ):ℝ)
  let q := Real.sqrt 3
  let u := (Real.sqrt (rate q*N))⁻¹
  have hN : 4 ≤ N := by unfold N; exact_mod_cast (show 4 ≤ m+4 by omega)
  obtain ⟨hl,hr⟩ := sqrt_three_bounds
  obtain ⟨hu,h6,hratio,hupper⟩ := parameter_bounds q N hl hN
  obtain ⟨hv,hP,hz⟩ := admissible q u hl hr hu h6
  have hp := Cert.certificate q u (Real.sq_sqrt (by norm_num)) hl hr hu h6
  have htrial := h (center q u) (Real.sqrt (heightSq q u)) (shift q u)
    (Real.sqrt_pos_of_pos hv) (by rw [Real.sq_sqrt hv.le]; exact hP) hz
  have he : ratio m = rate q*u^2 := hratio.symm
  dsimp only at htrial hp
  rw [Real.sq_sqrt hv.le, he] at htrial
  have hpos : 0 < rate q*u^2 := by
    rw [← he, ratio]
    positivity
  have hsmall : rate q*u^2 ≤ 1/4 := by
    rw [← he, ratio, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hN
  have hden := denominator_pos _ (center q u) _ (shift q u) hpos hsmall hv
  have hk : N*k < bound q u := lt_of_mul_lt_mul_left (htrial.trans_lt hp) hden.le
  exact hk.trans hupper

end HHS.RefinedPeak.High
end
end

/-! ## RefinedEnvelope -/
section
/-! The three-term upper bound, with a strict smaller remainder above degree three. -/
noncomputable section
open FiniteFree
namespace HHS
open RefinedPeak
variable {n : ℕ}

theorem finite_upper_high (hn : 4 ≤ n) :
    (n:ℝ)*best n < envelopeThree n + 5/(4*(n:ℝ)*Real.sqrt n) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := High.trial_upper_high m (best (m+4))
    (trial_of_stability m _ (best_greatest (by omega)).1)
  dsimp only at h
  unfold envelopeThree mainTwo thirdCoeff
  rw [show (6619*Real.sqrt 3-11443)/108/((m+4:ℕ):ℝ) =
      (6619*Real.sqrt 3-11443)/(108*((m+4:ℕ):ℝ)) by ring]
  exact h

theorem third_strict (hn : 4 ≤ n) :
    (n:ℝ)*Real.sqrt n*((n:ℝ)*best n - envelopeThree n) < cubicRemainderThree := by
  have he := finite_upper_high hn
  rw [← sub_lt_iff_lt_add', lt_div_iff₀ (by positivity)] at he
  linarith only [he,third_threshold]

theorem third_equality (hn : 3 ≤ n) :
    (n:ℝ)*Real.sqrt n*((n:ℝ)*best n - envelopeThree n) = cubicRemainderThree ↔ n = 3 := by
  constructor
  · intro h
    by_contra hn'
    exact (third_strict (by omega : 4 ≤ n)).ne h
  · rintro rfl
    push_cast
    exact third_cubic

theorem remainder_three_greatest :
    IsGreatest ((fun n : ℕ ↦ (n:ℝ)*Real.sqrt n*((n:ℝ)*best n - envelopeThree n))
      '' Set.Ici (3:ℕ)) cubicRemainderThree := by
  constructor
  · exact ⟨3,Set.mem_Ici.mpr le_rfl,(third_equality (by decide : 3 ≤ 3)).mpr rfl⟩
  · rintro _ ⟨n,hn,rfl⟩
    change 3 ≤ n at hn
    rcases hn.eq_or_lt with h|h
    · exact ((third_equality hn).mpr h.symm).le
    · exact (third_strict h).le

end HHS
end
end
