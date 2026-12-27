import SharpStability

/-! # A positive lower bound for the scaled finite-degree gap -/

/-! ## EffectiveBridge -/
section
/-! Reducing stability to unit total input energy and unit dual slope energy.
    Dilation acts on the base point. Scaling the observation handles the slope. -/

noncomputable section
open Finset FiniteFree
open scoped BigOperators
namespace HHS.Effective
variable {n : ℕ}

namespace NormalizeAux

def UnitTest (n : ℕ) (k : ℝ) : Prop :=
  ∀ (a b : Vec n) (φ : Obs), Centered a → Centered b → 0 < sq b → sq b ≤ sq a →
    sq a + sq b = 1 → Centered (obsOut a b φ) →
    dot a (obsSlope a b φ) + dot b (obsSlope b a φ) = 0 →
    sq (obsSlope a b φ) + sq (obsSlope b a φ) = 1 →
    1 ≤ (1 - k*(4*sq a*sq b)) * sq (obsOut a b φ)

lemma sq_scale (c : ℝ) (a : Vec n) : sq (c • a) = c^2 * sq a := by
  simp only [sq, Pi.smul_apply, smul_eq_mul, mul_pow, mul_sum]

lemma center_scale (c : ℝ) {a : Vec n} (ha : Centered a) : Centered (c • a) := by
  unfold Centered at ha ⊢
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, ha, mul_zero]

lemma dot_scale (c : ℝ) (a b : Vec n) : dot (c • a) b = c * dot a b := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc]

lemma injective_scale {a : Vec n} (ha : Function.Injective a) {t : ℝ} (ht : 0 < t) :
    Function.Injective (t • a) := by
  intro i j hij
  exact ha (mul_left_cancel₀ ht.ne' hij)

lemma scale_velocity {a : Vec n} (ha : Function.Injective a) (b u v : Vec n) {t : ℝ}
    (ht : 0 < t) :
    jacobian (t • a) (t • b) (u,v) = jacobian a b (u,v) := by
  have h₁ := hasDerivAt_rootMap_line (simpleRooted_conv_of_injective_left ha b) u v
  have h₂ := hasDerivAt_rootMap_line
    (simpleRooted_conv_of_injective_left (injective_scale ha ht) (t • b)) (t • u) (t • v)
  have h : t • jacobian (t • a) (t • b) (u,v) = t • jacobian a b (u,v) := by
    rw [← map_smul]
    apply h₂.unique
    refine (h₁.const_smul t).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Pi.smul_apply, ← rootMap_smul ht.le, smul_add, smul_add, smul_comm t x, smul_comm t x]
  funext i
  exact mul_left_cancel₀ ht.ne' (congrFun h i)

lemma symmetric {k : ℝ} (htest : UnitTest n k) (a b : Vec n) (φ : Obs)
    (ha : Centered a) (hb : Centered b) (ha' : 0 < sq a) (hb' : 0 < sq b)
    (h1 : sq a + sq b = 1) (hf : Centered (obsOut a b φ))
    (hd : dot a (obsSlope a b φ) + dot b (obsSlope b a φ) = 0)
    (hN : sq (obsSlope a b φ) + sq (obsSlope b a φ) = 1) :
    1 ≤ (1 - k*(4*sq a*sq b)) * sq (obsOut a b φ) := by
  rcases le_total (sq b) (sq a) with h | h
  · exact htest a b φ ha hb hb' h h1 hf hd hN
  have hout : obsOut b a φ = obsOut a b φ := by unfold obsOut; rw [rootMap_comm b a]
  have ht := htest b a φ hb ha ha' h ((add_comm _ _).trans h1) (by rwa [hout])
    ((add_comm _ _).trans hd) ((add_comm _ _).trans hN)
  rwa [hout, mul_right_comm (4:ℝ)] at ht

lemma dual {k : ℝ} (hk : k ≤ 1) (htest : UnitTest n k) (a b : Vec n) (φ : Obs)
    (ha : Centered a) (hb : Centered b) (ha' : 0 < sq a) (hb' : 0 < sq b)
    (h1 : sq a + sq b = 1) (hf : Centered (obsOut a b φ))
    (hd : dot a (obsSlope a b φ) + dot b (obsSlope b a φ) = 0) :
    sq (obsSlope a b φ) + sq (obsSlope b a φ) ≤
      (1 - k*(4*sq a*sq b)) * sq (obsOut a b φ) := by
  let N := sq (obsSlope a b φ) + sq (obsSlope b a φ)
  have hn : 0 ≤ N := add_nonneg (Bridge.sq_nonneg_vec _) (Bridge.sq_nonneg_vec _)
  rcases hn.eq_or_lt with hz | hN
  · rw [← show 0 = sq (obsSlope a b φ) + sq (obsSlope b a φ) from hz]
    apply mul_nonneg _ (Bridge.sq_nonneg_vec _)
    apply sub_nonneg.mpr
    exact (mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ 4*sq a*sq b)).trans
      (by nlinarith only [sq_nonneg (sq a-sq b), congrArg (fun x : ℝ ↦ x^2) h1])
  let t := (Real.sqrt N)⁻¹
  have ht : 0 < t := by unfold t; positivity
  have htN : t^2 * N = 1 := by
    unfold t
    rw [inv_pow, Real.sq_sqrt hn, inv_mul_cancel₀ hN.ne']
  have hout : obsOut a b (t • φ) = t • obsOut a b φ := rfl
  have hs (x y : Vec n) : obsSlope x y (t • φ) = t • obsSlope x y φ := rfl
  have hcent : Centered (obsOut a b (t • φ)) := center_scale t hf
  have hdot : dot a (obsSlope a b (t • φ)) + dot b (obsSlope b a (t • φ)) = 0 := by
    rw [hs, hs, Bridge.dot_symm a, Bridge.dot_symm b, dot_scale, dot_scale,
      Bridge.dot_symm _ a, Bridge.dot_symm _ b, ← mul_add,hd,mul_zero]
  have hsq : sq (obsSlope a b (t • φ)) + sq (obsSlope b a (t • φ)) = 1 := by
    rw [hs, hs, sq_scale, sq_scale, ← mul_add]
    exact htN
  have ht' := symmetric htest a b (t • φ) ha hb ha' hb' h1 hcent hdot hsq
  rw [hout,sq_scale,mul_left_comm _ (t^2)] at ht'
  exact le_of_mul_le_mul_left (htN.le.trans ht') (by positivity : 0 < t^2)

lemma lift {k : ℝ} (hk : k ≤ 1) (htest : UnitTest n k) (a b : Vec n)
    (hi : Function.Injective a) (ha : Centered a) (hb : Centered b)
    (ha' : 0 < sq a) (hb' : 0 < sq b) (u v f : Vec n)
    (hf : Centered f) (hf' : dot (rootMap a b) f = 0) :
    ∃ x y : Vec n, dot f (jacobian a b (u,v)) = dot u x + dot v y ∧
      dot a x + dot b y = 0 ∧
      sq x + sq y ≤ (1 - k * (4 * sq a * sq b / (sq a + sq b)^2)) * sq f := by
  let t := (Real.sqrt (sq a + sq b))⁻¹
  have ht : 0 < t := by unfold t; positivity
  have hs : t^2 = (sq a + sq b)⁻¹ := by
    unfold t
    rw [inv_pow, Real.sq_sqrt (by positivity)]
  have eq1 : sq (t • a) + sq (t • b) = 1 := by
    rw [sq_scale,sq_scale,← mul_add,hs,inv_mul_cancel₀ (by positivity)]
  have eq2 : 4*sq (t • a)*sq (t • b) = 4*sq a*sq b/(sq a + sq b)^2 := by
    rw [sq_scale,sq_scale,hs,div_eq_mul_inv,← inv_pow]
    ring
  let g := rootMap (t • a) (t • b)
  let φ := Bridge.interpolate g f
  have ho := simpleRooted_conv_of_injective_left (injective_scale hi ht) (t • b)
  have hout : obsOut (t • a) (t • b) φ = f :=
    funext (Bridge.interpolate_omit (strictMono_rootMap ho).injective f)
  have hd : dot (t • a) (obsSlope (t • a) (t • b) φ) +
      dot (t • b) (obsSlope (t • b) (t • a) φ) = 0 := by
    rw [obs_radial, hout, rootMap_smul ht.le, dot_scale, hf', mul_zero]
  refine ⟨obsSlope (t • a) (t • b) φ,obsSlope (t • b) (t • a) φ,?_,?_,?_⟩
  · rw [← scale_velocity hi b u v ht]
    exact Bridge.pair ho f u v
  · rw [dot_scale,dot_scale,← mul_add] at hd
    exact (mul_eq_zero.mp hd).resolve_left ht.ne'
  · have bound := dual hk htest (t • a) (t • b) φ (center_scale t ha) (center_scale t hb)
      (by rw [sq_scale]; positivity) (by rw [sq_scale]; positivity) eq1 (by rwa [hout]) hd
    rwa [hout,eq2] at bound

lemma coeff_le {k A B : ℝ} (hk : k ≤ 1) (ha : 0 < A) (hb : 0 < B) :
    k * (4*A*B/(A+B)^2) ≤ 1 := by
  refine (mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ 4*A*B/(A+B)^2)).trans ?_
  rw [one_mul, div_le_iff₀ (by positivity)]
  nlinarith only [sq_nonneg (A-B)]

end NormalizeAux

/-- A bound for the ordered, normalized dual problem suffices in the full chamber. -/
theorem of_normalized {n : ℕ} (hn : 3 ≤ n) (k : ℝ) (hk : k ≤ 1)
    (hdual : ∀ (a b : Vec n) (φ : Obs), Centered a → Centered b → 0 < sq b → sq b ≤ sq a →
      sq a + sq b = 1 → Centered (obsOut a b φ) →
      dot a (obsSlope a b φ) + dot b (obsSlope b a φ) = 0 →
      sq (obsSlope a b φ) + sq (obsSlope b a φ) = 1 →
      1 ≤ (1 - k*(4*sq a*sq b)) * sq (obsOut a b φ)) :
    FiniteFree.IsStabilityConstant n k := by
  intro α β hα hβ u v huv
  obtain ⟨hu,hv⟩ := mem_separatelyCentered.1 huv
  let a := Fintype.balance α
  let b := Fintype.balance β
  let g := rootMap a b
  let w := jacobian α β (u,v)
  have hout := simpleRooted_conv_of_injective_left hα β
  have ha : 0 < sq a := sum_sq_balance_pos hα (by omega)
  have hb : 0 < sq b := sum_sq_balance_pos hβ (by omega)
  have hge : g = Fintype.balance (rootMap α β) := rootMap_balance α β
  have hg : Centered g := by rw [hge]; exact Fintype.sum_balance _
  have hw : Centered w := by
    unfold Centered w
    rw [sum_jacobian hout, hu, hv, add_zero]
  have hm : sq g = sq a + sq b := by
    rw [hge]
    exact sum_sq_balance_sortedRoots_conv α β (realRooted_rootPoly_conv α β)
  have hp : dot g w = dot a u + dot b v := by
    rw [hge]
    exact sum_mul_balance_jacobian hout hu hv
  have hg' : 0 < sq g := by rw [hm]; exact add_pos ha hb
  have hμ : (𝔼 i, u i) = 0 := by rw [Fintype.expect_eq_sum_div_card, hu, zero_div]
  rw [← Bridge.variance_ratio hn, sqDistSplitLocus_eq huv, defect, hμ]
  simp only [zero_mul, mul_zero, add_zero]
  apply Bridge.transfer (NormalizeAux.coeff_le hk ha hb) hg hw hg' hm hp
  intro f hf hf0
  rw [show w = jacobian a b (u,v) from (Bridge.balance_velocity hα β u v).symm]
  exact NormalizeAux.lift hk hdual a b (Bridge.balance_inj hα) (Fintype.sum_balance α)
    (Fintype.sum_balance β) ha hb u v f hf hf0

end HHS.Effective
end
end

/-! ## CrossRows -/
section
/-! A direct two-row estimate for the doubly centered deletion array.
Use the same three omissions in two different orders. No derivatives of
root maps or divided differences are required, and outside indices need
a gap only from the first marked root. -/

noncomputable section
open Finset FiniteFree Polynomial
namespace HHS
namespace Cross
variable {d n : ℕ}

lemma term_le_sq (x : Vec n) (u : Fin n) : (x u)^2 ≤ sq x :=
  single_le_sum (f := fun j ↦ x j ^ 2) (fun _ _ ↦ sq_nonneg _) (mem_univ _)

lemma nonneg_sq (x : Vec n) : 0 ≤ sq x :=
  sum_nonneg fun _ _ ↦ sq_nonneg _

lemma sum_sq_le (x : Vec n) : (∑ i, x i)^2 ≤ (n:ℝ) * sq x := by
  simpa only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, sq] using
    sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin n ↦ (1:ℝ)) x

/-- Explicitly retain the labels of the surviving positions. -/
lemma enumerate (a : Vec (d+2)) {i k : Fin (d+2)} (h : i ≠ k) :
    ∃ (e : Fin d → Fin (d+2)), Function.Injective e ∧
      (∀ m, e m ≠ i ∧ e m ≠ k) ∧ Drops a i k (a ∘ e) := by
  obtain ⟨z,hz⟩ := Fin.exists_succAbove_eq (Ne.symm h)
  let e := i.succAbove ∘ z.succAbove
  have inj : Function.Injective e := Fin.succAbove_right_injective.comp
    Fin.succAbove_right_injective
  refine ⟨e, inj, ?_, ?_⟩
  · intro m
    refine ⟨Fin.succAbove_ne _ _, ?_⟩
    rw [← hz]
    exact fun he ↦ Fin.succAbove_ne z m (Fin.succAbove_right_injective he)
  have h₁ : omitRoot a i = (X - C (a k)) * rootPoly (a ∘ e) := by
    rw [omit_succ, rootPoly_eq_X_sub_C_mul (a ∘ i.succAbove) z, Function.comp_apply, hz]
    rfl
  have h₂ : omitRoot a k = (X - C (a i)) * rootPoly (a ∘ e) := by
    apply mul_left_cancel₀ (X_sub_C_ne_zero (a k))
    rw [factor_at, ← factor_at a i, h₁]
    ring
  refine ⟨h₁,h₂,?_,?_⟩
  · rw [Fin.sum_univ_succAbove a i,
      Fin.sum_univ_succAbove (fun u ↦ a (i.succAbove u)) z, hz]
    simp only [Function.comp_apply,e]
    ring
  · rw [sq, sq, Fin.sum_univ_succAbove (fun u ↦ a u ^ 2) i,
      Fin.sum_univ_succAbove (fun u ↦ a (i.succAbove u) ^ 2) z, hz]
    simp only [Function.comp_apply,e]
    ring

/-- A known linear factor in a root product can be removed by index. -/
lemma factor_index (p : Vec d) (x : ℝ) (Q : ℝ[X])
    (h : rootPoly p = (X-C x)*Q) : ∃ t : Fin d, omitRoot p t = Q := by
  have H : eval x (rootPoly p) = 0 := by rw [h]; simp
  unfold rootPoly at H
  simp only [eval_prod,eval_sub,eval_X,eval_C,prod_eq_zero_iff,sub_eq_zero] at H
  obtain ⟨t,_,ht⟩ := H
  refine ⟨t, ?_⟩
  apply mul_left_cancel₀ (X_sub_C_ne_zero (p t))
  rw [factor_at,h,ht]

/-- A triple deletion reached through the edge (i,k) is also a slope
on the edge (i,e m). The deletion lists need not have the same order. -/
lemma exchange (a : Vec (d+2)) {i k : Fin (d+2)}
    {e : Fin d → Fin (d+2)} (hp : Drops a i k (a ∘ e))
    (m : Fin d) (he : e m ≠ i) :
    ∃ t : Fin d, omitRoot (short a i (e m)) t = omitRoot (a ∘ e) m := by
  apply factor_index _ (a k)
  apply mul_left_cancel₀ (X_sub_C_ne_zero (a (e m)))
  rw [← (short_ok a he.symm).first, hp.first, ← factor_at (a ∘ e) m]
  simp only [Function.comp_apply]
  ring

/-- The centered energy plus the squared mean controls one slope. -/
def piece (a b : Vec (d+2)) (φ : Obs) : Edge (d+2) :=
  fun i k j l ↦ edgeG a b φ φ i k j l -
    ((d:ℝ)⁻¹ - ((d:ℝ)⁻¹)^2)*(dd (obsH a b φ) i k j l)^2

lemma piece_eq (a b : Vec (d+2)) (φ : Obs) (i k j l : Fin (d+2)) :
    let p := short a i k
    let q := short b j l
    let m := φ (derivative (full p q)) / (d:ℝ)
    piece a b φ i k j l = (scaleD a b i k j l)^2 *
      (sq (obsOut p q φ) - (d:ℝ)*m^2 + m^2) := by
  dsimp only
  rw [piece, edgeG_eq,edgeH_eq]
  have h (x : Vec d) : dot x x = sq x := by simp only [dot,sq,pow_two]
  rw [h]
  by_cases hd : (d:ℝ) = 0
  · simp [hd]
  field_simp
  ring

lemma one_slope (hd : 0 < d) (p q : Vec d) (φ : Obs) (t : Fin d) :
    let m := φ (derivative (full p q)) / (d:ℝ)
    (obsSlope p q φ t)^2 ≤
      2 * (sq (obsOut p q φ) - (d:ℝ)*m^2 + m^2) := by
  let m := φ (derivative (full p q)) / (d:ℝ)
  have hm : φ (derivative (full p q)) = (d:ℝ)*m :=
    (mul_div_cancel₀ _ (show (d:ℝ) ≠ 0 by positivity)).symm
  have h := shifted_energy p q φ m hm
  have h₁ := term_le_sq (shiftV (obsSlope p q φ) m) t
  have h₂ := nonneg_sq (shiftV (obsSlope q p φ) m)
  unfold shiftV at h h₁ h₂
  change _ ≤ 2 * (sq (obsOut p q φ) - (d:ℝ)*m^2 + m^2)
  linarith only [h,h₁,h₂,sq_nonneg (obsSlope p q φ t-2*m)]

lemma slope_bound (hd : 0 < d) (a b : Vec (d+2)) (φ : Obs)
    (i k j l : Fin (d+2)) (t : Fin d) :
    (scaleD a b i k j l)^2 * (obsSlope (short a i k) (short b j l) φ t)^2 ≤
      2 * piece a b φ i k j l := by
  rw [piece_eq, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (one_slope hd _ _ φ t) (sq_nonneg _)

lemma piece_nn (hd : 0 < d) (a b : Vec (d+2)) (φ : Obs)
    (i k j l : Fin (d+2)) : 0 ≤ piece a b φ i k j l := by
  have h := slope_bound hd a b φ i k j l ⟨0,hd⟩
  linarith only [le_trans (by positivity) h]

lemma scale_move (a b : Vec (d+2)) (i k h j l : Fin (d+2))
    (gap : ℝ) (hx : gap^2 ≤ (a i-a h)^2) :
    gap^2 * (scaleD a b i k j l)^2 ≤
      (a i-a k)^2 * (scaleD a b i h j l)^2 := by
  have h₀ := mul_le_mul_of_nonneg_right hx (sq_nonneg (scaleD a b i k j l))
  refine h₀.trans (le_of_eq ?_)
  unfold scaleD
  ring

lemma one_edge (hd : 0 < d) (a b : Vec (d+2)) (φ : Obs)
    (i k j l : Fin (d+2)) (hik : i ≠ k) (gap : ℝ)
    (hgap : ∀ h, h ≠ i → h ≠ k → gap^2 ≤ (a i - a h)^2) :
    gap^2 * (dd (obsH a b φ) i k j l)^2 ≤
      2 * d * (a i-a k)^2 * ∑ h, piece a b φ i h j l := by
  have hnn (h : Fin (d+2)) := piece_nn hd a b φ i h j l
  have hsum : 0 ≤ ∑ h, piece a b φ i h j l := sum_nonneg fun h _ ↦ hnn h
  by_cases hj : j = l
  · subst l
    rw [show dd (obsH a b φ) i k j j = 0 by unfold dd; ring, zero_pow (by decide : 2 ≠ 0),
      mul_zero]
    positivity
  obtain ⟨e,hinj,he,hp⟩ := enumerate a hik
  let x := obsSlope (a ∘ e) (short b j l) φ
  let z := scaleD a b i k j l
  have hs : ∑ m, (gap^2*z^2 * (x m)^2) ≤
      ∑ h, (2 * (a i-a k)^2 * piece a b φ i h j l) := by
    apply sum_le_sum_of_injOn e hinj.injOn (subset_univ _)
    · intro m _
      have hu := scale_move a b i k (e m) j l gap (hgap (e m) (he m).1 (he m).2)
      obtain ⟨t,ht⟩ := exchange a hp m (he m).1
      have hx : x m = obsSlope (short a i (e m)) (short b j l) φ t := by
        unfold x obsSlope slopeP
        rw [ht]
      have hv := slope_bound hd a b φ i (e m) j l t
      rw [← hx] at hv
      refine (mul_le_mul_of_nonneg_right hu (sq_nonneg (x m))).trans ?_
      rw [mul_assoc]
      refine (mul_le_mul_of_nonneg_left hv (sq_nonneg _)).trans (le_of_eq ?_)
      ring
    · intro h _ _
      exact mul_nonneg (by positivity) (hnn h)
  rw [← mul_sum, ← mul_sum] at hs
  rw [dd_obsH hp (short_ok b hj), ← sum_obsSlope]
  change gap^2 * (z * ∑ m, x m)^2 ≤ _
  rw [mul_pow, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_left (sum_sq_le x) (by positivity : 0 ≤ gap^2*z^2)).trans ?_
  unfold sq
  linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) d)]

lemma ordered_row (H : Mat n) (hh : Bal H) (i k : Fin n) :
    (∑ j, ∑ l, (dd H i k j l)^2) =
      2*(n:ℝ)*sq (fun j ↦ H i j-H k j) := by
  let x : Vec n := fun j ↦ H i j - H k j
  have hz : (∑ j, x j) = 0 := by
    simp only [x,sum_sub_distrib,hh.1,sub_zero]
  have e (j l : Fin n) : (dd H i k j l)^2 = (x j)^2+(x l)^2-2*(x j*x l) := by
    unfold dd x
    ring
  change _ = 2*(n:ℝ)*sq x
  simp only [e,sq,sum_add_distrib,sum_sub_distrib,← mul_sum,hz,mul_zero,
    sub_zero,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

lemma row_sum (hd : 0 < d) (a b : Vec (d+2)) (φ : Obs)
    (hf : Centered (obsOut a b φ)) (i k : Fin (d+2)) (hik : i ≠ k)
    (gap : ℝ) (hgap : ∀ h, h ≠ i → h ≠ k → gap^2 ≤ (a i - a h)^2) :
    gap^2 * (2*((d+2:ℕ):ℝ)*sq (fun j ↦ theta a b φ i j - theta a b φ k j)) ≤
      2*d*(a i-a k)^2*es (piece a b φ) := by
  have hdd (j l) : dd (theta a b φ) i k j l = dd (obsH a b φ) i k j l :=
    congrFun (congrFun (congrFun (congrFun (diff_theta a b φ) i) k) j) l
  have h := sum_le_sum (s := univ) fun j _ ↦
    sum_le_sum (s := univ) fun l _ ↦ one_edge hd a b φ i k j l hik gap hgap
  simp only [← mul_sum,← hdd, ordered_row _ (theta_bal a b φ hf)] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have e : (∑ j, ∑ l, ∑ h, piece a b φ i h j l) =
      ∑ h, ∑ j, ∑ l, piece a b φ i h j l := by
    rw [sum_comm (f := fun h j ↦ ∑ l, piece a b φ i h j l)]
    exact sum_congr rfl fun j _ ↦ sum_comm
  rw [e]
  exact single_le_sum (f := fun u ↦ ∑ h, ∑ j, ∑ l, piece a b φ u h j l)
    (fun u _ ↦ sum_nonneg fun h _ ↦ sum_nonneg fun j _ ↦ sum_nonneg
       fun l _ ↦ piece_nn hd a b φ u h j l) (mem_univ i)

end Cross
end HHS
end
end

/-! ## CrossEdge -/
section
/-! Marginalized edge energy and the unsquared mixed pairing.
The public interfaces in this file work in every degree n >= 3. -/

noncomputable section
open Finset FiniteFree Polynomial
namespace HHS.Cross
variable {d n : ℕ}

def loss (a b : Vec n) (φ : Obs) : ℝ :=
  sq (obsOut a b φ) - (sq (obsSlope a b φ) + sq (obsSlope b a φ))

def tail (a b : Vec n) (φ : Obs) : ℝ :=
  loss a b φ - (1/(n:ℝ) + 1/((n:ℝ)-2)) * msq (theta a b φ)

def raw (a b : Vec n) (Z : Mat n) : Mat n :=
  fun i j ↦ (b j-a i)*Z i j

lemma piece_total (a b : Vec (d+2)) (φ : Obs) (hf : Centered (obsOut a b φ)) :
    es (piece a b φ) =
      4*((d+2:ℕ):ℝ)^2*(tail a b φ + msq (theta a b φ)/(d:ℝ)^2) := by
  have h := dd_theta a b φ hf
  simp only [edot,diff,← pow_two] at h
  unfold piece
  rw [es_sub, es_mul,h,energy_eq,theta_energy _ _ _ hf]
  unfold tail loss
  rw [show ((d+2:ℕ):ℝ)-2 = (d:ℝ) by push_cast; ring]
  have hn : ((d+2:ℕ):ℝ) ≠ 0 := by positivity
  simp only [div_eq_mul_inv,inv_pow]
  linear_combination (norm := ring) 4*((d+2:ℕ):ℝ)*msq (theta a b φ) *
    (mul_inv_cancel₀ hn)

/-- One gap to the rest of the first input controls a two-row contrast. -/
theorem row_bound (hn : 3 ≤ n) (a b : Vec n) (φ : Obs)
    (hf : Centered (obsOut a b φ)) (i k : Fin n) (hik : i ≠ k)
    (gap : ℝ) (hgap : ∀ h, h ≠ i → h ≠ k → gap^2 ≤ (a i - a h)^2) :
    gap^2 * sq (fun j ↦ theta a b φ i j - theta a b φ k j) ≤
      4*(n:ℝ)*(n-2)*(a i-a k)^2*
       (tail a b φ + msq (theta a b φ)/((n:ℝ)-2)^2) := by
  match n with
  | 0 | 1 => omega
  | d+2 =>
    have h := row_sum (d := d) (by omega) a b φ hf i k hik gap hgap
    rw [piece_total _ _ _ hf] at h
    rw [show ((d+2:ℕ):ℝ)-2 = (d:ℝ) by push_cast; ring]
    apply le_of_mul_le_mul_left _ (show 0 < 2*((d+2:ℕ):ℝ) by positivity)
    linear_combination h

private lemma reduce_local {P S N d t D X T Q L R : ℝ}
    (hN : 0 < N) (hd : 0 < d)
    (h : 2*t*(4*N^2*(P-S)) - 2*t/d*(4*N^2*S) ≤
        t^2*(4*N^2*D-4*N*X) - t^2/d*(4*N^2*X) +
          (4*N^2*(T*Q-L-R)-4*N*T*Q))
    (hT : 0 ≤ T) (hQ : 0 ≤ Q) (hL : 0 ≤ L) (hR : 0 ≤ R) :
    2*t*(P-(1+1/d)*S) ≤ t^2*(D-(1/N+1/d)*X) + T*Q := by
  have hp : 0 ≤ L+R+T*Q/N := by positivity
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ 1/(4*N^2) by positivity)
  linear_combination (norm := (field_simp; ring_nf; exact le_rfl)) h' + hp

/-- A raw outer-product test can be used in the mixed estimate. -/
theorem mixed_tail (hn : 3 ≤ n) {a b : Vec n} (ha : Centered a) (hb : Centered b)
    (φ : Obs) (hf : Centered (obsOut a b φ)) (Z : Mat n) (hz : Bal Z) (t : ℝ) :
    2*t*(innerM (wedge a b (obsSlope a b φ) (obsSlope b a φ)) Z -
      (1+1/((n:ℝ)-2))*innerM (theta a b φ) (raw a b Z)) ≤
       t^2*tail a b φ + (sq a+sq b)*msq Z := by
  match n with
  | 0 | 1 => omega
  | d+2 =>
    have hd : 0 < d := by omega
    have h := add_local hd ha hb φ t Z
    rw [dd_mixed _ _ _ _ hf hz, dd_weighted _ _ _ _ ha hb hf hz, energy_eq,
      theta_energy _ _ _ hf, dd_theta _ _ _ hf, es_rest _ _ _ hz,
      innerM_projGap _ _ _ _ (theta_bal a b φ hf)] at h
    rw [show 4*((d+2:ℕ):ℝ)^2*sq (obsOut a b φ) -
        4*((d+2:ℕ):ℝ)*(msq (theta a b φ) + ((d+2:ℕ):ℝ)*
          (sq (obsSlope a b φ) + sq (obsSlope b a φ))) =
        4*((d+2:ℕ):ℝ)^2 * loss a b φ - 4*((d+2:ℕ):ℝ)*msq (theta a b φ)
          by unfold loss; ring] at h
    unfold tail
    rw [show ((d+2:ℕ):ℝ)-2 = (d:ℝ) by push_cast; ring]
    exact reduce_local (N := ((d+2:ℕ):ℝ)) (d := (d:ℝ)) (by positivity) (by positivity)
      h (add_nonneg (nonneg_sq _) (nonneg_sq _)) (msq_nonneg _) (msq_nonneg _) (msq_nonneg _)

theorem tail_nn (hn : 3 ≤ n) {a b : Vec n} (ha : Centered a) (hb : Centered b)
    (φ : Obs) (hf : Centered (obsOut a b φ)) : 0 ≤ tail a b φ := by
  have hz : Bal (0 : Mat n) := by constructor <;> intro i <;> simp
  have h := mixed_tail hn ha hb φ hf 0 hz 1
  simpa [innerM,raw,msq] using h

end HHS.Cross
end
end

/-! ## CrossWindow -/
section
/-! One Young parameter gives the whole first reduction.
The affine envelope for r+rs/3 is tangent at r=4/5. -/
noncomputable section
namespace HHS.Cross

def et : ℝ := Real.sqrt 3 - 1
def pivot : ℝ := (3+Real.sqrt 3)/6
def eps (n : ℕ) : ℝ := (1000000*Real.sqrt n)⁻¹

lemma sqrt3 : (1.732:ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 1.733 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have p := Real.sqrt_nonneg 3
  constructor <;> nlinarith only [h,p]

lemma K_lo : (0.933:ℝ) < K := by unfold K; linarith only [sqrt3.1]
lemma K_hi : K < (0.934:ℝ) := by unfold K; linarith only [sqrt3.2]
lemma et_lo : (0.732:ℝ) < et := by unfold et; linarith only [sqrt3.1]
lemma et_hi : et < (0.733:ℝ) := by unfold et; linarith only [sqrt3.2]
lemma et_pos : 0 < et := by linarith only [et_lo]
lemma et_inv : et⁻¹ = (Real.sqrt 3 + 1)/2 := by
  have hp := et_pos
  rw [inv_eq_one_div,div_eq_iff hp.ne']
  unfold et
  linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

lemma eps_pos {n : ℕ} (hn : 3 ≤ n) : 0 < eps n := by
  unfold eps
  positivity

lemma eps_sq {n : ℕ} (hn : 3 ≤ n) : (n:ℝ)*(eps n)^2 = 1/10^12 := by
  unfold eps
  rw [inv_pow,mul_pow,Real.sq_sqrt (by positivity)]
  have h : (n:ℝ) ≠ 0 := by positivity
  field_simp
  norm_num

lemma lead_eq {r s : ℝ} (ht : r+s=1) :
    ScalarAux.lead r s et = K - 3/2*(r-pivot)^2 := by
  rw [show s = 1-r by linarith only [ht]]
  unfold ScalarAux.lead
  rw [et_inv]
  unfold et K pivot
  linear_combination (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3))/24

lemma scalar_cut {x r s : ℝ} (hx : 3 ≤ x) (ht : r+s=1) :
    (x-1)*ScalarAux.lead r s et + (r+r*s/3)
      ≤ x*K - 1/50 - 3/10*(x-1)*(r-pivot)^2 := by
  rw [lead_eq ht,show s = 1-r by linarith only [ht]]
  have h1 : r+r*(1-r)/3 ≤ 4/5*r+16/75 := by
    linarith only [sq_nonneg (5*r-4)]
  have h2 : 1/50 + (4/5)*pivot+16/75+1/15 < K := by
    unfold K pivot
    linarith only [sqrt3.1]
  linarith only [h1,h2,sq_nonneg (6*(r-pivot)-1),
    mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg (r-pivot))]

lemma scalar_initial {x r s U V Q M : ℝ}
    (hx : 3 ≤ x) (hr : 0 < r) (hs : 0 < s) (ht : r+s=1)
    (hN : U+V=1) (hv : 0 ≤ V) (hQ : Q ≤ 1/s)
    (hc : M+1 ≤ (x-1)/2*((1+et)*((r*Q+V)/2)+(1+et⁻¹)*((s*Q+U)/2)) +
      1/2*Q+1/6) :
    2*r*s*(M+1) ≤ x*K-1/50-3/10*(x-1)*((r-pivot)^2+r*s*V) := by
  have h : 0 ≤ x-1 := by linarith only [hx]
  have hsq : 0 ≤ 1-s*Q := by linarith only [(le_div_iff₀ hs).mp hQ]
  have hpos : 0 ≤ et⁻¹ - et - 3/5 := by
    rw [et_inv]
    unfold et
    linarith only [sqrt3.2]
  have hc' := mul_le_mul_of_nonneg_left hc (show 0 ≤ 2*r*s by positivity)
  have h1 := mul_nonneg hsq
    (show 0 ≤ r + (x-1)*r*((1+et)*r+(1+et⁻¹)*s)/2 by
      have := et_pos; positivity)
  have h2 := mul_nonneg hpos (show 0 ≤ (x-1)*r*s*V/2 by positivity)
  have h3 := scalar_cut hx ht
  unfold ScalarAux.lead at h3
  rw [show U = 1-V by linarith only [hN]] at hc'
  linarith only [hc',h1,h2,h3]

/-- Scalar data left after a putative failure of the effective bound. -/
structure Window (x h r s U V t : ℝ) : Prop where
  hx : 3 ≤ x
  hp : 0 < h
  hsmall : h < 1/10^10
  hsq : x*h^2 = 1/10^12
  hfrac : 1/x < 50*h
  hr : 0.78 < r
  hr' : r < 0.80
  hs : 0.20 < s
  hs' : s < 0.22
  ht : r+s=1
  hv : 0 ≤ V
  hv' : V < 40*h
  hN : U+V=1
  htv : 2 < t/x
  htv' : t/x < 3
  heq : 2*r*s*(t/x)=K-h-2*r*s/x

lemma window_of_cut {x h r s U V t : ℝ}
    (hx : 3 ≤ x) (hp : 0 < h) (hsq : x*h^2=1/10^12)
    (hr : 0 < r) (hs : 0 < s) (ht : r+s=1)
    (hN : U+V=1) (hv : 0 ≤ V)
    (heq : 2*r*s*(t+1)=x*(K-h))
    (hcut : 1/50+3/10*(x-1)*((r-pivot)^2+r*s*V)<x*h) :
    Window x h r s U V t := by
  have hx0 : 0 < x := by linarith only [hx]
  have hx1 : 0 < x-1 := by linarith only [hx]
  have hb : 1/50 < x*h := by
    linarith only [hcut,show 0 ≤ (x-1)*((r-pivot)^2+r*s*V) by positivity]
  have hsmall : h < 1/10^10 := by
    linarith only [mul_lt_mul_of_pos_right hb hp,hsq]
  have hfrac : 1/x < 50*h := by
    rw [div_lt_iff₀ hx0]; linarith only [hb]
  have he : (r-pivot)^2+r*s*V < 5*h := by
    apply lt_of_mul_lt_mul_left _ hx0.le
    linarith only [hcut,mul_nonneg (sub_nonneg.mpr hx)
      (show 0 ≤ (r-pivot)^2+r*s*V by positivity)]
  have hd : (r-pivot)^2 < 1/10^6 := by
    linarith only [he,hsmall, show 0 ≤ r*s*V by positivity]
  have hr₁ : 0.78 < r := by
    have h0 : 0.781 < pivot := by unfold pivot; linarith only [sqrt3.1]
    linarith only [hd,h0,sq_nonneg (r-pivot+0.001)]
  have hr₂ : r < 0.80 := by
    have h0 : pivot < 0.799 := by unfold pivot; linarith only [sqrt3.2]
    linarith only [hd,h0,sq_nonneg (r-pivot-0.001)]
  have hs₁ : 0.20 < s := by linarith only [hr₂,ht]
  have hs₂ : s < 0.22 := by linarith only [hr₁,ht]
  have hrs : 0.156 < r*s := by
    linarith only [mul_lt_mul_of_pos_right hr₁ hs,hs₁]
  have hrs' : r*s < 0.176 := by
    linarith only [mul_lt_mul_of_pos_right hr₂ hs,hs₂]
  have hv' : V < 40*h := by
    linarith only [mul_le_mul_of_nonneg_right hrs.le hv,he,sq_nonneg (r-pivot),hp]
  have htq : 2*r*s*(t/x)=K-h-2*r*s/x := by
    field_simp
    linarith only [heq]
  have htv : 2 < t/x := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*r*s by positivity)
    have hb' : 2*r*s/x < 50*h := by
      rw [div_lt_iff₀ hx0]
      linarith only [hb,hrs']
    linarith only [htq,hb',K_lo,hsmall,hrs']
  have htv' : t/x < 3 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*r*s by positivity)
    linarith only [htq,hrs,K_hi,hp,show 0 ≤ 2*r*s/x by positivity]
  exact ⟨hx,hp,hsmall,hsq,hfrac,hr₁,hr₂,hs₁,hs₂,ht,hv,hv',hN,htv,htv',htq⟩

end HHS.Cross
end
end

/-! ## CrossRank -/
section
/-! A rank one test keeps the two Cauchy remainders in squared form. -/
noncomputable section
open Finset
namespace HHS.Cross
variable {n : ℕ}

def rankZ (b u : Vec n) : Mat n := fun i j ↦ -(u i*b j)*(sq b)⁻¹
def Y (a b u : Vec n) := raw a b (rankZ b u)
def err (H R : Mat n) (p : ℝ) : Mat n := fun i j ↦ 2*p*H i j-R i j
def prodV (a u : Vec n) : Vec n := fun i ↦ a i*u i
def mu (b : Vec n) := (∑ j,b j^3)/sq b
def nu (b : Vec n) := (∑ j,b j^4)/sq b
def skew (a b u : Vec n) : Vec n := fun i ↦ (et*a i+mu b)*u i

lemma rank_bal {b u : Vec n} (hb : Centered b) (hu : Centered u) : Bal (rankZ b u) := by
  unfold Centered at hb hu
  constructor <;> intro i <;>
    simp only [rankZ, ← sum_mul, sum_neg_distrib, ← mul_sum, hb, hu, mul_zero, zero_mul, neg_zero]

lemma rank_sq {b : Vec n} (hs : 0 < sq b) (u : Vec n) : msq (rankZ b u) = sq u/sq b := by
  have e : msq (rankZ b u) = sq u * sq b * ((sq b)⁻¹)^2 := by
    simp only [msq,rankZ,mul_pow,even_two.neg_pow,← sum_mul,← mul_sum,sq]
  rw [e]
  field_simp

lemma rank_wedge {a b u v : Vec n} (hs : 0 < sq b)
    (h : dot a u+dot b v=0) : sq u ≤ innerM (wedge a b u v) (rankZ b u) := by
  have e (i j) : wedge a b u v i j * rankZ b u i j =
      ((u i)^2*(b j)^2 - (a i*u i)*(b j*v j))*(sq b)⁻¹ := by
    unfold wedge rankZ
    ring
  have h₁ : innerM (wedge a b u v) (rankZ b u) =
      (sq u * sq b-dot a u*dot b v)*(sq b)⁻¹ := by
    simp only [innerM,e,← sum_mul,sum_sub_distrib,← mul_sum,sq,dot]
  rw [h₁,show dot b v= - dot a u by linarith only [h]]
  field_simp
  linarith only [sq_nonneg (dot a u)]

lemma err_sq (H R : Mat n) (p : ℝ) :
    msq (err H R p) = 4*p^2*msq H - 4*p*innerM H R + msq R := by
  have e (i j) : (err H R p i j)^2 =
      4*p^2*(H i j)^2-4*p*(H i j*R i j)+(R i j)^2 := by unfold err; ring
  simp only [msq,innerM,e,sum_sub_distrib,sum_add_distrib,← mul_sum]

lemma complete {x t D E X H S R : ℝ} (hx : 3 ≤ x)
    (he : E=D-(1/x+1/(x-2))*H)
    (herr : X=4*(t/x)^2*H-4*(t/x)*S+R) :
    2*t*(1+1/(x-2))*S =
    t^2*(D-E)+x*(x-1)/(2*(x-2))*(R-X) := by
  have hx' : 0 < x := by linarith only [hx]
  have hx'' : 0 < x-2 := by linarith only [hx]
  rw [he,herr]
  field_simp
  ring

lemma rank_bound (hn : 3 ≤ n) {a b : Vec n} (ha : Centered a) (hb : Centered b)
    (hs : 0 < sq b) (hT : sq a + sq b = 1) (φ : Obs) (hf : Centered (obsOut a b φ))
    (ho : dot a (obsSlope a b φ) + dot b (obsSlope b a φ) = 0) (t : ℝ) (ht : 0 < t) :
    let u := obsSlope a b φ
    let R := Y a b u
    2*t*sq u ≤ t^2 * loss a b φ - t^2 * tail a b φ / 2 +
      ((n:ℝ)*(n-1)/(2*(n-2))) * (msq R-msq (err (theta a b φ) R (t/n))) +
      2*sq u/sq b := by
  let u := obsSlope a b φ
  let R := Y a b u
  have hp := mixed_tail hn ha hb φ hf (rankZ b u)
    (rank_bal hb (obs_means a b φ hf).1) (t/2)
  rw [hT,rank_sq hs] at hp
  have hc := complete (x := (n:ℝ)) (D := loss a b φ) (E := tail a b φ)
    (H := msq (theta a b φ)) (by exact_mod_cast hn) rfl
    (err_sq (theta a b φ) R (t/n))
  have hw := mul_le_mul_of_nonneg_left (rank_wedge hs ho) ht.le
  dsimp only [R,u,Y] at *
  rw [mul_div_assoc 2 (sq (obsSlope a b φ)) (sq b)]
  linarith only [hc,hw,hp]

lemma y_action (a b u : Vec n) (hs : 0 < sq b) (i : Fin n) :
    dot (Y a b u i) b = (1+et)*(a i*u i) - skew a b u i := by
  have e (j) : Y a b u i j * b j =
      (a i*u i*(b j)^2-u i*(b j)^3)*(sq b)⁻¹ := by
    unfold Y raw rankZ
    ring
  unfold dot
  simp only [e,← sum_mul,sum_sub_distrib,← mul_sum]
  change (a i*u i*sq b - u i*(∑ j,b j^3))*(sq b)⁻¹ = _
  unfold skew mu
  field_simp
  ring

lemma b_stats (b : Vec n) (hs : 0 < sq b) : (mu b)^2 ≤ nu b ∧ nu b ≤ sq b := by
  have h := sum_mul_sq_le_sq_mul_sq univ b (fun j ↦ (b j)^2)
  have he (j : Fin n) : b j*(b j)^2=(b j)^3 := by ring
  have he' (j : Fin n) : ((b j)^2)^2=(b j)^4 := by ring
  simp only [he,he'] at h
  change (∑ j,b j^3)^2 ≤ sq b * ∑ j,(b j)^4 at h
  constructor
  · unfold mu nu
    field_simp
    linarith only [h]
  · unfold nu
    rw [div_le_iff₀ hs]
    have hq := sum_le_sum (s := univ) fun j _ ↦
      mul_le_mul_of_nonneg_left (term_le_sq b j) (sq_nonneg (b j))
    simp only [← pow_two, he',← sum_mul] at hq
    exact hq

lemma y_moment (a b u : Vec n) (hs : 0 < sq b) (i : Fin n) :
    sq b * sq (Y a b u i) =
      ((a i)^2-2*a i*mu b+nu b)*(u i)^2 := by
  have e (j) : (Y a b u i j)^2 =
      ((a i)^2*(b j)^2 - 2*a i*(b j)^3+(b j)^4) * ((u i)^2*((sq b)⁻¹)^2) := by
    unfold Y raw rankZ; ring
  have hrow : sq (Y a b u i) =
      ((a i)^2*sq b - 2*a i*(∑ j,b j^3) + (∑ j,b j^4)) * ((u i)^2*((sq b)⁻¹)^2) := by
    simp only [sq,e,← sum_mul,sum_sub_distrib,sum_add_distrib,← mul_sum]
  rw [hrow]
  unfold mu nu
  field_simp

lemma y_bound (a b u : Vec n) (hs : 0 < sq b) :
    sq b * msq (Y a b u) ≤
      (1+et)*sq (prodV a u)+(1+et⁻¹)*sq b*sq u-sq (skew a b u)/et := by
  obtain ⟨h₁,h₂⟩ := b_stats b hs
  have hp := et_pos
  have hv : nu b + (mu b)^2/et ≤ (1+et⁻¹)*sq b := by
    rw [div_eq_mul_inv]
    linarith only [h₂,mul_le_mul_of_nonneg_right (h₁.trans h₂) (inv_pos.mpr hp).le]
  have e (i : Fin n) : sq b*sq (Y a b u i) ≤
      (1+et)*(prodV a u i)^2+(1+et⁻¹)*sq b*(u i)^2-(skew a b u i)^2/et := by
    rw [y_moment _ _ _ hs]
    unfold prodV skew
    have h := mul_le_mul_of_nonneg_right hv (sq_nonneg (u i))
    linear_combination (norm := (field_simp; ring_nf; exact le_rfl)) h
  have h := sum_le_sum (s := univ) fun i _ ↦ e i
  simp only [← mul_sum,sum_sub_distrib,sum_add_distrib,CostAux.sum_over] at h
  exact h

end HHS.Cross
end
end

/-! ## CrossCash -/
section
/-! Scalar budget for the rank one test. -/
noncomputable section
namespace HHS.Cross
variable {x h r s U V t : ℝ}
namespace Window

lemma xn (w : Window x h r s U V t) : 0 < x := by linarith only [w.hx]
lemma rn (w : Window x h r s U V t) : 0 < r := by linarith only [w.hr]
lemma sn (w : Window x h r s U V t) : 0 < s := by linarith only [w.hs]
lemma ulo (w : Window x h r s U V t) : 0.9999 < U := by
  linarith only [w.hN,w.hv',w.hsmall]
lemma uhi (w : Window x h r s U V t) : U ≤ 1 := by linarith only [w.hN,w.hv]
lemma rs_lo (w : Window x h r s U V t) : 0.15 < r*s := by
  linarith only [w.hs,mul_lt_mul_of_pos_right w.hr w.sn]
lemma rs_hi (w : Window x h r s U V t) : 2*r*s < 1 := by
  linarith only [w.hs',mul_lt_mul_of_pos_right w.hr' w.sn]
lemma tp (w : Window x h r s U V t) : 0 < t := by
  linarith only [w.xn,(lt_div_iff₀ w.xn).mp w.htv]

lemma xi_small (w : Window x h r s U V t) {z : ℝ} (hz : z^2 ≤ s*V) :
    z^2 < 9*h := by
  linarith only [hz,mul_le_mul_of_nonneg_right w.hs'.le w.hv,w.hv',w.hp]

lemma lead_budget (w : Window x h r s U V t) {C G L z : ℝ}
    (hc : 0 ≤ C) (hg : G ≤ (r*U+z^2)/2) (hz : z^2 ≤ s*V)
    (hy : L ≤ (1+et)*G+(1+et⁻¹)*s*U-C/et) :
    r*L + ((r*U+z^2)/2-G) + C ≤ K+9*h := by
  have hr := w.rn
  have hs := w.sn
  have he := et_pos
  have h₁ : 1 ≤ (1+et)*r := by linarith only [w.hr,mul_lt_mul_of_pos_right et_lo hr]
  have h₂ : (1+et)*r ≤ 2 := by linarith only [w.hr',mul_lt_mul_of_pos_right et_hi hr]
  have h₃ : C ≤ r*(C/et) := by
    rw [← mul_div_assoc,le_div_iff₀ he]
    have hl := mul_le_mul_of_nonneg_right (show et ≤ r by linarith only [et_hi,w.hr]) hc
    linarith only [hl]
  have h₄ := mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr hg)
  have h₅ := mul_le_mul_of_nonneg_right h₂ (sq_nonneg z)
  have h₆ := ScalarAux.lead_bound r s
  rw [w.ht,one_pow,mul_one] at h₆
  change ScalarAux.lead r s et ≤ K at h₆
  have h₇ := mul_le_mul_of_nonneg_left w.uhi
    (show 0 ≤ ScalarAux.lead r s et by unfold ScalarAux.lead; positivity)
  unfold ScalarAux.lead at h₆ h₇
  linarith only [mul_le_mul_of_nonneg_left hy hr.le,h₃,h₄,h₅,h₆,h₇,w.xi_small hz]

lemma rank_cash (w : Window x h r s U V t) {D E R X : ℝ}
    (he : 0 ≤ E) (hr : 0 ≤ R) (hx : 0 ≤ X) (hd : t*D < 1)
    (hb : 2*t*U ≤ t^2*D-t^2*E/2+x*(x-1)/(2*(x-2))*(R-X)+2*U/s)
    (hl : s*R ≤ 2) :
    0.15*X + 0.6*x*E < r*(s*R)-K+530*h := by
  have xp := w.xn
  have rp := w.rn
  have sp := w.sn
  have dx : 0 < x-2 := by linarith only [w.hx]
  have hx4 : 4 ≤ x := by
    have h := (div_lt_iff₀ xp).mp w.hfrac
    by_contra! h'
    linarith only [h,mul_lt_mul_of_pos_right h' w.hp,w.hsmall]
  have lo : x/2 ≤ x*(x-1)/(2*(x-2)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [w.xn]
  have hi : x*(x-1)/(2*(x-2)) ≤ (x+2)/2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hx4]
  have h0 : 2*t*U < t-t^2*E/2+(x+2)/2*R-x/2*X+2/s := by
    have hub : 2*U/s ≤ 2/s := div_le_div_of_nonneg_right
      (by linarith only [w.uhi]) sp.le
    linarith only [hb,mul_le_mul_of_nonneg_right lo hx,mul_le_mul_of_nonneg_right hi hr,
      hub,mul_lt_mul_of_pos_left hd w.tp]
  have h1 : r*s*X+r*s*(t/x)^2*x*E + 2*r*s*(t/x)*(2*U-1) <
      r*(s*R)+2*r*(s*R)/x+4*r/x := by
    have h := mul_lt_mul_of_pos_left h0 (show 0 < 2*r*s/x by positivity)
    field_simp at h ⊢
    linarith only [h]
  have h2 : 0.15*X+0.6*x*E ≤ r*s*X+r*s*(t/x)^2*x*E := by
    have hsq : (4:ℝ) ≤ (t/x)^2 := by linarith only [w.htv,sq_nonneg (t/x-2)]
    have hpr : 0.6 ≤ r*s*(t/x)^2 := by
      linarith only [mul_le_mul_of_nonneg_left hsq (mul_pos rp sp).le,w.rs_lo]
    linarith only [mul_le_mul_of_nonneg_right w.rs_lo.le hx,
      mul_le_mul_of_nonneg_right hpr (show 0 ≤ x*E by positivity)]
  have h4 : K - 131*h ≤ 2*r*s*(t/x)*(2*U-1) := by
    have hfrac' : 2*r*s/x < 50*h :=
      (div_le_div_of_nonneg_right w.rs_hi.le xp.le).trans_lt w.hfrac
    have z : 2*r*s*(t/x) ≤ 1 := by
      linarith only [w.heq,K_hi,w.hp,show 0 ≤ 2*r*s/x by positivity]
    rw [show U = 1-V by linarith only [w.hN]]
    linarith only [w.heq, hfrac',w.hv',mul_le_mul_of_nonneg_right z w.hv]
  have h3' : 2*r*(s*R)/x+4*r/x < 390*h := by
    have hl' : 2*r*(s*R) +4*r ≤ 7 := by
      linarith only [w.hr',mul_le_mul_of_nonneg_left hl rp.le]
    rw [← add_div]
    linarith only [div_le_div_of_nonneg_right hl' xp.le,w.hfrac,w.hp,show 7/x=7*(1/x) by ring]
  linarith only [h1,h2,h3',h4,w.hp]


lemma cash (w : Window x h r s U V t) {D E R X G C z : ℝ}
    (he : 0 ≤ E) (hr : 0 ≤ R) (hx : 0 ≤ X) (hd : t*D < 1)
    (hb : 2*t*U ≤ t^2*D-t^2*E/2+x*(x-1)/(2*(x-2))*(R-X)+2*U/s)
    (hc : 0 ≤ C) (hg : G ≤ (r*U+z^2)/2) (hz : z^2 ≤ s*V)
    (hy : s*R ≤ (1+et)*G+(1+et⁻¹)*s*U-C/et) :
    0.389 < G ∧ C < 600*h ∧ X < 4000*h ∧ x*E < 1000*h := by
  have hg' := w.lead_budget hc hg hz hy
  have hl : s*R ≤ 2 := by
    apply le_of_mul_le_mul_left _ w.rn
    linarith only [hg',hc,hg,w.hr,K_hi,w.hsmall]
  have hu := w.rank_cash he hr hx hd hb hl
  have hu' : (r*U+z^2)/2-G+C+0.15*X+0.6*x*E < 539*h := by
    linarith only [hu,hg']
  have hE := mul_nonneg w.xn.le he
  have hU := mul_lt_mul_of_pos_left w.ulo w.rn
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [hU,w.hr,w.hsmall,hc,hx,hE,hu',sq_nonneg z]
  · linarith only [hg,hx,hE,hu',w.hp]
  · linarith only [hg,hc,hE,hu',w.hp]
  · linarith only [hg,hc,hx,hu',w.hp]

end Window
end HHS.Cross
end
end

/-! ## CrossPair -/
section
/-! The two positions can be chosen with opposite signs of a_i u_i.
This avoids choosing a set of marked positions and proving its size. -/
noncomputable section
open Finset
namespace HHS.Cross
variable {n : ℕ}

lemma prod_bound (a u : Vec n) :
    sq (prodV a u) ≤ (sq a*sq u+(dot a u)^2)/2 := by
  have e (i j : Fin n) :
      (if i=j then 4*(prodV a u i)^2 else 0) ≤
       (a i)^2*(u j)^2 + (u i)^2*(a j)^2 + 2*((a i*u i)*(a j*u j)) := by
    by_cases h : i=j
    · subst j; rw [ite_eq_left rfl]; unfold prodV; exact le_of_eq (by ring)
    rw [ite_eq_right h]
    linarith only [sq_nonneg (a i*u j+u i*a j)]
  have h := sum_le_sum (s := univ) fun i _ ↦ sum_le_sum (s:=univ) fun j _ ↦ e i j
  simp only [sum_ite_eq,mem_univ,ite_true,sum_add_distrib,← mul_sum,← sum_mul] at h
  unfold dot sq
  linarith only [h]

lemma signed_scalar {x y : ℝ} (hl : -0.46 ≤ x*y) (hh : x*y ≤ 0.4) :
    (x*y)^2 ≤ 0.215*(x^2+y^2)-0.03*(x*y) := by
  rcases le_total 0 (x*y) with h | h
  · linarith only [mul_le_mul_of_nonneg_left hh h,sq_nonneg (x-y)]
  · linarith only [mul_le_mul_of_nonpos_left hl h,sq_nonneg (x+y)]

lemma marked_pos (a u : Vec n) (ha : sq a < 0.8) (hu : sq u ≤ 1)
    (hz : |dot a u| < 0.001) (hg : 0.389 < sq (prodV a u)) :
    ∃ i : Fin n, 0.4 < a i*u i := by
  by_contra! h
  have hh (i : Fin n) : -0.46 ≤ a i*u i := by
    have hi := term_le_sq (fun j ↦ a j-u j) i
    have he : sq (fun j ↦ a j-u j) = sq a+sq u-2*dot a u := by
      have e (j) : (a j-u j)^2=(a j)^2+(u j)^2-2*(a j*u j) := by ring
      simp only [sq,e,dot,sum_sub_distrib,sum_add_distrib,← mul_sum]
    rw [he] at hi
    linarith only [hi, ha,hu,(abs_lt.mp hz).1,sq_nonneg (a i+u i)]
  have H := sum_le_sum (s := univ) fun i _ ↦ signed_scalar (hh i) (h i)
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum] at H
  have hd := (abs_lt.mp hz).1
  unfold dot at hd
  unfold sq prodV at hg
  unfold sq at ha hu
  linarith only [H,hg,hd,ha,hu]

lemma marked_pair (a u : Vec n) (ha : sq a < 0.8) (hu : sq u ≤ 1)
    (hz : |dot a u| < 0.001) (hg : 0.389 < sq (prodV a u)) :
    ∃ i k : Fin n, i ≠ k ∧ 0.4 < a i*u i ∧ a k*u k < -0.4 := by
  obtain ⟨i,hi⟩ := marked_pos a u ha hu hz hg
  have uneg : sq (-u) = sq u := by simp [sq]
  have dneg : dot a (-u) = -dot a u := by simp [dot]
  have pneg : sq (prodV a (-u)) = sq (prodV a u) := by simp [sq, prodV]
  obtain ⟨k,hk⟩ := marked_pos a (-u) ha (by rwa [uneg])
    (by rwa [dneg,abs_neg]) (by rwa [pneg])
  rw [Pi.neg_apply,mul_neg] at hk
  exact ⟨i,k,fun e ↦ by rw [e] at hi; linarith only [hi,hk], hi,by linarith only [hk]⟩

lemma mark_error (a b u : Vec n) {h : ℝ} (ha : sq a ≤ 1)
    (hc : sq (skew a b u) < 600*h) (i : Fin n) (hi : 0.16 < (a i*u i)^2) :
    (et*a i+mu b)^2 < 3750*h := by
  have hi' := mul_le_mul_of_nonneg_right ((term_le_sq a i).trans ha) (sq_nonneg (u i))
  rw [mul_pow] at hi
  have he := (term_le_sq (skew a b u) i).trans_lt hc
  unfold skew at he
  rw [mul_pow] at he
  have hx : 0.16 ≤ (u i)^2 := by linarith only [hi,hi']
  linarith only [he,mul_le_mul_of_nonneg_left hx (sq_nonneg (et*a i+mu b))]

lemma pair_gap (a u : Vec n) (ha : sq a < 0.8) (hu : sq u ≤ 1)
    {i k : Fin n} (hik : i ≠ k) (hi : 0.16 < (a i*u i)^2)
    (hk : 0.16 < (a k*u k)^2) (hd : (a i-a k)^2 < 0.01^2) :
    ∀ j, j ≠ i → j ≠ k → (0.1:ℝ)^2 ≤ (a i-a j)^2 := by
  have hdu : |a i-a k| < 0.01 := by
    linarith only [sq_abs (a i-a k),hd,sq_nonneg (|a i-a k|-0.01)]
  have hs : (∑ l ∈ ({i,k} : Finset (Fin n)), (u l)^2) ≤ sq u :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ sq_nonneg _
  rw [sum_pair hik] at hs
  have h0 : ¬ (|a i| ≤ 0.56 ∧ |a k| ≤ 0.56) := by
    rintro ⟨h₁,h₂⟩
    have h₃ : (a i)^2 ≤ 0.56^2 := by nlinarith only [h₁,sq_abs (a i),abs_nonneg (a i)]
    have h₄ : (a k)^2 ≤ 0.56^2 := by nlinarith only [h₂,sq_abs (a k),abs_nonneg (a k)]
    rw [mul_pow] at hi hk
    linarith only [hi,hk,hu,hs,mul_le_mul_of_nonneg_right h₃ (sq_nonneg (u i)),
      mul_le_mul_of_nonneg_right h₄ (sq_nonneg (u k))]
  have h1 : 0.55 < |a i| := by
    by_contra! h
    rw [abs_sub_comm] at hdu
    exact h0 ⟨by linarith only [h],
      by linarith only [h,hdu,abs_sub_abs_le_abs_sub (a k) (a i)]⟩
  have h2 : 0.55 < |a k| := by
    by_contra! h
    exact h0 ⟨by linarith only [h,hdu,abs_sub_abs_le_abs_sub (a i) (a k)],
      by linarith only [h]⟩
  intro j hji hjk
  have hs' : (∑ l ∈ ({i,k,j} : Finset (Fin n)), (a l)^2) ≤ sq a :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ sq_nonneg _
  rw [sum_insert (by simp [hik,hji.symm]), sum_pair hjk.symm] at hs'
  have hj : |a j| < 0.45 := by
    nlinarith only [hs',ha,h1,h2,sq_abs (a i),sq_abs (a k),sq_abs (a j)]
  have hg : 0.1 < |a i-a j| := by
    linarith only [h1,hj,abs_sub_abs_le_abs_sub (a i) (a j)]
  linarith only [hg,sq_abs (a i-a j),sq_nonneg (|a i-a j|-0.1)]

lemma mark_shape (a b u : Vec n) {h : ℝ} (ha : sq a < 0.8) (hu : sq u ≤ 1)
    (hz : |dot a u| < 0.001) (hg : 0.389 < sq (prodV a u))
    (hc : sq (skew a b u) < 600*h) (hh : h < 1/10^10) :
    ∃ i k : Fin n, i ≠ k ∧ 0.8 < a i*u i-a k*u k ∧ (a i-a k)^2 < 30000*h ∧
      ∀ j, j ≠ i → j ≠ k → (0.1:ℝ)^2 ≤ (a i-a j)^2 := by
  obtain ⟨i,k,hik,hi,hk⟩ := marked_pair a u ha hu hz hg
  have h₁ : 0.16 < (a i*u i)^2 := by linarith only [hi,sq_nonneg (a i*u i-0.4)]
  have h₂ : 0.16 < (a k*u k)^2 := by linarith only [hk,sq_nonneg (a k*u k+0.4)]
  have ha' : sq a ≤ 1 := by linarith only [ha]
  have hd : (a i-a k)^2 < 30000*h := by
    have he : (0.5:ℝ) ≤ et^2 := by linarith only [et_lo,sq_nonneg (et-0.732)]
    linarith only [mark_error a b u ha' hc i h₁,mark_error a b u ha' hc k h₂,
      sq_nonneg (et*a i+mu b+et*a k+mu b),mul_le_mul_of_nonneg_right he (sq_nonneg (a i-a k))]
  exact ⟨i,k,hik,by linarith only [hi,hk],hd,
    pair_gap a u ha hu hik h₁ h₂ (by linarith only [hd,hh])⟩

end HHS.Cross
end
end

/-! ## CrossFinal -/
section
/-! A small pair gap makes the two residual rows close, while the product
contrast forces them apart. -/
noncomputable section
open Finset
namespace HHS.Cross
variable {x h r s U V t : ℝ} {n : ℕ}
namespace Window

lemma support (w : Window x h r s U V t) {M D E : ℝ}
    (hM : 0 ≤ M) (he : 0 ≤ E) (hd : t*D < 1)
    (heq : E=D-(1/x+1/(x-2))*M) : M < 1/2 := by
  have xp := w.xn
  have dp : 0 < x-2 := by linarith only [w.hx]
  have hd0 : M/x ≤ D := by
    rw [div_eq_inv_mul]
    linarith only [heq,he,mul_nonneg (show 0 ≤ 1/(x-2) by positivity) hM,
      show x⁻¹*M = 1/x*M by ring]
  have hD : 0 ≤ D := (show 0 ≤ M/x by positivity).trans hd0
  linarith only [(div_le_iff₀ xp).mp hd0,
    mul_le_mul_of_nonneg_right ((lt_div_iff₀ xp).mp w.htv).le hD,hd]

lemma small_row (w : Window x h r s U V t) {δ E M Z : ℝ}
    (hE : 0 ≤ E) (he : x*E < 1000*h) (hm : M < 1/2)
    (hδ : δ^2 < 30000*h)
    (hr : 0.1^2*Z ≤ 4*x*(x-2)*δ^2*(E+M/(x-2)^2)) :
    Z < 0.04 := by
  have xp := w.xn
  have dx : 0 < x-2 := by linarith only [w.hx]
  have hx4 : 4 ≤ x := by
    have hb := (div_lt_iff₀ xp).mp w.hfrac
    by_contra! h'
    linarith only [hb,mul_lt_mul_of_pos_right h' w.hp,w.hsmall]
  have hs : x*(x-2)*(E+M/(x-2)^2) ≤ x*(1000*h)+1 := by
    have h1 : x*M/(x-2) ≤ 1 := by
      rw [div_le_iff₀ dx]
      linarith only [mul_lt_mul_of_pos_left hm xp,hx4]
    have h2 : x*(x-2)*E ≤ x*(1000*h) := by
      linarith only [mul_lt_mul_of_pos_left he xp,mul_nonneg xp.le hE]
    rw [show x*(x-2)*(E+M/(x-2)^2) = x*(x-2)*E+x*M/(x-2) by field_simp]
    linarith only [h1,h2]
  have hp := w.hp
  have h0 := mul_le_mul_of_nonneg_left hs (sq_nonneg δ)
  have h1 := mul_lt_mul_of_pos_right hδ (show 0 < x*(1000*h)+1 by positivity)
  linarith only [h0,h1,hr,w.hsq,w.hsmall]

end Window

lemma cauchy (a b : Vec n) : (dot a b)^2 ≤ sq a*sq b :=
  sum_mul_sq_le_sq_mul_sq univ a b

lemma close_act (a b u : Vec n) (H : Mat n) (p h : ℝ)
    (hs : 0 < sq b) (hs' : sq b ≤ 1) (hh : h < 1/10^10)
    (hc : sq (skew a b u) < 600*h) (hx : msq (err H (Y a b u) p) < 4000*h)
    (i : Fin n) :
    |2*p*dot (H i) b-(1+et)*(a i*u i)| < 0.02 := by
  let X := err H (Y a b u) p
  have h1 : (dot (X i) b)^2 < 4000*h := by
    have hi : sq (X i) ≤ msq X :=
      single_le_sum (f := fun k ↦ sq (X k)) (fun k _ ↦ nonneg_sq _) (mem_univ i)
    refine (cauchy (X i) b).trans_lt ?_
    exact (mul_le_of_le_one_right (nonneg_sq _) hs').trans_lt (hi.trans_lt hx)
  have h2 := (term_le_sq (skew a b u) i).trans_lt hc
  have he : dot (X i) b = 2*p*dot (H i) b-dot (Y a b u i) b := by
    simp only [X,dot,err,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum]
  rw [y_action a b u hs i] at he
  have h3 : |dot (X i) b| < 0.01 := by
    linarith only [h1,hh,sq_abs (dot (X i) b),sq_nonneg (|dot (X i) b|-0.01)]
  have h4 : |skew a b u i| < 0.01 := by
    linarith only [h2,hh,sq_abs (skew a b u i),sq_nonneg (|skew a b u i|-0.01)]
  rw [abs_lt] at h3 h4 ⊢
  constructor <;> linarith only [he,h3.1,h3.2,h4.1,h4.2]

lemma apart (a b u : Vec n) (H : Mat n) (p h : ℝ)
    (hs : 0 < sq b) (hs' : sq b ≤ 1) (hh : h < 1/10^10)
    (hc : sq (skew a b u) < 600*h) (hx : msq (err H (Y a b u) p) < 4000*h)
    (hp : 2 < p) (hp' : p < 3) (i k : Fin n) (hi : 0.8 < a i*u i-a k*u k) :
    0.04 ≤ sq (fun j ↦ H i j-H k j) := by
  have h₁ := (abs_lt.mp (close_act a b u H p h hs hs' hh hc hx i)).1
  have h₂ := (abs_lt.mp (close_act a b u H p h hs hs' hh hc hx k)).2
  have h₃ := mul_lt_mul_of_pos_left hi (show 0 < 1+et by linarith only [et_pos])
  have h₄ : 0.2 < dot (H i) b - dot (H k) b := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ p by linarith only [hp])
    linarith only [h₁,h₂,h₃,hp',et_lo]
  let q : Vec n := fun j ↦ H i j-H k j
  have hq : dot q b = dot (H i) b-dot (H k) b := by
    simp only [q,dot,sub_mul,sum_sub_distrib]
  have hs₀ := (cauchy q b).trans (mul_le_of_le_one_right (nonneg_sq _) hs')
  change 0.04 ≤ sq q
  rw [← hq] at h₄
  linarith only [h₄,hs₀,sq_nonneg (dot q b-0.2)]

end HHS.Cross

/-! From a failure of the normalized bound to the scalar window. -/
noncomputable section
open Finset
namespace HHS.Cross
variable {n : ℕ}

def eff (n : ℕ) := 1 / (2 * (n:ℝ) * (K - eps n))

lemma denominator (hn : 3 ≤ n) : (1:ℝ) < n*(K-eps n) := by
  have hx : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by positivity
  have he := eps_sq hn
  have hb : eps n < 0.1 := by
    linarith only [he,sq_nonneg (eps n-0.1),mul_le_mul_of_nonneg_right hx (sq_nonneg (eps n))]
  have hk : (0.8:ℝ) < K-eps n := by linarith only [hb,K_lo]
  linarith only [hx,mul_lt_mul_of_pos_left hk hp]

lemma eff_le (hn : 3 ≤ n) : eff n ≤ 1 := by
  have hp : 1 < 2*(n:ℝ)*(K-eps n) := by linarith only [denominator hn]
  unfold eff
  rw [div_le_iff₀ (by linarith only [hp] : 0 < 2*(n:ℝ)*(K-eps n))]
  linarith only [hp]

lemma at_failure (hn : 3 ≤ n) {r s F : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hT : r+s=1) (hf : (1-eff n*(4*r*s))*F < 1) :
    ∃ t : ℝ, 0 < t ∧ 2*r*s*(t+1)=n*(K-eps n) ∧ t*(F-1)<1 := by
  let w := (n:ℝ)*(K-eps n)
  have hw : 1 < w := denominator hn
  have hp : 0 < w := by linarith only [hw]
  have hb : 2*r*s < w := by
    linarith only [sq_nonneg (r-s),congrArg (fun z : ℝ ↦ z^2) hT,hw]
  have hcoef : eff n*(4*r*s) = 2*r*s/w := by
    unfold eff
    rw [show 2*(n:ℝ)*(K-eps n) = 2*w by unfold w; ring]
    field_simp
    norm_num
  rw [hcoef] at hf
  refine ⟨w/(2*r*s)-1,?_,?_,?_⟩
  · rw [sub_pos,lt_div_iff₀ (by positivity : 0 < 2*r*s)]
    linarith only [hb]
  · change _ = w
    field_simp
    ring
  · field_simp at hf ⊢
    linarith only [hf]

lemma force_window (hn : 3 ≤ n) {a b : Vec n} (ha : Centered a) (hb : Centered b)
    (hs : 0 < sq b) (hle : sq b ≤ sq a) (hT : sq a + sq b = 1)
    (φ : Obs) (hf : Centered (obsOut a b φ))
    (ho : dot a (obsSlope a b φ) + dot b (obsSlope b a φ) = 0)
    (hN : sq (obsSlope a b φ)+sq (obsSlope b a φ)=1)
    {t : ℝ} (ht : 0 < t) (heq : 2*sq a*sq b*(t+1)=n*(K-eps n))
    (hd : t*loss a b φ < 1) :
    Window n (eps n) (sq a) (sq b) (sq (obsSlope a b φ)) (sq (obsSlope b a φ)) t := by
  have hx : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hr := hs.trans_le hle
  obtain ⟨hu,hv⟩ := obs_means a b φ hf
  obtain ⟨Z,hz,hL,hR,hq,hpair⟩ := exists_test hn ha hb hu hv hr hs ho
  have hm := mixed_bound hn ha hb φ hf Z hz t
  rw [hpair,hN] at hm
  have hm' : t < cost a b Z := by
    unfold loss at hd
    rw [hN] at hd
    linarith only [hm,mul_lt_mul_of_pos_left hd ht]
  have hv0 := nonneg_sq (obsSlope b a φ)
  have hq' : msq Z ≤ 1/sq b := by
    have h0 := hq.trans (add_le_add le_rfl (div_le_div_of_nonneg_left hv0 hs hle))
    rw [← add_div,hN] at h0
    exact h0
  have hc := cost_le hn ha hb hz hL hR et et_pos
  rw [hT,hN,mul_one] at hc
  have hv' := scalar_initial (M := cost a b Z) hx hr hs hT hN hv0 hq'
    (hc.trans (add_le_add le_rfl (ScalarAux.tiny hn)))
  have hd' := mul_lt_mul_of_pos_left (add_lt_add_left hm' 1) (show 0 < 2*sq a*sq b by positivity)
  apply window_of_cut hx (eps_pos hn) (eps_sq hn) hr hs hT hN hv0 heq
  linarith only [heq,hv',hd']

end HHS.Cross

/-! Effective lower bound, uniform over all degrees and simple inputs. -/
noncomputable section
open Finset FiniteFree
namespace HHS.Cross
variable {n : ℕ}

lemma unit_bound (hn : 3 ≤ n) (a b : Vec n) (φ : Obs)
    (ha : Centered a) (hb : Centered b) (hs : 0 < sq b) (hle : sq b ≤ sq a)
    (hT : sq a + sq b = 1) (hf : Centered (obsOut a b φ))
    (ho : dot a (obsSlope a b φ) + dot b (obsSlope b a φ) = 0)
    (hN : sq (obsSlope a b φ)+sq (obsSlope b a φ)=1) :
    1 ≤ (1 - eff n * (4*sq a*sq b)) * sq (obsOut a b φ) := by
  by_contra! h
  obtain ⟨t,ht,heq,hd⟩ := at_failure hn (hs.trans_le hle) hs hT h
  have hd' : t*loss a b φ < 1 := by unfold loss; rwa [hN]
  have w := force_window hn ha hb hs hle hT φ hf ho hN ht heq hd'
  let u := obsSlope a b φ
  let v := obsSlope b a φ
  let H := theta a b φ
  have hz : dot a u ^ 2 ≤ sq b * sq v := by
    rw [show dot a u = - dot b v by exact eq_neg_of_add_eq_zero_left ho, even_two.neg_pow]
    exact cauchy b v
  have he := tail_nn hn ha hb φ hf
  have hmix := rank_bound hn ha hb hs hT φ hf ho t ht
  obtain ⟨hg,hc,hx,hedge⟩ := w.cash he (msq_nonneg (Y a b u))
    (msq_nonneg (err H (Y a b u) (t/n))) hd' hmix (nonneg_sq (skew a b u))
    (prod_bound a u) hz (y_bound a b u hs)
  have hz' : |dot a u| < 0.001 := by
    linarith only [w.xi_small hz,w.hsmall,sq_abs (dot a u),sq_nonneg (|dot a u|-0.001)]
  obtain ⟨i,k,hik,hi,hδ,hgap⟩ := mark_shape a b u (by linarith only [w.hr']) w.uhi hz' hg hc w.hsmall
  have hm := w.support (msq_nonneg H) he hd' rfl
  have hsmall := w.small_row he hedge hm hδ (row_bound hn a b φ hf i k hik 0.1 hgap)
  have hs' : sq b ≤ 1 := by linarith only [w.hs']
  have hbig := apart a b u H (t/n) (eps n) hs hs' w.hsmall hc hx w.htv w.htv' i k hi
  exact hsmall.not_ge hbig

theorem effective (hn : 3 ≤ n) : IsStabilityConstant n (eff n) :=
  HHS.Effective.of_normalized hn (eff n) (eff_le hn) (unit_bound hn)

lemma gain (hn : 3 ≤ n) :
    4-2*Real.sqrt 3 + 1/(2000000*Real.sqrt n) < (n:ℝ)*eff n := by
  have hx : (0:ℝ) < n := by positivity
  have hp : 0 < K-eps n := by
    exact pos_of_mul_pos_right (show 0 < (n:ℝ)*(K-eps n) by linarith only [denominator hn]) hx.le
  have he := eps_pos hn
  have hm : (n:ℝ)*eff n = 1/(2*(K-eps n)) := by
    unfold eff
    field_simp
  have hd : 1/(2000000*Real.sqrt n) = eps n/2 := by
    unfold eps
    field_simp
    ring
  have hk : 2*K*(4-2*Real.sqrt 3)=1 := by
    unfold K
    linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  rw [hm,hd,lt_div_iff₀ (by positivity : 0 < 2*(K-eps n))]
  have hc : 0 < 2*(4-2*Real.sqrt 3)-K := by linarith only [K_hi,sqrt3.2]
  linarith only [hk,mul_pos hc he,sq_nonneg (eps n)]

end HHS.Cross
end
end
end
end
