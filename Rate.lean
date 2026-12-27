import RateLower
import RateUpper

/-! The finite-degree gap multiplied by the square root of the degree.
Its greatest value occurs only at degree three. The lower bound is positive. -/
noncomputable section
namespace HHS
open FiniteFree
variable {n : ℕ}

def gapRate (n : ℕ) : ℝ := Real.sqrt n * (n * best n - (4 - 2*Real.sqrt 3))
def cubicRate : ℝ := Real.sqrt 3 * (3/2 - (4 - 2*Real.sqrt 3))

theorem gap_at_three : gapRate 3 = cubicRate := by
  unfold gapRate cubicRate
  rw [cubic_best]
  push_cast
  ring

lemma normalize_gap (hn : 3 ≤ n) :
    gapRate n =
      (4 - 2*Real.sqrt 3)*Real.sqrt (6*(Real.sqrt 3-1)) +
        ((n:ℝ)*((n:ℝ)*best n - mainTwo n))/Real.sqrt n := by
  have hp : 0 < Real.sqrt n := by positivity
  have hu : Real.sqrt (n:ℝ)^2 = n := Real.sq_sqrt (by positivity)
  unfold gapRate mainTwo
  rw [Real.sqrt_div (by linarith only [root_bounds_extra.1] : 0 ≤ 6*(Real.sqrt 3-1))]
  field_simp
  rw [hu]
  linear_combination (Real.sqrt n * ((n:ℝ) * best n - 4 + 2*Real.sqrt 3)) * hu

theorem rate_strict (hn : 4 ≤ n) : gapRate n < cubicRate := by
  have h3 : 3 ≤ n := by omega
  rw [← gap_at_three, normalize_gap h3, normalize_gap (show 3 ≤ 3 by decide), (second_equality (n:=3) le_rfl).2 rfl]
  have hr : 0 < cubicRemainder := by linarith only [cubicRemainder_bounds.1]
  have hrt : Real.sqrt ((3:ℕ):ℝ) ≤ Real.sqrt n := Real.sqrt_le_sqrt (by exact_mod_cast h3)
  have hp : 0 < Real.sqrt ((3:ℕ):ℝ) := by positivity
  exact add_lt_add_right
    ((div_lt_div_of_pos_right (second_strict hn) (hp.trans_le hrt)).trans_le
      (div_le_div_of_nonneg_left hr.le hp hrt)) _

theorem rate_lower (hn : 3 ≤ n) : 1/2000000 < gapRate n := by
  have hp : 0 < Real.sqrt n := by positivity
  have h := (Cross.gain hn).trans_le (mul_le_mul_of_nonneg_left
    ((best_greatest hn).2 (Cross.effective hn)) (by positivity : 0 ≤ (n:ℝ)))
  have he : (1:ℝ)/(2000000*Real.sqrt n) = 1/2000000/Real.sqrt n := by ring
  rw [he, ← lt_sub_iff_add_lt',div_lt_iff₀ hp,mul_comm] at h
  exact h

theorem rate_bound (hn : 3 ≤ n) : 1/2000000 < gapRate n ∧ gapRate n ≤ cubicRate := by
  refine ⟨rate_lower hn,?_⟩
  rcases hn.eq_or_lt with h|h
  · subst n
    exact gap_at_three.le
  · exact (rate_strict (by omega)).le

theorem rate_equality (hn : 3 ≤ n) : gapRate n = cubicRate ↔ n = 3 := by
  constructor
  · intro h
    by_contra he
    exact (rate_strict (by omega : 4 ≤ n)).ne h
  · rintro rfl
    exact gap_at_three

theorem rate_greatest :
    IsGreatest (gapRate '' Set.Ici 3) cubicRate := by
  constructor
  · exact ⟨3,Set.mem_Ici.mpr le_rfl,gap_at_three⟩
  · rintro _ ⟨n,hn,rfl⟩
    exact (rate_bound hn).2

end HHS
