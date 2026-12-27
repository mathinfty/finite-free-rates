import Rate

/-! External statements use the supplied admissibility predicate directly. -/
open FiniteFree

example (n : ℕ) (hn : 4 ≤ n) :
    (n:ℝ)*sSup {c : ℝ | FiniteFree.IsStabilityConstant n c} <
    (4-2*Real.sqrt 3)*(1+Real.sqrt (6*(Real.sqrt 3-1)/(n:ℝ))) + 9/(10*(n:ℝ)) :=
  HHS.finite_upper hn

example (n : ℕ) (hn : 4 ≤ n) :
    (n:ℝ)*sSup {c : ℝ | FiniteFree.IsStabilityConstant n c} <
    (4-2*Real.sqrt 3)*(1+Real.sqrt (6*(Real.sqrt 3-1)/(n:ℝ))) +
      (6619*Real.sqrt 3-11443)/108/(n:ℝ) + 5/(4*(n:ℝ)*Real.sqrt n) :=
  HHS.finite_upper_high hn

example :
    IsGreatest ((fun n : ℕ ↦ (n:ℝ)*Real.sqrt n*
      ((n:ℝ)*sSup {c : ℝ | FiniteFree.IsStabilityConstant n c} -
        ((4-2*Real.sqrt 3)*(1+Real.sqrt (6*(Real.sqrt 3-1)/(n:ℝ))) +
         (6619*Real.sqrt 3-11443)/108/(n:ℝ)))) '' Set.Ici (3:ℕ))
    (Real.sqrt 3 * (9/2 - 3*((4-2*Real.sqrt 3)*(1+Real.sqrt
      (6*(Real.sqrt 3-1)/((3:ℕ):ℝ)))) - (6619*Real.sqrt 3-11443)/108)) :=
  HHS.remainder_three_greatest

#print HHS.best
#print HHS.mainTwo
#print HHS.cubicRemainder
#print HHS.thirdCoeff
#print HHS.envelopeThree
#print HHS.cubicRemainderThree
#check @HHS.RefinedPeak.optimized
#print axioms HHS.RefinedPeak.optimized
#check @HHS.RefinedPeak.loss_formula
#print axioms HHS.RefinedPeak.loss_formula
#check @HHS.RefinedPeak.projected_formula
#print axioms HHS.RefinedPeak.projected_formula
#check @HHS.RefinedPeak.trial_of_stability
#print axioms HHS.RefinedPeak.trial_of_stability
#check @HHS.RefinedPeak.trial_upper
#print axioms HHS.RefinedPeak.trial_upper
#check @HHS.RefinedPeak.High.trial_upper_high
#print axioms HHS.RefinedPeak.High.trial_upper_high
#check @HHS.cubic_best
#print axioms HHS.cubic_best
#check @HHS.finite_upper
#print axioms HHS.finite_upper
#check @HHS.finite_upper_high
#print axioms HHS.finite_upper_high
#check @HHS.remainder_greatest
#print axioms HHS.remainder_greatest
#check @HHS.second_equality
#print axioms HHS.second_equality
#check @HHS.remainder_three_greatest
#print axioms HHS.remainder_three_greatest
#check @HHS.third_equality
#print axioms HHS.third_equality



example (n : ℕ) (hn : 3 ≤ n) :
    1/2000000 < Real.sqrt n * ((n:ℝ)*sSup {c : ℝ | FiniteFree.IsStabilityConstant n c}
      - (4-2*Real.sqrt 3)) ∧
    Real.sqrt n * ((n:ℝ)*sSup {c : ℝ | FiniteFree.IsStabilityConstant n c} -
      (4-2*Real.sqrt 3)) ≤ Real.sqrt 3 * (3/2-(4-2*Real.sqrt 3)) :=
  HHS.rate_bound hn

#print HHS.Cross.eff
#print HHS.Cross.eps
#print HHS.gapRate
#print HHS.cubicRate
#check @HHS.Cross.row_bound
#check @HHS.Cross.effective
#check @HHS.Cross.gain
#check @HHS.rate_bound
#check @HHS.rate_equality
#check @HHS.rate_greatest
#print axioms HHS.Cross.effective
#print axioms HHS.Cross.gain
#print axioms HHS.rate_bound
#print axioms HHS.rate_equality
#print axioms HHS.rate_greatest
