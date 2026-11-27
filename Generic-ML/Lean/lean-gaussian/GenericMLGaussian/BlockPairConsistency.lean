import GenericMLGaussian.PaperJBounds
import GenericMLGaussian.BlockRegularMoments

/-! On a regular row, the estimated Gram and fitted meat together are
consistent. For the oracle statistic only the Gram must be estimated. -/
open MeasureTheory Matrix Filter Set
open scoped Topology Matrix.Norms.Elementwise GenericML.BlockSandwich
namespace GenericML.BlockPaper
open MatrixStudentization BlockSandwich
noncomputable section
universe u
variable {d : ℕ} {c C : ℝ}

theorem pairConcentrates (b : Bool) (hc : 0<c) (hC : 0≤C)
    (e p : ℝ) (he : 0<e) (hp : 0<p) :
    ∀ᶠ r in regularRows.{u} d c C b, r.P.real {w | e ≤ dist r.popPair (pairFor r b w)} ≤ p := by
  cases b
  · filter_upwards [gramTail.{u} (d:=d) (c:=c) (C:=C) false e p he hp] with r h
    exact (gramOnlyTail r e).trans_le h
  · have hq : 0 < p/4 := by positivity
    have he' : 0 < e/3 := by positivity
    obtain ⟨L,hL,tight⟩ := rootTight.{u} (d:=d) (c:=c) (C:=C) true hc hC (p/4) hq
    obtain ⟨N,replace⟩ := fittedMeat_concentrate (C:=C) d he' hq hL
    filter_upwards [tight, largeCount true N, smallDrift he',
      gramTail.{u} (d:=d) (c:=c) (C:=C) true e (p/4) he hq,
      rawTail.{u} (d:=d) (c:=c) (C:=C) true (e/3) (p/4) he' hq] with r ht hn hD hQ hU
    have rep := replace r.g hn r.P r.K r.U r.delta r.iK r.gramMom
      (fun i => (r.uLp i).integrable_norm_pow' (p:=3)) r.scoreMom
    have hm := fittedMeatTail r hD
    have h := pairTailBound r e
    change r.P.real {w | e ≤ dist r.popPair (r.samplePair w)} ≤ p
    exact (h.trans (add_le_add hQ (hm.trans (add_le_add hU (rep.trans (add_le_add le_rfl ht)))))).trans_eq (by ring)

/-- The same finite-row estimates control the absolute operator-norm
covariance error and the relative covariance error of Appendix D. -/
theorem regularCovariance (d : ℕ) (c C : ℝ) (hc : 0<c) (hC : 0≤C) (relative : Bool)
    (e p : ℝ) (he : 0<e) (hp : 0<p) :
    ∃ N : ℕ, ∃ η > (0:ℝ), ∀ r : Row.{u} d c C, N ≤ r.g → r.driftSize < η →
      r.P.real {w | e ≤ r.covError relative w} ≤ p := by
  obtain ⟨k,hk,entry⟩ := opSizeEntryBound d
  let z := min e (e/k)
  have hz : 0 < z := lt_min he (div_pos he hk)
  obtain ⟨s,hs,tail⟩ := BlockFit.covarianceTail d (1+8*C) c hc z hz
  obtain ⟨N,η,hη,hN⟩ := modulus (pairConcentrates.{u} (d:=d) (c:=c) (C:=C) true hc hC s p hs hp)
  refine ⟨N,η,hη,?_⟩
  intro r hn hd
  have bound := tail r.popPair (rowConditioned r hC) r.P r.samplePair
    (fun w => BlockFit.fittedMeatPSD r.K r.U r.delta w)
  have inp := hN r hn (fun _ => hd)
  apply (measureReal_mono (μ:=r.P) _).trans (bound.trans inp)
  intro w hw
  cases relative
  · left
    change e ≤ opSize (sandwich (r.samplePair w) - sandwich r.popPair) at hw
    have le := hw.trans (entry _)
    rw [dist_comm,dist_eq_norm]
    exact (min_le_right _ _).trans ((div_le_iff₀ hk).mpr (by simpa only [mul_comm] using le))
  · right
    exact (min_le_left _ _).trans hw

end
end GenericML.BlockPaper
