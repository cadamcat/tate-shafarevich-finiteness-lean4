-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Geo.Pad

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open FW Housing
open scoped Stage Layer Shape Rise Classical

variable {p : Stage}

namespace Stage

def march (p : Stage) : Parade p where
  X _ := False
  Z _ := False
  balanced := (Close.refl (shareCount_nonneg _)).widen (by (set_option backward.isDefEq.respectTransparency false in
                                                            let q2 := (e p).s
                                                            let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                            have q4 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
                                                            have q5 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 5 5 q4) rfl
                                                            have q6 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q5)
                                                            have q7 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre q2 10 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                            have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 2 q4) rfl
                                                            have q9 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q2 1 _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _
                                                              (@RankCircuits.Cash.Proof.normAtom ℝ _ q2)) (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preB ℝ _ q2 _ _ _ 1 1 q4) rfl)) q8
                                                            have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 4 1 q4) rfl
                                                            have q11 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q9 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2) q10
                                                            have q12 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre q2 10 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                            have q13 := RankCircuits.Cash.Proof.normNeg _ _ _ (RankCircuits.Cash.Proof.powDouble _ _ _ _ q11 q5) q12
                                                            have q14 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q3) q13 (@RankCircuits.Cash.Proof.azl ℝ _ _)
                                                            have q18 := fun (q1 : (¬0 ≤ q2 ^ 10 :)) => have q15 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q14 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                                              have q16 := (RankCircuits.Cash.L.negD _ _ 1 q7 (RankCircuits.Cash.L.packD _ _ q15) :); (RankCircuits.Cash.L.botD _ (RankCircuits.Cash.L.intersect _ 5 2 q6 q16) :)
                                                            exact Classical.byContradiction q18))
  star := Piece.union (Empty.elim : Empty → Piece p.stock)
  packed := Piece.Packed.union (by rintro ⟨⟩) {
    x := by rintro ⟨⟩
    y := by rintro ⟨⟩
    z := by rintro ⟨⟩
  }
  xs _ := by simp [Piece.union,Seat]
  zs _ := by simp [Piece.union]
  dark _ := by simp [Piece.union]

/-- Walking gate (padding with empty star). -/
def walk (p : Stage) := p.march.out.table

theorem walk_ready (p : Stage) : Ready p.e p.stock p.L⁻¹ p.walk := p.march.ready

private theorem event_march (k h) (x z : Slot p)
    (hx : x ∈ (p.march.event k h).xs) (hz : z ∈ (p.march.event k h).zs) :
    x.node = z.node ∧ x.house ≠ z.house := by
  cases k with
  | star =>
    have := (p.march.xs x).mp hx
    exact this.2.elim
  | over j =>
    change x ∈ j.roof p.march.Z at hx
    exact hx.2.2.elim
  | down j u =>
    change x ∈ j.roof (· = u) at hx
    change z ∈ j.ground u at hz
    simp [hx.2.1,hz.2.1,hx.2.2,hz.2.2]
  | up j u =>
    change x ∈ j.ground u at hx
    change z ∈ (j.next h.1).roof (· = u) at hz
    simp [hx.2.1,hz.2.1,hx.2.2,hz.2.2]

theorem walk_edge {x z : Slot p} {y} (e : p.walk z x y ≠ 0) :
    x.node = z.node ∧ x.house ≠ z.house := by
  obtain ⟨⟨k,h⟩,t⟩ := Piece.table_ne.mp e
  have g := (p.march.event_pack k h).good
  exact event_march k h x z (g.x t) (g.z t)

end Stage
end OAI.NumberTheory.EllipticRank.Geo
