-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Arrow.Legato
public import OAI.NumberTheory.EllipticRank.Dense.GridOps
public import OAI.NumberTheory.EllipticRank.Rebase.Raw

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Obj
set_option synthInstance.maxSize 4096

/-- A one-ended commuting symmetry (not necessarily invertible!).
Clean on all widths and intertwining the required arithmetic operations.
We'll build one per scalar and per gate, including invalids. -/
structure Jam (z : Plates true) (g : GridAction z.toSheets) where
  op {x} : z.Width x → z.V x ⟶ₕ z.V x
  legal_op : Legal (@op)
  clean {x} (hx : z.Width x) : z.height (op hx).graph.zone = 0
  strut {x y M} (hx : z.Width x) (hy : z.Width y)
    (h : Descends (z.V x) (z.V y) (g.strut M)) :
    h.hom.Links (op hx) (op hy)
  ev {s x} (hs : z.Live s ∨ z.Extra s) (hx : z.Width x) (hy : z.Width s.mu) :
    (z.ev s x).Links (op hx) (op hy)
  br {s A} (hs : z.Live s) (ha : z.CheapB A) :
    (z.br s A).Links (op hs.mu) (op hs.mu)


namespace Jam
variable {z : Plates true} {g : GridAction z.toSheets} (j : Jam z g)

abbrev first : z.V 1 ⟶ₕ z.V 1 := j.op (by (set_option backward.isDefEq.respectTransparency false in
                                           let q2 := z.toParams
                                           have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                           let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                           let q5 := Tropic.Step.one q4
                                           have q6 := Tropic.spot_intro q4 ({ base := 3, env := fun h => q5 }) 0 q5 3 rfl rfl
                                           have q10 := fun (q8 : ¬Tropic.Good q4 true false q5) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q8)
                                           let q13 := q2.toSettings
                                           have q14 := @Iff.mp _ (¬Tropic.Cmp q4 (Tropic.Step.two q4) (Scale.v q13.G) q5) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                           have q15 := Tropic.Step.cmp_link q4 (Scale.v q13.sharp) (Scale.v q13.G) q5 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q14)
                                           have q16 := Tropic.Mag.zero q4 ({ base := 3, env := fun h => q5 }) (Scale.v (Params.d q2))
                                           have q17 := Tropic.checked q4 ({ base := 3, env := fun h => q5 }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 3 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 3 0)))) Tropic.Pack.zero) 3 rfl rfl
                                           have q19 := fun (q1 : ¬Params.Width q2 1) => have q12 := (fun (q7 : Tropic.Cmp q4 (Scale.v (Params.d q2)) q5 q5) => have q11 := (@And.intro (@LE.le (NSA.Obj.El (fixed ℝ)) _ 0 1) (Scale.Mod
                                             (Params.d q2) 1) (Classical.byContradiction q10) q7 :); (q1 q11 :) :); have q18 := (Tropic.Mag.forceOut _ _ _ _ _ _ q6 _ _ q6 q12 q15 _ q16 q17 :); (Tropic.Mag.finish _ _ q18 :)
                                           exact Classical.byContradiction q19))

theorem live_ev {s x} (hs : z.Live s) (hx : z.Width x) :
    (z.ev s x).Links (j.op hx) (j.op hs.mu) :=
  j.ev (.inl hs) hx _

theorem vx [SectionPage z] {x y A} (h : z.Pass x y A) :
    (z.vx x y A).Links (j.op h.left) (j.op h.right) := by
  have d := z.vx_desc h
  rw [← g.strut_table h.ok] at d
  obtain ⟨p,e⟩ := d
  rw [e]
  exact j.strut _ _ p

end Jam
end OAI.NumberTheory.RankCircuits.Square
