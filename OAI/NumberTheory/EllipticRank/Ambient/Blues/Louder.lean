-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Ambient.Blues.ChorusLaws

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square Gate Gems FQ
set_option synthInstance.maxSize 4096

open NSA HX Growth ScaleSeq
open scoped Performance
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi
namespace Run
variable (z : Run)

open Filter HX.Obj
variable [PrismAPI] [z.toPlayhouse.OffBook]
variable {s t : Slot} {x y : ℝˢ} {A : z.Col}

variable [z.Starry] [Spectrum.WAPI]

section
variable (hx : z.cfg.Strip x) (hy : z.cfg.Strip y) (le : x ≤ y)
include hx hy le

omit [Spectrum.WAPI] in
/-- Section inclusion along widening. -/
def louder (hx : z.cfg.Strip x) (hy : z.cfg.Strip y) (le : x ≤ y) : z.V x ⟶ₕ z.V y :=
  (z.sheets.v x).map (z.sheets.v y) (Knobs.id _) (by
    rw [Zone.image_id,z.axis_strip hx,z.axis_strip hy]
    exact z.widen (z.fits hx) (z.fits hy) (by (set_option backward.isDefEq.respectTransparency false in
                                               have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                               let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                               let q4 := max (x - y) 0
                                               let q5 := Tropic.Op.sub q3 q4 (Tropic.Step.zero q3)
                                               let q6 : (Tropic.Basis q3) := { base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 (x - y)) fun h => x - y) (Tropic.fork q3 2 (fun h => q4) (Tropic.fork q3 3
                                                 (fun h => q5) fun h => Tropic.Step.zero q3)) }
                                               have q7 := Tropic.spot_intro q3 q6 0 (Tropic.Op.sub q3 q4 (x - y)) 11 rfl rfl
                                               have q8 := Tropic.Lin.radd _ _ _ _ q7 _ _ (Tropic.spot_intro q3 q6 1 (x - y) 11 rfl rfl) _ _ (Tropic.spot_intro q3 q6 2 q4 11 rfl rfl) (Tropic.Op.subRow q3 q4 (x - y))
                                               have q9 := Tropic.spot_intro q3 q6 4 (Tropic.Step.zero q3) 11 rfl rfl
                                               have q10 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q6 3 q5 11 rfl rfl) _ _ q9 _ _ (Tropic.spot_intro q3 q6 2 q4 11 rfl rfl) (Tropic.Op.subRow q3 q4 (Tropic.Step.zero q3))
                                               have q11 := Tropic.Lin.rzPlus _ _ _ q8 _ (Tropic.Lin.rzNeg _ _ _ q10)
                                               have q12 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q3)
                                               have q13 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ q9 (Tropic.Step.of_zero _ _ false q12)
                                               have q14 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q11) (Tropic.Pack.spot (Nat.pow 11 4)) q13
                                               have q15 := @Iff.mp _ (Tropic.Good q3 true true (x - y)) (Tropic.Op.leSub q3 x y) le
                                               have q16 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ (Tropic.spot_intro q3 q6 1 (x - y) 11 rfl rfl) q15
                                               let q23 := Tropic.Step.one q3
                                               have q25 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                               have q26 := And.left (Settings.on_sharp ((cfg z).toSettings))
                                               have q27 := @Iff.mp _ (¬Tropic.Cmp q3 (Tropic.Step.two q3) (Scale.v (G z)) q23) (Iff.refl (¬Grow 2 (Scale.v (cfg z).sharp) 1)) q26
                                               have q28 := And.right (Settings.on_sharp ((cfg z).toSettings))
                                               have q29 := Tropic.Step.cmp_link q3 (Scale.v (G z)) (Scale.v (G z)) q23 q28 (Tropic.Step.cmp_z _ _ _ _ q27)
                                               have q43 := fun (q1 : ¬AlmostLE (Scale.v (G z)) x y) => have q24 := (fun (q22 : ¬Tropic.Cmp q3 (Scale.v (G z)) q23 q4) => q1 (@Iff.mpr _ _ (@Iff.refl _) q22) :);
                                                 have q30 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q24) q29 :); have q32 := (fun (q17 : ¬Tropic.Good q3 false false (Tropic.Op.sub q3 q4 (x - y))) =>
                                                 have q18 := (Tropic.Op.maxComp q3 (x - y) (Tropic.Step.zero q3) q17 :); have q19 := (Tropic.Lin.ofGood _ _ false q4 true _ _ (Tropic.spot_intro q3 q6 3 q5 11 rfl rfl) q18 :);
                                                 have q20 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Lin.ofGood _ _ false q4 true _ _ q9 rfl) (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 11 3))) q19 :); have q21 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q3 q6 _ q4 _ q10) _ q20 :); (Tropic.Lin.finish q3 q6 false q4 true (Tropic.Pack.spot (Nat.pow 11 2))
                                                 (Tropic.spot_intro q3 q6 2 q4 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) q21 0
                                                 (@Tropic.checked q3 q6 _ 11 rfl rfl) q30 :) :); have q33 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q32) :); have q34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 11 1))) q16 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q7 q33) :); have q41 := (fun
                                                 (q35 : Tropic.Good q3 true true q5) => have q36 := (Tropic.Step.sign_zero _ q5 (Tropic.Op.maxY q3 (x - y) (Tropic.Step.zero q3)) q35 :); have q37 := (Tropic.Lin.ofGood _ _ false q4 true _ _
                                                 (Tropic.spot_intro q3 q6 3 q5 11 rfl rfl) q36 :); have q38 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Lin.ofGood _ _ false q4 true _ _ q9 rfl)
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q37 :); have q39 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q3 q6 _ q4 _ q10) _ q38 :); (Tropic.Lin.finish q3 q6 false q4 true
                                                 (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q3 q6 2 q4 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot
                                                 (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 11 3))))) q39 0 (@Tropic.checked q3 q6 _ 11 rfl rfl) q30 :) :);
                                                 (Tropic.Lin.finish q3 q6 true q5 true (Tropic.Pack.spot (Nat.pow 11 3)) (@Tropic.spot_intro _ _ 3 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.spot (Nat.pow 11 4)))
                                                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Lin.plus _ _ _ _ _ q14 _ q34) 0
                                                    (@Tropic.checked q3 q6 _ 11 rfl rfl) q41 :)
                                               exact Classical.byContradiction q43)))

omit [Spectrum.WAPI] in
lemma louder_note (p : (z.V x).El ⊤) :
    z.note (z.louder hx hy le p) = z.note p := by
  rw [louder,note,Zone.val_map,HX.act_id]; rfl

lemma ev_louder (hs : z.Lamp s) (p : (z.V x).El ⊤) :
    z.ev s y (z.louder hx hy le p) = z.ev s x p := by
  apply z.marked_ext hs
  filter_upwards [z.ev_mark hs hy (z.louder hx hy le p), z.ev_mark hs hx p] with b h k
  rw [h,k]
  exact congrArg (b.echo s) (z.louder_note hx hy le p)

end

lemma ev_epi (hs : z.Lamp s) (hy : z.cfg.Strip y) (le : s.mu ≤ y) :
    (z.ev s y).Surjective := by
  refine Hom.surjective_iff.mpr fun p => ⟨_, (z.ev_louder hs.mu hy le hs p).trans ?_⟩
  rw [z.ev_self hs,Hom.id_apply]

omit [z.Starry] [Spectrum.WAPI] in
lemma desc_note {f} (d : Descends (z.V x) (z.V y) f) (p : (z.V x).El ⊤) :
    z.note (d.hom p) = z.C.act f (z.note p) := by
  induction p using El.ind
  rw [Descends.hom_view]; rfl

lemma ev_vx (hs : z.Lamp s) {B} (ok : z.cfg.Pass x y B)
    (d : Descends (z.V x) (z.V y) (z.base.track B)) :
    (z.ev s y).comp d.hom = (z.br s (z.cfg.vert B)).comp (z.ev s x) := by
  have a : z.Handy (z.cfg.vert B) :=
    z.cheap_handy z.v ((z.cfg.cheapB_vert B).mpr ok.cheap)
  ext p
  rw [Hom.comp_apply,Hom.comp_apply]
  apply z.marked_ext hs
  filter_upwards [z.ev_mark hs ok.right.strip (d.hom p), z.br_mark hs a (z.ev s x p),
    z.ev_mark hs ok.left.strip p,z.echo_track s ok (z.note_axis p ok.left.strip)] with b h k e l
  rw [h,k,e]
  exact (congrArg (b.echo s) (z.desc_note d p)).trans l
