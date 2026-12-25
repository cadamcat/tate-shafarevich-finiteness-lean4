-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Desk.Box
public import OAI.NumberTheory.EllipticRank.Arrow.SetList
public import OAI.NumberTheory.EllipticRank.Flux.Clean

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Desk
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq HX Casting Square
set_option synthInstance.maxSize 4096

attribute [local implicit_reducible] Knobs.prod Knobs.pi

namespace Roost
open FQ
variable (z : Roost) {x y : ℝˢ} {s : Slot}
attribute [local implicit_reducible] Params.ports Params.loft Params.basic Params.bigger Params.cuff
open Flux

section
variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {X Y Z : C.Obj}
variable {f : X ⟶ₕ Y}
variable {a : X ⟶ₕ X} {b : Y ⟶ₕ Y} {c : Z ⟶ₕ Z}
variable {I : NSA.Obj.{0}} [G.Small I]

lemma link_copair {g : Z ⟶ₕ Y} (h : f.Links a b) (k : g.Links c b) :
    (f.copair g).Links (a.prod c) b := by
  unfold Hom.Links; ext; simp [h.app,k.app]

lemma link_neg (h : f.Links a b) : (-f).Links a b := by
  unfold Hom.Links; ext; simp [h.app]

lemma link_copi {g : I → X ⟶ₕ Y} (h : ∀ i, (g i).Links a b) (hg : Legal g) :
    (Hom.copi (A := fun _ => X) g).Links (a.pow I) b := by
  refine Hom.pi_left_ext (hA := by exact fun I_1 => plot_fun fun J r x a => legal_auto X J) (fun i => Hom.ext fun x => ?_)
  exact Eq.mpr
          (id
            (congr
              (congrArg Eq
                (Eq.trans
                  (Hom.comp_apply (Hom.comp (Hom.copi g) (Hom.pow a I)) (Hom.single (fun i => X) i) x)
                  (Eq.trans
                    (Hom.comp_apply (Hom.copi g) (Hom.pow a I) (Hom.apply (Hom.single (fun i => X) i) x))
                    (Eq.trans (congrArg (Hom.apply (Hom.copi g)) (Hom.pow_single a x i))
                      (Hom.copi_single (id fun I_1 => plot_fun fun J r x a => legal_auto X J)
                        (id fun I => hg I))))))
              (Eq.trans (Hom.comp_apply (Hom.comp b (Hom.copi g)) (Hom.single (fun i => X) i) x)
                (Eq.trans (Hom.comp_apply b (Hom.copi g) (Hom.apply (Hom.single (fun i => X) i) x))
                  (congrArg (Hom.apply b)
                    (Hom.copi_single (id fun I_1 => plot_fun fun J r x a => legal_auto X J)
                      (id fun I => hg I)))))))
          (Hom.Links.app (h i) x)

lemma link_eval (i : I) : (Hom.eval (fun _ => X) i).Links (a.pow I) a := by
  unfold Hom.Links; ext; (rename_i p4_1 p4_2; exact of_eq_true (Eq.trans (congr (congrArg Eq (Eq.trans (Hom.comp_apply (Hom.eval (fun x => X) i) (Hom.pow a I) p4_2) (Hom.eval_pow a p4_2 i))) (Hom.comp_apply a (Hom.eval (fun x =>
    X) i) p4_2)) (eq_self (Hom.apply a (Obj.El.eval p4_2 i)))))

lemma link_id : (Hom.id X).Links a a := by simp [Hom.Links]

lemma link_inv (h : f.Links a b) (hf : f.Bijective) :
    (f.inv hf).Links b a := by
  unfold Hom.Links; ext; apply hf.1
  simp [h.app]

end

lemma clean_prod {d : Input} {m : Mill d}
    {X Y : m.C.Obj} {a : X ⟶ₕ X} {b : Y ⟶ₕ Y}
    (h : Clean a) (k : Clean b) : Clean (a.prod b) :=
  have hx : Bare X := ⟨h.zero_num,h.zero_den⟩
  have hy : Bare Y := ⟨k.zero_num,k.zero_den⟩
  have p := hx.prod hy
  (h.comp (.spell (.fst X Y) p hx) p hx).pair
    (k.comp (.spell (.snd X Y) p hy) p hy) p hx hy

variable (j : Jam z.H z.upper.grid)

lemma link_choice (hs : z.H.Extra s) (tag : Hy (Fin 4)) (i : ℕˢ) :
    (Marquee.branchChoice (z := z.H) z.ribbon s tag i).Links (j.op z.upper.stage) (j.op (z.upper.matinee hs)) := by
  have e := j.ev (.inr hs) z.upper.stage (z.upper.matinee hs)
  unfold Marquee.branchChoice
  split
  · next h => exact (j.br h.2 ((show z.H.Ribbon from z.ribbon).gate_cheap i)).comp e
  · exact e

lemma link_jingle (i : z.H.Ports) : (z.H.jingle i).Links j.first (j.op z.upper.stage) :=
  j.vx (z.H.parcel_pass z.upper.stage i)

lemma link_pick (tag : Hy (Fin 4)) (pad : z.H.paddles) (k : ℕˢ) (i : z.H.Ports) :
    (z.upper.pick z.ribbon tag pad k s i).Links j.first (j.op z.upper.stage) := by
  unfold Marquee.pick; split
  · exact j.strut z.one z.upper.stage (z.upper.paddle_desc pad)
  split
  · next h => exact (j.vx (z.upper.session h.2)).comp ((z.link_choice j h.2 _ _).comp (z.link_jingle j i))

  · exact j.vx (z.H.notch_pass z.upper.stage (by (set_option backward.isDefEq.respectTransparency false in
                                                  have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                  let q3 : (Hy ℝ) := hnatCast (Params.ports (Showpiece.plates z.piece View.high Rack.solo).toParams)
                                                  have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                  let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                  let q6 := Tropic.Op.sub q5 2 q3
                                                  have q7 := Tropic.spot_intro q5 (({ base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q3) fun h => 2)) (Tropic.fork q5 3 (fun h => Params.loft
                                                    (H z).toParams ^ 2) (Tropic.fork q5 4 (fun h => Params.loft (H z).toParams ^ 2 + 2) fun h => Tropic.Op.sub q5 (Params.loft (H z).toParams ^ 2 + 2) q3)) } : (Tropic.Basis q5)) :) 3
                                                    (Params.loft (H z).toParams ^ 2 :) 13 rfl rfl
                                                  have q8 := Tropic.spot_intro q5 (({ base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q3) fun h => 2)) (Tropic.fork q5 3 (fun h => Params.loft
                                                    (H z).toParams ^ 2) (Tropic.fork q5 4 (fun h => Params.loft (H z).toParams ^ 2 + 2) fun h => Tropic.Op.sub q5 (Params.loft
                                                    (H z).toParams ^ 2 + 2) q3)) } : (Tropic.Basis q5)) :) 2 2 13 rfl rfl
                                                  have q9 := Tropic.spot_intro q5 (({ base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q3) fun h => 2)) (Tropic.fork q5 3 (fun h => Params.loft
                                                    (H z).toParams ^ 2) (Tropic.fork q5 4 (fun h => Params.loft (H z).toParams ^ 2 + 2) fun h => Tropic.Op.sub q5 (Params.loft (H z).toParams ^ 2 + 2) q3)) } : (Tropic.Basis q5)) :) 4
                                                    (Params.loft (H z).toParams ^ 2 + 2 :) 13 rfl rfl
                                                  have q10 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Params.loft (H z).toParams ^ 2 + 2 :)
                                                  have q11 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q7 _ _ q8 _ _ q9 q10)
                                                  have q12 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q5 _ 5 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 1 q3 13 rfl rfl) _ _ q9 (@Tropic.Op.subRow q5 _ q3)
                                                  have q13 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q5 _ q6 _ (@Tropic.spot_intro q5 _ 0 q6 13 rfl rfl) q3 _ (@Tropic.spot_intro q5 _ 1 q3 13 rfl rfl) _ _ q8 (@Tropic.Op.subRow q5 _ q3))
                                                  have q14 := Tropic.Lin.rzPlus _ _ _ q13 _ (Tropic.Lin.rzPlus _ _ _ q11 _ q12)
                                                  have q15 := Tropic.spot_intro q5 (({ base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q3) fun h => 2)) (Tropic.fork q5 3 (fun h => Params.loft
                                                    (H z).toParams ^ 2) (Tropic.fork q5 4 (fun h => Params.loft (H z).toParams ^ 2 + 2) fun h => Tropic.Op.sub q5 (Params.loft (H z).toParams ^ 2 + 2) q3)) } : (Tropic.Basis q5)) :) 5
                                                    (Tropic.Op.sub q5 (Params.loft (H z).toParams ^ 2 + 2) q3 :) 13 rfl rfl
                                                  have q16 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (Params.loft (H z).toParams ^ 2 + 2) q3) :) (@Tropic.Op.leSub q5 _ q3) (@And.left _ _ (@Params.ports_bounds _))
                                                  have q17 := Tropic.Lin.ofGood _ _ true q6 false _ _ q7 (@Tropic.Step.pow_even q5 _ _ 1 rfl)
                                                  have q18 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 3)) q17 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q15 q16)
                                                  have q19 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q14) _ q18
                                                  have q23 := fun (q1 : ¬2 ≤ q3) => have q21 := (fun (q20 : Tropic.Good q5 true true q6) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q5 _ q3) q20) :);
                                                    (Tropic.Lin.finish q5 (({ base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q3) fun h => 2)) (Tropic.fork q5 3 (fun h => Params.loft
                                                       (H z).toParams ^ 2) (Tropic.fork q5 4 (fun h => Params.loft (H z).toParams ^ 2 + 2) fun h => Tropic.Op.sub q5 (Params.loft
                                                       (H z).toParams ^ 2 + 2) q3)) } : (Tropic.Basis q5)) :) true q6 true (Tropic.Pack.spot (Nat.pow 13 0)) (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))
                                                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 13 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))))
                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) q19 0 (@Tropic.checked q5 _ _ 13 rfl rfl) q21 :)
                                                  exact Classical.byContradiction q23)) k)

lemma link_unsay : z.upper.unsay.Links (j.op z.upper.stage) (j.first.pow z.H.Ports) :=
  link_inv (link_copi (hg := by exact fun I => Plates.legal_jingle (H z) I) (z.link_jingle j)) _

lemma link_alarm (i : z.Guards) : (z.guard i).Links j.first j.first := by
  have k : (z.upper.select z.ribbon notches rowCount (ifst i)).Links j.first (j.op z.upper.stage) := by
    unfold Marquee.select; exact z.link_pick j _ _ _ _
  exact (link_eval (isnd i)).comp ((z.link_unsay j).comp k)

variable {c : Quote}

/-- Jam action at tube source. -/
def baseLine (h : z.H.Client c) :=
  (((j.op (h.wide rfl).1.width).pow Quota).prod (j.op (h.wide rfl).2.width)).prod
    (j.op (z.upper.cuff_width h))

set_option maxRecDepth 100000 in
lemma legal_baseLine : Legal (@baseLine z j) := by unfold baseLine; (set_option backward.isDefEq.respectTransparency false in
                                                                              let q9 := (H z).toSheets
                                                                              let q10 := q9.toChassis
                                                                              let q11 := q10.toParams
                                                                              let q13 := q11.G
                                                                              let q14 := Chassis.sigX q10
                                                                              let q15 := Chassis.C q10
                                                                              let q32 := (Showpiece.plates z.piece View.high Rack.solo).toParams
                                                                              let q33 : (Hy ℝ) := hnatCast (Params.ports q32)
                                                                              have q36 := instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℝ)))
                                                                              have q77 := fun {q74 : Quote} (q75 : Params.Client q11 q74) => Params.Wide.width (@And.left _ _ (@Params.Client.wide q11 q74 q75 (@rfl Bool _)))
                                                                              have q81 := fun {q78 : Quote} (q79 : Params.Client q11 q78) => Params.Wide.width (@And.right _ _ (@Params.Client.wide q11 q78 q79 (@rfl Bool _)))
                                                                              have q84 := fun {q82 : Quote} (q83 : Params.Client q11 q82) => Marquee.cuff_width (upper z) q83
                                                                              exact fun (q1 : Probe) => have q86 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Quote) (q5 : Plot q4) => have q73 := (fun
                                                                                (q6 : Probe) (q7 : NSA.Obj.El (Arr q6.obj q2.obj)) (q8 : ∀ (j : NSA.Obj.El q6.obj), Params.Client q11 (q4 (ieval q7 j))) (q12 : Plot q8) => have q17 := (fun
                                                                                (q16 : NSA.Obj.El q6.obj) => Quote.x._proof_1 (q4 (ieval q7 q16)) :); have q18 := (@legal_auto _ _ _ (instAllLegalEl (fixed
                                                                                (Option Unit))) Transfer.Prog.empty q6 :); have q19 := (Plot.app (@legal_ieval_const q6.obj q2.obj q7 q6) (plot_id q6) :);
                                                                                have q20 := (Transfer.Prog.plot_push _ (fun ρ => QuoteData) q18 (Plot.app (Plot.asLegal q5 q6) q19) :); have q21 := (@Plot.app _ _ _ _ _ _ _ _
                                                                                (@Sheets.legal_V true q9 q6) (fun i => Quote.x (q4 (ieval q7 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q17 q20) :); have q22 := (Plot.app (Plot.app
                                                                                (@Obj.legal_pow q13 q14 q15 q6) q21) (@legal_auto _ _ _ indexAllLegal Quota q6) :); have q24 := (fun (q23 : NSA.Obj.El q6.obj) => instSmallLevelHighQuota :);
                                                                                have q25 := (@Plot.app _ _ _ _ _ _ _ _ q22 q24 (@plot_proof q6 _ q24) :); have q27 := (fun (q26 : NSA.Obj.El q6.obj) => Quote.y._proof_1 (q4 (ieval q7 q26)) :);
                                                                                have q28 := (@Plot.app _ _ _ _ _ _ _ _ (@Sheets.legal_V true q9 q6) (fun i => Quote.y (q4 (ieval q7 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q27 q20) :);
                                                                                have q29 := (Plot.app (Plot.app (@Obj.legal_prod q13 q14 q15 q6) q25) q28 :); have q30 := (Plot.app (Plot.app (@Hom.legal_prod q13 q14 q15 q6) q29) q29 :);
                                                                                have q35 := (fun (q31 : NSA.Obj.El q6.obj) => @instSubHy._proof_1 ℝ Real.instSub q33 (Slot.mu (Quote.s (q4 (ieval q7 q31)))) :);
                                                                                have q37 := (@legal_auto _ _ _ q36 (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty q33) q6 :); have q40 := (fun
                                                                                (q38 : NSA.Obj.El q6.obj) => @instMulHy._proof_1 ℝ Real.instMul (Slot.t (Quote.s (q4 (ieval q7 q38)))) (Slot.ell (Quote.s (q4 (ieval q7 q38)))) :);
                                                                                have q42 := (fun (q41 : NSA.Obj.El q6.obj) => Slot.t._proof_1 (Quote.s (q4 (ieval q7 q41))) :); have q44 := (fun (q43 : NSA.Obj.El q6.obj) => Quote.s._proof_1
                                                                                (q4 (ieval q7 q43)) :); have q45 := (@Transfer.Prog.plot_push _ _ (fun ρ => Stamp) _ _ (fun i => Quote.s (q4 (ieval q7 i))) q18
                                                                                (@Transfer.Prog.plot_read _ _ _ _ _ _ q44 q20) :); have q46 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.t (Quote.s (q4 (ieval q7 i)))) q18
                                                                                (@Transfer.Prog.plot_read _ _ _ _ _ _ q42 q45) :); have q49 := (fun (q47 : NSA.Obj.El q6.obj) => HB.ell._proof_1 (Slot.I (Quote.s (q4 (ieval q7 q47)))) :);
                                                                                have q51 := (fun (q50 : NSA.Obj.El q6.obj) => Slot.I._proof_1 (Quote.s (q4 (ieval q7 q50))) :); have q52 := (@Transfer.Prog.plot_push _ _ (fun ρ => Band) _ _
                                                                                (fun i => Slot.I (Quote.s (q4 (ieval q7 i)))) q18 (@Transfer.Prog.plot_read _ _ _ _ _ _ q51 q45) :); have q53 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _
                                                                                (fun i => Slot.ell (Quote.s (q4 (ieval q7 i)))) q46 (@Transfer.Prog.plot_read _ _ _ _ _ _ q49 q52) :); have q54 := (@Transfer.Prog.plot_push _ _ (fun ρ =>
                                                                                ℝ) _ _ (fun i => Slot.mu (Quote.s (q4 (ieval q7 i)))) q37 (@Transfer.Prog.plot_read _ _ _ _ _ _ q40 q53) :); have q55 := (@Plot.app _ _ _ _ _ _ _ _
                                                                                (@Sheets.legal_V true q9 q6) (fun i => Params.cuff q32 (q4 (ieval q7 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q35 q54) :); have q56 := (Plot.app
                                                                                (@Plot.app q6 _ _ _ _ _ _ _ (@Plot.app q6 _ _ _ _ _ _ _ (@Plot.app q6 _ _ _ _ _ _ _ (@Hom.legal_prod q13 q14 q15 q6) _ q25) _ q25) _ q28) q28 :);
                                                                                have q57 := (Plot.app (Plot.app (@Hom.legal_pow q13 q14 q15 q6) q21) q21 :); have q58 := (@Plot.app _ _ _ _ _ _ _ _ (@Jam.legal_op (H z) ((upper z).grid) j q6)
                                                                                (fun i => Quote.x (q4 (ieval q7 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q17 q20) :); have q61 := (fun (q59 : NSA.Obj.El q6.obj) => have q60 := (And.left
                                                                                (Params.Client.wide (q8 q59) (@rfl Bool _)) :); (Params.Wide.width q60 :) :); have q62 := (@Plot.app _ _ _ _ _ _ _ _ q58 q61 (@plot_proof q6 _ q61) :);
                                                                                have q63 := (Plot.app (Plot.app q57 q62) (@legal_auto _ _ _ indexAllLegal Quota q6) :); have q64 := (@Plot.app _ _ _ _ _ _ _ _ q63 q24
                                                                                (@plot_proof q6 _ q24) :); have q67 := (fun (q65 : NSA.Obj.El q6.obj) => have q66 := (And.right (Params.Client.wide (q8 q65) (@rfl Bool _)) :);
                                                                                (Params.Wide.width q66 :) :); have q68 := (@Plot.app _ _ _ _ _ _ _ _ (@Plot.app q6 _ _ _ _ _ _ _ (@Jam.legal_op (H z) ((upper z).grid) j q6) _
                                                                                (@Transfer.Prog.plot_read _ _ _ _ _ _ q27 q20)) q67 (@plot_proof q6 _ q67) :); have q69 := (Plot.app (Plot.app (Plot.app q30 q55) q55) (Plot.app
                                                                                (Plot.app q56 q64) q68) :); have q71 := (fun (q70 : NSA.Obj.El q6.obj) => Marquee.cuff_width (upper z) (q8 q70) :); have q72 := (@Plot.app _ _ _ _ _ _ _ _
                                                                                (@Plot.app q6 _ _ _ _ _ _ _ (@Jam.legal_op (H z) ((upper z).grid) j q6) _ (@Transfer.Prog.plot_read _ _ _ _ _ _ q35 q54)) q71 (@plot_proof q6 _ q71) :);
                                                                                (Plot.app q69 q72 :) :); (@plot_fun q2 (fun i => Params.Client q11 (q4 i)) (fun i x => Hom (Obj.prod (Obj.prod (Obj.pow (Sheets.V q9 (Quote.x (q4 i))) Quota)
                                                                                (Sheets.V q9 (Quote.y (q4 i)))) (Sheets.V q9 (Params.cuff q32 (q4 i)))) (Obj.prod (Obj.prod (Obj.pow (Sheets.V q9 (Quote.x (q4 i))) Quota) (Sheets.V q9 (Quote.y
                                                                                (q4 i)))) (Sheets.V q9 (Params.cuff q32 (q4 i))))) (trivialSpace Unit) q15.zoneSpace (fun i => instLawTrivialSpaceUnit (Params.Client q11 (q4 i))) (fun i x =>
                                                                                Hom.instLawZoneSpace) (fun i h => Hom.prod (Hom.prod (Hom.pow (j.op (q77 h)) Quota) (j.op (q81 h))) (j.op (q84 h))) q73 :) :);
                                                                                (@plot_fun q1 (fun i => Quote) (fun i x => Params.Client q11 x → Hom (Obj.prod (Obj.prod (Obj.pow (Sheets.V q9 (Quote.x x)) Quota) (Sheets.V q9 (Quote.y x)))
                                                                                   (Sheets.V q9 (Params.cuff q32 x))) (Obj.prod (Obj.prod (Obj.pow (Sheets.V q9 (Quote.x x)) Quota) (Sheets.V q9 (Quote.y x))) (Sheets.V q9
                                                                                   (Params.cuff q32 x)))) (internalSpace Dyn) (Space.hom (trivialSpace Unit) q15.zoneSpace) (fun i => instLawElInternalSpaceDyn (fixed QuoteData)) (fun i x =>
                                                                                   instLawForallHom) (fun i {c} h => Hom.prod (Hom.prod (Hom.pow (j.op (q77 h)) Quota) (j.op (q81 h))) (j.op (q84 h))) q86 :))

lemma link_tube (h : z.H.Client c) {f : z.H.Cart} (hf : z.H.Filled c f) :
    (z.upper.tube c f).Links (z.baseLine j h) (j.first.pow z.H.Ports) :=
  let col := fun i => (j.br h.live ((hf i).cheap h (h.wide rfl).2)).comp
    (j.live_ev h.live (h.wide rfl).1.width)
  let issue := link_copair (link_neg (link_copi (hg := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_comp J) (legal_auto (Sheets.V (H z).toSheets (Quote.x c)) J)) (legal_auto (Sheets.X
                                                            (H z).toSheets (Quote.s c)) J)) (legal_auto (Sheets.X (H z).toSheets (Quote.s c)) J)) (Plot.app (Plot.app (Plates.legal_br (H z) J) (legal_auto (Quote.s c) J)) (Plot.app
                                                            (legal_ieval_const f J) a))) (legal_auto (Plates.ev (H z) (Quote.s c) (Quote.x c)) J)) col)) (j.live_ev h.live (h.wide rfl).2.width)
  let zips := link_copair (j.vx (h.live.mu.pass z.upper.stage (by (set_option backward.isDefEq.respectTransparency false in
                                                                   let q2 := (H z).toSettings
                                                                   let q3 := Scale.v q2.sharp
                                                                   let q4 : (Hy ℝ) := hnatCast (Params.ports (Showpiece.plates z.piece View.high Rack.solo).toParams)
                                                                   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                   let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                   let q7 := Slot.mu (Quote.s c) - q4
                                                                   let q8 := max q7 0
                                                                   let q9 := Tropic.Op.sub q6 q8 q7
                                                                   let q10 := Tropic.Step.zero q6
                                                                   let q11 := Tropic.Step.one q6
                                                                   let q12 := HB.ell (Slot.I (Quote.s c))
                                                                   let q13 : (Tropic.Basis q6) := { base := 25, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q4) fun h => Slot.t
                                                                                                      (Quote.s c) * Slot.ell (Quote.s c))) (Tropic.fork q6 3 (fun h => q9) (Tropic.fork q6 4 (fun h => q8) fun h => Tropic.Op.sub q6 q8 q10)))
                                                                                                      (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => q10) (Tropic.fork q6 7 (fun h => q11) fun h => Slot.mu (Quote.s c) + 1)) (Tropic.fork q6 9
                                                                     (fun h => Tropic.Op.sub q6 (Slot.mu (Quote.s c) + 1) q4) (Tropic.fork q6 10 (fun h => Tropic.Op.sub q6 q11 q12) fun h => q12))) }
                                                                   have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q13 3 q9 25 rfl rfl) _ _ (Tropic.spot_intro q6 q13 0 q7 25 rfl rfl) _ _ (Tropic.spot_intro q6 q13 4 q8 25 rfl rfl)
                                                                     (Tropic.Op.subRow q6 q8 q7)
                                                                   have q15 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q6 q13 _ _ (@Tropic.spot_intro q6 q13 5 _ 25 rfl rfl) q10 _ (@Tropic.spot_intro q6 q13 6 q10 25 rfl rfl) q8 _
                                                                     (Tropic.spot_intro q6 q13 4 q8 25 rfl rfl) (@Tropic.Op.subRow q6 q8 q10))
                                                                   have q16 := Tropic.spot_intro q6 q13 2 (Slot.t (Quote.s c) * Slot.ell (Quote.s c)) 25 rfl rfl
                                                                   have q17 := Tropic.Op.subRow q6 (Slot.t (Quote.s c) * Slot.ell (Quote.s c)) q4
                                                                   have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q13 0 q7 25 rfl rfl) _ _ (Tropic.spot_intro q6 q13 1 q4 25 rfl rfl) _ _ q16 q17
                                                                   have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q18) _ (Tropic.Lin.rzPlus _ _ _ q14 _ q15)
                                                                   have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q13 _ _ (@Tropic.spot_intro q6 q13 9 _ 25 rfl rfl) q4 _ (Tropic.spot_intro q6 q13 1 q4 25 rfl rfl) _ _
                                                                     (@Tropic.spot_intro q6 q13 8 _ 25 rfl rfl) (@Tropic.Op.subRow q6 _ q4)) _ (@Tropic.Lin.rzNeg q6 q13 _ (@Tropic.Lin.radd q6 q13 _ _
                                                                     (@Tropic.spot_intro q6 q13 10 _ 25 rfl rfl) q12 _ (@Tropic.spot_intro q6 q13 11 q12 25 rfl rfl) q11 _ (@Tropic.spot_intro q6 q13 7 q11 25 rfl rfl)
                                                                     (@Tropic.Op.subRow q6 q11 q12)))
                                                                   have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q13 _ (@Tropic.Lin.radd q6 q13 _ _ q16 q11 _ (@Tropic.spot_intro q6 q13 7 q11 25 rfl rfl) _ _
                                                                     (@Tropic.spot_intro q6 q13 8 _ 25 rfl rfl) rfl)) _ q20
                                                                   have q22 := Tropic.Lin.ofZero _ _ true q12 _ (Tropic.Lin.rzPlus _ _ _ q19 _ q21)
                                                                   have q23 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q10)
                                                                   have q24 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q6 q13 6 q10 25 rfl rfl) q23
                                                                   have q28 := fun (q26 : Tropic.Good q6 false false q12) => @Iff.mp (0 < q12) (¬Tropic.Good q6 true true q12) (Tropic.Op.ltNot q6 q10 q12) (HB.ell_pos (Slot.I (Quote.s c)))
                                                                     (Tropic.Step.of_zero q6 q12 true q26)
                                                                   have q30 := Tropic.Lin.ofGood _ _ false q8 true _ _ (Tropic.spot_intro q6 q13 6 q10 25 rfl rfl) rfl
                                                                   have q36 := @Nat.le_of_ble_eq_true (Nat.succ 300000000) 400000000 rfl
                                                                   have q37 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 300000000) (Q 400000000) q11) (@Iff.refl _) (Q_gap q36)
                                                                   have q38 := Tropic.Step.cmp_link q6 (Scale.v q2.h) (Q 400000000) q11 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q37)
                                                                   have q46 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (Slot.mu (Quote.s c) + 1) q4)) (Tropic.Op.leSub q6 (Slot.mu (Quote.s c) + 1) q4) (@Params.Extra.ports _ _
                                                                     (@Params.Live.offstage _ _ (@Params.Client.live _ c h)))
                                                                   have q47 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (@Tropic.spot_intro q6 q13 9 _ 25 rfl rfl) q46
                                                                   have q50 := fun (q48 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q11 q12)) => @Iff.mp (q12 < 1) _ (Tropic.Op.ltNot q6 q12 q11) (Slot.ell_lt (Quote.s c)) (@Iff.mpr _ _
                                                                     (@Tropic.Op.leSub q6 q11 q12) (@Tropic.Step.sign_cover q6 _ q48))
                                                                   have q51 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (@Tropic.spot_intro q6 q13 10 _ 25 rfl rfl) (Classical.byContradiction q50)
                                                                   have q52 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))) q47 (Tropic.Pack.spot (Nat.pow 25 10)) q51
                                                                   have q53 := Tropic.Lin.ofGood _ _ true q12 false _ _ (@Tropic.spot_intro q6 q13 5 _ 25 rfl rfl) (Tropic.Op.maxY q6 q7 q10)
                                                                   have q54 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 5)) q53 _ q52
                                                                   have q57 := fun (q1 : ¬AlmostLE q3 (Slot.mu (Quote.s c)) q4) => have q35 := (fun (q34 : ¬Tropic.Cmp q6 q3 q11 q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q34) :);
                                                                     have q39 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q35) q38 :); have q41 := (fun (q29 : ¬Tropic.Good q6 false false q9) =>
                                                                     have q31 := (Tropic.Lin.ofGood _ _ false q8 true _ _ (@Tropic.spot_intro q6 q13 5 _ 25 rfl rfl) (Tropic.Op.maxComp q6 q7 q10 q29) :); have q32 := (Tropic.Lin.plus _ _ _ _
                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))) q30 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))) q31 :); have q33 := (Tropic.Lin.plus _ _ _ _ _
                                                                     (@Tropic.Lin.ofZero q6 q13 _ q8 _ (@Tropic.Lin.radd q6 q13 _ _ (@Tropic.spot_intro q6 q13 5 _ 25 rfl rfl) q10 _ (Tropic.spot_intro q6 q13 6 q10 25 rfl rfl) q8 _
                                                                     (Tropic.spot_intro q6 q13 4 q8 25 rfl rfl) (@Tropic.Op.subRow q6 q8 q10))) _ q32 :); (Tropic.Lin.finish q6 q13 false q8 true (Tropic.Pack.spot (Nat.pow 25 4))
                                                                     (Tropic.spot_intro q6 q13 4 q8 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 6)))
                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                     (Nat.pow 25 5))))) q33 0 (@Tropic.checked q6 q13 _ 25 rfl rfl) q39 :) :); have q43 := (fun (q25 : Tropic.Cmp q6 (Tropic.Step.two q6) q12 q9) =>
                                                                     Tropic.Step.cmp_link _ _ _ _ q25 q28 (Classical.byContradiction q41) :); have q44 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                     (Tropic.spot_intro q6 q13 3 q9 25 rfl rfl) q43 :); have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 6)) q24 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                     (Nat.pow 25 3))) q44 :); have q55 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q22 _ q45) _ q54 :);
                                                                     (Tropic.Lin.finish q6 q13 true q12 true (Tropic.Pack.spot (Nat.pow 25 11)) (@Tropic.spot_intro _ _ 11 _ 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap
                                                                        (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 0)))
                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot
                                                                        (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                        (Nat.pow 25 2)) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                        (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7)))))))) (Tropic.Pack.plus
                                                                        (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.plus
                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.spot (Nat.pow 25 10))))) q55 0 (@Tropic.checked q6 q13 _ 25 rfl rfl) (@Iff.mp _ _
                                                                     (Tropic.Op.ltNot q6 q10 q12) (HB.ell_pos (Slot.I (Quote.s c)))) :)
                                                                   exact Classical.byContradiction q57))))
    (j.vx (z.H.pass_cursor (by (set_option backward.isDefEq.respectTransparency false in
                                have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                let q5 := Slot.t (Quote.s c)
                                let q6 := Tropic.Step.zero q4
                                have q8 := fun (q2 : ¬Tropic.Good q4 true false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 q6 q5) (Slot.t_pos (Quote.s c)) (Tropic.Step.sign_cover _ _ q2)
                                let q10 := HB.ell (Slot.I (Quote.s c))
                                have q12 := fun (q9 : ¬Tropic.Good q4 true false q10) => @Iff.mp (0 < q10) (¬Tropic.Good q4 true true q10) (Tropic.Op.ltNot q4 q6 q10) (HB.ell_pos (Slot.I (Quote.s c))) (Tropic.Step.sign_cover _ _ q9)
                                have q13 := Tropic.Step.prod_sign q4 q5 q10 (q5 * Slot.ell (Quote.s c)) rfl false false (Classical.byContradiction q8) (Classical.byContradiction q12)
                                exact Classical.byContradiction (fun (q1 : ¬0 ≤ Slot.mu (Quote.s c)) => q1 q13))) (z.upper.cuff_width h) z.upper.stage
      (show c.s.mu + z.H.cuff c ≤ₐ[_] _ from by unfold Params.cuff; (set_option backward.isDefEq.respectTransparency false in
                                                                     let q2 := (H z).toSettings
                                                                     let q3 := Scale.v q2.sharp
                                                                     let q4 : (Hy ℝ) := hnatCast (Params.ports (H z).toParams)
                                                                     let q5 := q4 - Slot.mu (Quote.s c)
                                                                     let q6 := Slot.mu (Quote.s c) + q5
                                                                     let q7 : (Hy ℝ) := hnatCast (Params.ports (Showpiece.plates z.piece View.high Rack.solo).toParams)
                                                                     have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                     let q9 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                                                                     have q10 := Tropic.Op.subRow q9 q4 (Slot.t (Quote.s c) * Slot.ell (Quote.s c))
                                                                     let q11 := q6 - q7
                                                                     let q12 := max q11 0
                                                                     let q13 := Tropic.Op.sub q9 q12 q11
                                                                     let q14 := Tropic.Step.zero q9
                                                                     let q15 := Tropic.Op.sub q9 q12 q14
                                                                     let q16 : (Tropic.Basis q9) := { base := 19, env := Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q5) fun h => Slot.t (Quote.s c) * Slot.ell (Quote.s c))
                                                                                                        (Tropic.fork q9 2 (fun h => q4) fun h => q6)) (Tropic.fork q9 5 (Tropic.fork q9 4 (fun h => q11) fun h => q13) (Tropic.fork q9 6
                                                                       (fun h => q12) (Tropic.fork q9 7 (fun h => q15) fun h => q14))) }
                                                                     have q17 := Tropic.spot_intro q9 q16 1 (Slot.t (Quote.s c) * Slot.ell (Quote.s c)) 19 rfl rfl
                                                                     have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q16 0 q5 19 rfl rfl) _ _ q17 _ _ (Tropic.spot_intro q9 q16 2 q4 19 rfl rfl) q10
                                                                     have q19 := Tropic.Lin.radd _ _ _ _ q17 _ _ (Tropic.spot_intro q9 q16 0 q5 19 rfl rfl) _ _ (Tropic.spot_intro q9 q16 3 q6 19 rfl rfl) rfl
                                                                     have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q18) _ q19
                                                                     have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q16 5 q13 19 rfl rfl) _ _ (Tropic.spot_intro q9 q16 4 q11 19 rfl rfl) _ _
                                                                       (Tropic.spot_intro q9 q16 6 q12 19 rfl rfl) (Tropic.Op.subRow q9 q12 q11)
                                                                     have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q16 _ (@Tropic.Lin.radd q9 q16 q11 _ (@Tropic.spot_intro q9 q16 4 q11 19 rfl rfl) q4 _
                                                                       (Tropic.spot_intro q9 q16 2 q4 19 rfl rfl) q6 _ (Tropic.spot_intro q9 q16 3 q6 19 rfl rfl) (@Tropic.Op.subRow q9 q6 q4))) _ q21
                                                                     have q23 := Tropic.Lin.ofZero _ _ false q12 _ (Tropic.Lin.rzPlus _ _ _ q20 _ q22)
                                                                     let q26 := Tropic.Step.one q9
                                                                     have q28 := @Nat.le_of_ble_eq_true (Nat.succ 300000000) 400000000 rfl
                                                                     have q29 := @Iff.mp _ (¬Tropic.Cmp q9 (Q 300000000) (Q 400000000) q26) (@Iff.refl _) (Q_gap q28)
                                                                     have q30 := Tropic.Step.cmp_link q9 (Scale.v q2.h) (Q 400000000) q26 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q29)
                                                                     have q33 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q16 4 q11 19 rfl rfl) _ _ (Tropic.spot_intro q9 q16 2 q4 19 rfl rfl) _ _
                                                                       (Tropic.spot_intro q9 q16 3 q6 19 rfl rfl) (Tropic.Op.subRow q9 q6 q4)
                                                                     have q34 := Tropic.Lin.rzPlus _ _ _ q33 _ (@Tropic.Lin.rzPlus q9 q16 _ (@Tropic.Lin.rzNeg q9 q16 _ q21) _ (@Tropic.Lin.radd q9 q16 q15 _
                                                                       (@Tropic.spot_intro q9 q16 7 q15 19 rfl rfl) q14 _ (@Tropic.spot_intro q9 q16 8 q14 19 rfl rfl) q12 _ (Tropic.spot_intro q9 q16 6 q12 19 rfl rfl)
                                                                       (@Tropic.Op.subRow q9 q12 q14)))
                                                                     have q35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q9 q16 _ q18 _ (@Tropic.Lin.rzNeg q9 q16 _ q19)) _ q34
                                                                     have q36 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q14)
                                                                     have q37 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q9 q16 8 q14 19 rfl rfl) q36
                                                                     have q46 := fun (q32 : ¬Tropic.Good q9 false false q13) => have q38 := (Tropic.Step.of_zero _ q15 true (Tropic.Op.maxComp q9 q11 q14 q32) :);
                                                                       have q39 := (Tropic.Lin.ofGood q9 q16 true q13 true q15 (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.spot_intro q9 q16 7 q15 19 rfl rfl) q38 :);
                                                                       have q40 := (Tropic.Lin.plus q9 q16 true q13 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))) q37 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) q39 :);
                                                                       have q41 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q35) _ q40 :); have q44 := (fun (q42 : Tropic.Good q9 true true q13) =>
                                                                       have q43 := (Tropic.Step.sign_zero _ q13 (Tropic.Op.maxX q9 q11 q14) q42 :); (q32 q43 :) :);
                                                                       (Tropic.Lin.finish q9 q16 true q13 true (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.spot_intro q9 q16 5 q13 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                          (Nat.pow 19 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap
                                                                          (Tropic.Pack.spot (Nat.pow 19 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 2)))
                                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5))
                                                                          (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7))
                                                                          (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))
                                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))) q41 0 (@Tropic.checked q9 q16 _ 19 rfl rfl) q44 :)
                                                                     have q52 := fun (q1 : ¬AlmostLE q3 q6 q7) => have q27 := (fun (q25 : ¬Tropic.Cmp q9 q3 q26 q12) => q1 (@Iff.mpr _ _ (@Iff.refl _) q25) :);
                                                                       have q31 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q27) q30 :); have q48 := (fun (q24 : Tropic.Cmp q9 (Tropic.Step.two q9) q12 q13) =>
                                                                       Tropic.Step.cmp_link _ _ _ _ q24 q31 (Classical.byContradiction q46) :); have q49 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                                       (Tropic.spot_intro q9 q16 5 q13 19 rfl rfl) q48 :); have q50 := (Tropic.Lin.plus _ _ _ _ _ q23 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) q49 :);
                                                                       (Tropic.Lin.finish q9 q16 false q12 true (Tropic.Pack.spot (Nat.pow 19 6)) (@Tropic.spot_intro _ _ 6 _ 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                          (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                          (Nat.pow 19 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                          (Nat.pow 19 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 2)))
                                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 4)))
                                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) q50 0 (@Tropic.checked q9 q16 _ 19 rfl rfl) q31 :)
                                                                     exact Classical.byContradiction q52))))
  (z.link_unsay j).comp (zips.comp (issue.prod link_id))

lemma base_clean (h : z.H.Client c) : Clean (m := z.high) (z.baseLine j h) :=
  have k : Clean (m := z.high) (j.op (h.wide rfl).1.width) := j.clean _
  clean_prod (clean_prod (k.pow (z.bareV _) (z.bareV _) _) (j.clean _)) (j.clean _)

/-- Jam actions give good symmetries of our request. -/
lemma good : z.ask.Good j.first :=
  ⟨j.clean _,fun i => Eq.symm (z.link_alarm j i),
    fun i => z.baseLine j (z.upstairs (z.client i)), by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (legal_baseLine z j J) (Plot.app (legal_quote z J) a)) (plot_proof fun i => upstairs z (client z (x i))),
    fun i => ⟨z.base_clean j _, Eq.symm (z.link_tube j _ (z.filled i))⟩⟩

/-- Setup from Arrow. -/
lemma setup (h : z.piece.Premiere) : Nonempty z.ask.Setup :=
  h.setup z.ask rfl z.good

end Roost
end OAI.NumberTheory.EllipticRank.Desk
