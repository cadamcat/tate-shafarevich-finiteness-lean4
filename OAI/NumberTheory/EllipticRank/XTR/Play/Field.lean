-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Play.CLT
public import OAI.NumberTheory.EllipticRank.XTR.Play.Linear
public import OAI.NumberTheory.EllipticRank.XTR.Play.Target
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Tail

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C}
open Gain

namespace Deck
variable {I : NSA.Obj.{0}}

open Classical in
/-- Temperature flag family (ray per temperature): run quantized
program; literal zero at zero. -/
def field (d : Deck E) (e : Seats I) (f : Fuel) (v : Temp I) : E.Ray :=
  if v = tempZero I then 0 else d.line (jump f) (stamp e (quant v)) plus N

set_option maxHeartbeats 4000000 in
theorem legal_field (d : Deck E) (e : Seats I) (f) :
    Legal (d.field e f) := by unfold field; (set_option backward.isDefEq.respectTransparency false in
                                             rename_i qi1
                                             have q16 := instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × ℕ)))
                                             exact fun (q1 : Probe) => have q24 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El (Temp I)) (q5 : Plot q4) => have q6 := (@legal_auto _ _ _
                                               (instAllLegalEl (GermKit.U.standard Type)) (Temp I) q2 :); have q7 := (@legal_auto _ _ _ (instAllLegalEl (Temp I)) (tempZero I) q2 :); have q8 := (Plot.app (Plot.app (Plot.app
                                               (legal_internal_eq q2) q6) q5) q7 :); have q9 := (@legal_auto _ _ _ (@Ray.instAllLegal G κ C E) 0 q2 :); have q10 := (Plot.app (@legal_line _ qi1 κ C E d q2)
                                               (@legal_auto _ _ _ Gain.instAllLegal (jump f) q2) :); have q12 := (fun (q11 : NSA.Obj.El q2.obj) => @stamp._proof_1 I e (quant (q4 q11)) :); have q13 := (@legal_auto _ _ _ (@instAllLegalEl _)
                                               (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) (fun ρ => Fin ρ.1.1.2 × ρ.1.2 ↪ Fin ρ.2) (Seats I) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => ℕ) (fixed ℕ)
                                               (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 505000000)) I)
                                               (QN 506000000)) e) q2 :); have q15 := (fun (q14 : NSA.Obj.El q2.obj) => @quant._proof_1 I (q4 q14) :); have q17 := (@legal_auto _ _ _ q16 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
                                               ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (QN 503500000)) q2 :); have q18 := (Transfer.Prog.plot_push _ (fun ρ =>
                                               ρ.1.2 → ℝ) q17 q5 :); have q19 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.1.2 → ℤ) _ _ (fun i => quant (q4 i)) q13 (@Transfer.Prog.plot_read _ _ _ _ _ _ q15 q18) :);
                                               have q20 := (@Plot.app _ _ _ _ _ _ _ _ q10 (fun i => stamp e (quant (q4 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q12 q19) :); have q21 := (Plot.app q20 (@legal_auto _ _ _
                                               (instAllLegalEl Bit) plus q2) :); have q22 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℕ)) N q2 :); (@plot_ite _ _ _ _ _ (fun i => Classical.propDecidable (q4 i = tempZero I)) _ _ q8 q9
                                               (Plot.app q21 q22) :) :); (@plot_fun q1 (fun i => NSA.Obj.El (Temp I)) (fun i x => Ray E) (internalSpace Dyn) (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0}) (@Obj.Flag.space G κ C)) (fun i =>
                                                                            instLawElInternalSpaceDyn (Temp I)) (fun i x => Ray.instLawHomInternalSpaceDynSpace) (fun (i : NSA.Obj.El q1.obj) => fun (v : NSA.Obj.El (Temp I)) => @ite (Ray E)
                                                                            (v = tempZero I) (Classical.propDecidable (v = tempZero I)) 0 (line d (jump f) (stamp e (quant v)) plus N)) q24 :))

variable {d : Deck E}

theorem Plays.field (p : d.Plays) (e : Seats I) (f) (v) :
    d.field e f v ≈ᵣ[peak G] d.line (jump f) (stamp e (quant v)) plus N := by
  unfold Deck.field; split
  · subst v; exact (p.line_zero _ _ (stamp_zero e)).symm
  · rfl

theorem Safe.on {ok} (s : d.Safe ok) (t) (g : Gain) (w i) :
    ok w ((g.on (d.tok t) w).cut i) := by
  obtain ⟨j,h⟩ := Ray.bend_cuts (d.duo t).fst (g.curve G) i
  change ok w (((d.tok t).bend (g.curve G)).cut i w)
  rw [h]; exact s ..

/-- Cuts selected among token cuts. -/
theorem Safe.field {ok} (s : d.Safe ok) (e : Seats I) (f) (v w i) :
    ok w ((d.field e f v w).cut i) := by
  unfold Deck.field; split
  · let g : Gain := ⟨0,le_rfl,by (set_option backward.isDefEq.respectTransparency false in
                                  have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                  let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                  have q4 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q3)
                                  have q6 := fun (q1 : ¬Scale.Mod polish 0) => Tropic.Step.cmp_z q3 (Scale.v polish) (Tropic.Step.zero q3) (Tropic.Step.one q3) q1 q4
                                  exact Classical.byContradiction q6)⟩
    let t := ipair (readName ∅) plus
    have : g.on (d.tok t) = 0 := by
      (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), Obj.Flag.rescore ((d.tok t).val w) (curve g G).run (curve g G).mono (curve g G).mod (curve g G).legal = 0 from (by
          set_option backward.isDefEq.respectTransparency false in
          rename_i qi1 _
          have q1 := @id (∀ (w : NSA.Obj.El E.Ω), (Gain.on g (d.tok t)).val w = Ray.val 0 w) q0
          exact Ray.pilot_eq _ _ q1)); intro z; (suffices q0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → (curve g G).run x = 0 from (by
                                                    set_option backward.isDefEq.respectTransparency false in
                                                    rename_i qi1 _
                                                    have q1 := @Obj.Stage.Eval.x G κ C (E.V z) ((d.tok t).val z) ((d.tok t).val z) (Obj.stageOf ((d.tok t).val z) ((d.tok t).val z))
                                                    have q2 := Obj.Stage.Eval.rescore q1 _ (@Curve.mono G (curve g G)) (@Curve.mod G (curve g G)) (@Curve.legal G (curve g G))
                                                    have q3 := @Obj.Stage.Eval.zero G κ C (E.V z) ((d.tok t).val z) ((d.tok t).val z) (Obj.stageOf ((d.tok t).val z) ((d.tok t).val z))
                                                    exact Obj.Stage.finish _ (Obj.Stage.Two.goal (Obj.Stage.Eval.eq_iff q2 q3)) q0)); intros; simp [curve,g]
    rw [← this]; exact s.on ..
  · exact s.on ..

theorem Box.field (box : d.Box maxRad) (e : Seats I) (f) (v w) :
    (d.field e f v w).box certRadius := by
  have k (t : Tok) :
      ((jump f * cool).on (d.tok t) w).box certRadius := by
    dsimp [_root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.eval_mk, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.pull_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.bit_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.cut_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Room.fixed_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.eval_mk, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Tray.lo_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.scale_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Player.Gain.open_on, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Tray.see_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.zero_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.inf_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.const_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.sup_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.top_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Tray.hi_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.bot_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.inf_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.sup_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Tray.up_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.add_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Tray.down_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.pull_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.bend_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.shift_val,HX.Obj.Flag.box]
    (suffices q0 : ∀ (x : NSA.Obj.El (fixed ℝ)), ∀ (y : NSA.Obj.El (fixed ℝ)), (Scale.Mod G x) → (Scale.Mod G y) → (@And (@Eq (NSA.Obj.El (fixed ℝ)) (hintCast (hfloor x)) x) (hintCast
       (-maxRad) ≤ x ∧ x ≤ hintCast maxRad)) → -certRadius ≤ (curve (jump f * cool) G).run x ∧ (curve (jump f * cool) G).run x ≤ certRadius from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        have q1 := @Obj.Stage.Eval.x G κ C (E.V w) ((d.tok t).val w) ((d.tok t).val w) (Obj.stageOf ((d.tok t).val w) ((d.tok t).val w))
        have q2 := Obj.Stage.Eval.rescore q1 _ (@Curve.mono G (curve (jump f * cool) G)) (@Curve.mod G (curve (jump f * cool) G)) (@Curve.legal G (curve (jump f * cool) G))
        have q3 := Obj.Stage.Eval.within_iff q2 (-certRadius) certRadius
        have q4 := Obj.Stage.usingHyp _ (Obj.Stage.Two.goal q3) (@Obj.Stage.Two.hyp G κ C _ _ _ _ _ _ (@stage_ZOn G κ C _ _ _ _ _ _ q1 _ _)) (box t w)
        exact Obj.Stage.finish _ q4 q0))
    intros; dsimp [curve]; (set_option backward.isDefEq.respectTransparency false in
                            rename_i qi1 _ _ _ qi2
                            let q2 := (jump f).val
                            let q3 := K⁻¹
                            let q4 := q2 * q3
                            let q5 := q4 * qi1
                            have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                            let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                            let q8 := Tropic.Step.zero q7
                            let q9 := Q 508000000
                            let q10 := @Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q2 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                              (Tropic.X.NF.setup q7) q3 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7))))
                            have q11 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q3 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                              (Tropic.X.NF.setup q7)))
                            have q12 := @Cash.Proof.preL _ (Tropic.X.NF.setup q7) q2 _ _ _ 1 q11
                            have q13 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q12 rfl
                            have q14 := Tropic.X.NF.mul q7 q2 q3 q4 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q2 (nat_lit 1) (@Cash.Proof.eps
                              (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7)))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q3 (nat_lit 1)
                              (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7)))) q10 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q4) (Tropic.X.NF.atom q7 q2) (Tropic.X.NF.atom q7 q3) q13
                            have q15 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) qi1 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                              (Tropic.X.NF.setup q7)))
                            have q16 := @Cash.Proof.preL _ (Tropic.X.NF.setup q7) q3 _ _ _ 1 q15
                            have q17 := @Cash.Proof.preL _ (Tropic.X.NF.setup q7) q2 _ _ _ 1 q16
                            have q18 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q17 rfl
                            let q19 := @Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q2 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                              (Tropic.X.NF.setup q7) q3 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) qi1 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7)))))
                            have q20 := Tropic.X.NF.mul q7 q4 qi1 q5 q10 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) qi1 (nat_lit 1)
                              (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7)))) q19 rfl q14 (Tropic.X.NF.atom q7 qi1) q18
                            have q22 := @Nat.le_of_ble_eq_true (Nat.succ 507400000) 508000000 rfl
                            let q23 := Q 507400000
                            let q24 := Tropic.Step.one q7
                            have q25 := @Iff.mp _ (¬Tropic.Cmp q7 q23 q9 q24) (@Iff.refl _) (Q_gap q22)
                            let q27 := Q 507000000
                            have q29 := fun (q26 : ¬Tropic.Good q7 true false q3) => @Iff.mp (0 < q27) (¬Tropic.Good q7 true true q27) (Tropic.Op.ltNot q7 q8 q27) (@And.left _ _ (@Q_large _)) (@Iff.mp _ _
                              (@Tropic.Step.inv_good q7 q27 q3 rfl _ _) (@Tropic.Step.sign_cover q7 q3 q26))
                            have q30 := Tropic.Step.prod_sign q7 q2 q3 q4 rfl false false (And.left (cost (jump f))) (Classical.byContradiction q29)
                            have q31 := Tropic.Op.aliasEq q7 (hintCast (-maxRad)) (-hintCast maxRad) (Cash.NSARules.int_neg maxRad)
                            have q32 := Tropic.Op.negRow q7 (hintCast (hnatCast (QN 507400000)))
                            have q33 := Tropic.Op.aliasEq q7 (hintCast (hnatCast (QN 507400000))) (hnatCast (QN 507400000)) (Cash.NSARules.int_nat (QN 507400000))
                            have q34 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (hnatCast (QN 507400000)) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El
                              (fixed ℝ)) (Tropic.X.NF.setup q7)))
                            have q35 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q34 (@Eq.refl Bool true)
                            have q36 := Tropic.X.NF.scale q7 (hnatCast (QN 507400000)) (hintCast (hnatCast (QN 507400000))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                              (Tropic.X.NF.setup q7) (hnatCast (QN 507400000)) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7)))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩)
                              (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (hnatCast (QN 507400000)) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7)))) 0 1 0 0 (@Eq.refl Bool true) q33
                              (Tropic.X.NF.atom q7 (hnatCast (QN 507400000))) q35
                            have q37 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (hnatCast (QN 507400000)) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El
                              (fixed ℝ)) (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q38 := Tropic.X.NF.sub _ q8 _ _ (@Cash.Proof.z (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7)) _ _ q32 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q8) q36 q37
                            let q39 := @Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (hnatCast (QN 507400000)) (nat_lit 1) (@Cash.Proof.eps
                              (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7)))
                            have q40 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q34 rfl
                            have q41 := Tropic.X.NF.scale q7 (-hintCast maxRad) (hintCast (-maxRad)) q39 q39 0 1 0 0 (@Eq.refl Bool true) q31 q38 q40
                            have q42 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) qi1 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                              (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q43 := @Cash.Proof.azr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q39
                            have q44 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q42 q43
                            have q45 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 (hintCast (-maxRad)) qi1) q41 (Tropic.X.NF.atom q7 qi1) q44
                            have q46 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 (hintCast (-maxRad)) qi1)) (Tropic.Op.leSub q7 (hintCast (-maxRad)) qi1) (And.left (@And.right _ _ qi2))
                            have q47 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.z (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7))
                            have q48 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q37 q42 q47
                            have q49 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ qi1 _ _ _ q45 q46) q48
                            let q51 := Tropic.Step.two q7
                            let q53 := Q 503000000
                            have q55 := fun (q52 : Tropic.Good q7 false false q53) => @Iff.mp (0 < q53) (¬Tropic.Good q7 true true q53) (Tropic.Op.ltNot q7 q8 q53) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q7 q53 true q52)
                            have q56 := Tropic.Step.cmp_link q7 (Scale.v (QS 503000000)) q53 q24 (@And.right _ _ (@QS_cmp _)) q55
                            let q57 := Q 503500000
                            let q58 := Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q53 q57) (Q 505000000)) q27) q23
                            have q59 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q7 q58)
                            have q60 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q59)
                            let q61 := Tropic.Step.cost q7 (Scale.v (QS 503000000))
                            let q62 := (launch f).val
                            let q63 := Tropic.Op.mul q7 q2 q57
                            have q64 := Tropic.spot_intro q7 ({ base := 31, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q61) fun h => q24) (Tropic.fork q7 2 (fun h => Scale.v (QS 503000000))
                                                                  (Tropic.fork q7 3 (fun h => q57) fun h => Tropic.Step.cost q7 q57))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => Q 505000000) fun h => Tropic.Step.cost q7 (Q 505000000))
                                                                  (Tropic.fork q7 7 (fun h => q27) (Tropic.fork q7 8 (fun h => Tropic.Step.cost q7 q27) fun h => q23)))) (Tropic.fork q7 14 (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h =>
                              Tropic.Step.cost q7 q23) fun h => q9) (Tropic.fork q7 12 (fun h => q3) (Tropic.fork q7 13 (fun h => q2) fun h => q4))) (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => qi1) fun h => q5) (Tropic.fork q7 17
                              (fun h => q62) (Tropic.fork q7 18 (fun h => q63) fun h => q53)))) }) 4 (Tropic.Step.cost q7 q57) 31 rfl rfl
                            have q65 := Tropic.Mag.marked _ _ _ _ _ q64 (Tropic.Mag.rightMark _ _ _ _ q60)
                            have q66 := @Nat.le_of_ble_eq_true (Nat.succ 503000000) 503500000 rfl
                            have q67 := @Iff.mp _ (¬Tropic.Cmp q7 q53 q57 q24) (@Iff.refl _) (Q_gap q66)
                            have q68 := Tropic.Mag.weak _ _ _ q51 _ _ (@Tropic.spot_intro q7 _ 3 q57 31 rfl rfl) _ _ q64 (Tropic.Step.cost_lb q7 q57) (Tropic.Step.cmp_z _ _ _ _ q67) (Tropic.Mag.twoMark q7 q58)
                            have q69 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ (@Tropic.spot_intro q7 _ 1 q24 31 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q65 _ q68)
                            have q70 := Tropic.spot_intro q7 ({ base := 31, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q61) fun h => q24) (Tropic.fork q7 2 (fun h => Scale.v (QS 503000000))
                                                                  (Tropic.fork q7 3 (fun h => q57) fun h => Tropic.Step.cost q7 q57))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => Q 505000000) fun h => Tropic.Step.cost q7 (Q 505000000))
                                                                  (Tropic.fork q7 7 (fun h => q27) (Tropic.fork q7 8 (fun h => Tropic.Step.cost q7 q27) fun h => q23)))) (Tropic.fork q7 14 (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h =>
                              Tropic.Step.cost q7 q23) fun h => q9) (Tropic.fork q7 12 (fun h => q3) (Tropic.fork q7 13 (fun h => q2) fun h => q4))) (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => qi1) fun h => q5) (Tropic.fork q7 17
                              (fun h => q62) (Tropic.fork q7 18 (fun h => q63) fun h => q53)))) }) 1 q24 31 rfl rfl
                            have q71 := Tropic.spot_intro q7 ({ base := 31, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q61) fun h => q24) (Tropic.fork q7 2 (fun h => Scale.v (QS 503000000))
                                                                  (Tropic.fork q7 3 (fun h => q57) fun h => Tropic.Step.cost q7 q57))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => Q 505000000) fun h => Tropic.Step.cost q7 (Q 505000000))
                                                                  (Tropic.fork q7 7 (fun h => q27) (Tropic.fork q7 8 (fun h => Tropic.Step.cost q7 q27) fun h => q23)))) (Tropic.fork q7 14 (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h =>
                              Tropic.Step.cost q7 q23) fun h => q9) (Tropic.fork q7 12 (fun h => q3) (Tropic.fork q7 13 (fun h => q2) fun h => q4))) (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => qi1) fun h => q5) (Tropic.fork q7 17
                              (fun h => q62) (Tropic.fork q7 18 (fun h => q63) fun h => q53)))) }) 3 q57 31 rfl rfl
                            have q72 := Tropic.checked q7 ({ base := 31, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q61) fun h => q24) (Tropic.fork q7 2 (fun h => Scale.v (QS 503000000))
                                                               (Tropic.fork q7 3 (fun h => q57) fun h => Tropic.Step.cost q7 q57))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => Q 505000000) fun h => Tropic.Step.cost q7 (Q 505000000))
                                                               (Tropic.fork q7 7 (fun h => q27) (Tropic.fork q7 8 (fun h => Tropic.Step.cost q7 q27) fun h => q23)))) (Tropic.fork q7 14 (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h =>
                              Tropic.Step.cost q7 q23) fun h => q9) (Tropic.fork q7 12 (fun h => q3) (Tropic.fork q7 13 (fun h => q2) fun h => q4))) (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => qi1) fun h => q5) (Tropic.fork q7 17
                              (fun h => q62) (Tropic.fork q7 18 (fun h => q63) fun h => q53)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus
                              (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                              (Nat.pow 31 3))))))) 31 rfl rfl
                            have q73 := Tropic.Mag.forceOut _ _ _ _ _ _ q70 _ _ q71 q67 q56 _ q69 q72
                            have q74 := @Nat.le_of_ble_eq_true (Nat.succ 503500000) 505000000 rfl
                            have q75 := @Iff.mp _ (¬Tropic.Cmp q7 q57 (Q 505000000) q24) (@Iff.refl _) (Q_gap q74)
                            have q76 := Tropic.spot_intro q7 ({ base := 31, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q61) fun h => q24) (Tropic.fork q7 2 (fun h => Scale.v (QS 503000000))
                                                                  (Tropic.fork q7 3 (fun h => q57) fun h => Tropic.Step.cost q7 q57))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => Q 505000000) fun h => Tropic.Step.cost q7 (Q 505000000))
                                                                  (Tropic.fork q7 7 (fun h => q27) (Tropic.fork q7 8 (fun h => Tropic.Step.cost q7 q27) fun h => q23)))) (Tropic.fork q7 14 (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h =>
                              Tropic.Step.cost q7 q23) fun h => q9) (Tropic.fork q7 12 (fun h => q3) (Tropic.fork q7 13 (fun h => q2) fun h => q4))) (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => qi1) fun h => q5) (Tropic.fork q7 17
                              (fun h => q62) (Tropic.fork q7 18 (fun h => q63) fun h => q53)))) }) 5 (Q 505000000) 31 rfl rfl
                            have q77 := Tropic.spot_intro q7 ({ base := 31, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q61) fun h => q24) (Tropic.fork q7 2 (fun h => Scale.v (QS 503000000))
                                                                  (Tropic.fork q7 3 (fun h => q57) fun h => Tropic.Step.cost q7 q57))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => Q 505000000) fun h => Tropic.Step.cost q7 (Q 505000000))
                                                                  (Tropic.fork q7 7 (fun h => q27) (Tropic.fork q7 8 (fun h => Tropic.Step.cost q7 q27) fun h => q23)))) (Tropic.fork q7 14 (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h =>
                              Tropic.Step.cost q7 q23) fun h => q9) (Tropic.fork q7 12 (fun h => q3) (Tropic.fork q7 13 (fun h => q2) fun h => q4))) (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => qi1) fun h => q5) (Tropic.fork q7 17
                              (fun h => q62) (Tropic.fork q7 18 (fun h => q63) fun h => q53)))) }) 6 (Tropic.Step.cost q7 (Q 505000000)) 31 rfl rfl
                            have q78 := Tropic.Mag.weak _ _ _ q51 _ _ q76 _ _ q77 (Tropic.Step.cost_lb q7 (Q 505000000)) (Tropic.Step.cmp_z _ _ _ _ q75) (Tropic.Mag.twoMark q7 q58)
                            have q79 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 _ q58 _ _ (@Tropic.spot_intro q7 _ 6 _ 31 rfl rfl) (@Tropic.Mag.rightMark q7 q58 _ _ (Tropic.Mag.leftMark _ _ _ _ q59))) _ q78
                            have q80 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ q58 _ (@Tropic.Mag.ofOne q7 _ _ q70)) _ q79
                            have q81 := Tropic.checked q7 ({ base := 31, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q61) fun h => q24) (Tropic.fork q7 2 (fun h => Scale.v (QS 503000000))
                                                               (Tropic.fork q7 3 (fun h => q57) fun h => Tropic.Step.cost q7 q57))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => Q 505000000) fun h => Tropic.Step.cost q7 (Q 505000000))
                                                               (Tropic.fork q7 7 (fun h => q27) (Tropic.fork q7 8 (fun h => Tropic.Step.cost q7 q27) fun h => q23)))) (Tropic.fork q7 14 (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h =>
                              Tropic.Step.cost q7 q23) fun h => q9) (Tropic.fork q7 12 (fun h => q3) (Tropic.fork q7 13 (fun h => q2) fun h => q4))) (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => qi1) fun h => q5) (Tropic.fork q7 17
                              (fun h => q62) (Tropic.fork q7 18 (fun h => q63) fun h => q53)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus
                              (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.Pack.swap (Tropic.Pack.spot
                              (Nat.pow 31 5))))))) 31 rfl rfl
                            have q82 := Tropic.Mag.forceOut _ _ _ _ _ _ q70 _ _ q76 q75 q56 _ q80 q81
                            have q83 := @Nat.le_of_ble_eq_true (Nat.succ 505000000) 507000000 rfl
                            have q84 := @Iff.mp _ (¬Tropic.Cmp q7 (Q 505000000) q27 q24) (@Iff.refl _) (Q_gap q83)
                            have q85 := Tropic.spot_intro q7 ({ base := 31, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q61) fun h => q24) (Tropic.fork q7 2 (fun h => Scale.v (QS 503000000))
                                                                  (Tropic.fork q7 3 (fun h => q57) fun h => Tropic.Step.cost q7 q57))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => Q 505000000) fun h => Tropic.Step.cost q7 (Q 505000000))
                                                                  (Tropic.fork q7 7 (fun h => q27) (Tropic.fork q7 8 (fun h => Tropic.Step.cost q7 q27) fun h => q23)))) (Tropic.fork q7 14 (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h =>
                              Tropic.Step.cost q7 q23) fun h => q9) (Tropic.fork q7 12 (fun h => q3) (Tropic.fork q7 13 (fun h => q2) fun h => q4))) (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => qi1) fun h => q5) (Tropic.fork q7 17
                              (fun h => q62) (Tropic.fork q7 18 (fun h => q63) fun h => q53)))) }) 7 q27 31 rfl rfl
                            have q86 := Tropic.spot_intro q7 ({ base := 31, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q61) fun h => q24) (Tropic.fork q7 2 (fun h => Scale.v (QS 503000000))
                                                                  (Tropic.fork q7 3 (fun h => q57) fun h => Tropic.Step.cost q7 q57))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => Q 505000000) fun h => Tropic.Step.cost q7 (Q 505000000))
                                                                  (Tropic.fork q7 7 (fun h => q27) (Tropic.fork q7 8 (fun h => Tropic.Step.cost q7 q27) fun h => q23)))) (Tropic.fork q7 14 (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h =>
                              Tropic.Step.cost q7 q23) fun h => q9) (Tropic.fork q7 12 (fun h => q3) (Tropic.fork q7 13 (fun h => q2) fun h => q4))) (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => qi1) fun h => q5) (Tropic.fork q7 17
                              (fun h => q62) (Tropic.fork q7 18 (fun h => q63) fun h => q53)))) }) 8 (Tropic.Step.cost q7 q27) 31 rfl rfl
                            have q87 := Tropic.Mag.weak _ _ _ q51 _ _ q85 _ _ q86 (Tropic.Step.cost_lb q7 q27) (Tropic.Step.cmp_z _ _ _ _ q84) (Tropic.Mag.twoMark q7 q58)
                            have q88 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 _ q58 q27 _ (@Tropic.spot_intro q7 _ 8 _ 31 rfl rfl) (@Tropic.Mag.rightMark q7 q58 _ q27 q59)) _ q87
                            have q89 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ q58 _ (@Tropic.Mag.ofOne q7 _ _ q70)) _ q88
                            have q90 := Tropic.checked q7 ({ base := 31, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q61) fun h => q24) (Tropic.fork q7 2 (fun h => Scale.v (QS 503000000))
                                                               (Tropic.fork q7 3 (fun h => q57) fun h => Tropic.Step.cost q7 q57))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => Q 505000000) fun h => Tropic.Step.cost q7 (Q 505000000))
                                                               (Tropic.fork q7 7 (fun h => q27) (Tropic.fork q7 8 (fun h => Tropic.Step.cost q7 q27) fun h => q23)))) (Tropic.fork q7 14 (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h =>
                              Tropic.Step.cost q7 q23) fun h => q9) (Tropic.fork q7 12 (fun h => q3) (Tropic.fork q7 13 (fun h => q2) fun h => q4))) (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => qi1) fun h => q5) (Tropic.fork q7 17
                              (fun h => q62) (Tropic.fork q7 18 (fun h => q63) fun h => q53)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus
                              (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.Pack.swap (Tropic.Pack.spot
                              (Nat.pow 31 7))))))) 31 rfl rfl
                            have q91 := Tropic.Mag.forceOut _ _ _ _ _ _ q70 _ _ q85 q84 q56 _ q89 q90
                            have q92 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q73 q82) q91
                            have q93 := @Nat.le_of_ble_eq_true (Nat.succ 507000000) 507400000 rfl
                            have q94 := @Iff.mp _ (¬Tropic.Cmp q7 q27 q23 q24) (@Iff.refl _) (Q_gap q93)
                            have q95 := Tropic.spot_intro q7 ({ base := 31, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q61) fun h => q24) (Tropic.fork q7 2 (fun h => Scale.v (QS 503000000))
                                                                  (Tropic.fork q7 3 (fun h => q57) fun h => Tropic.Step.cost q7 q57))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => Q 505000000) fun h => Tropic.Step.cost q7 (Q 505000000))
                                                                  (Tropic.fork q7 7 (fun h => q27) (Tropic.fork q7 8 (fun h => Tropic.Step.cost q7 q27) fun h => q23)))) (Tropic.fork q7 14 (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h =>
                              Tropic.Step.cost q7 q23) fun h => q9) (Tropic.fork q7 12 (fun h => q3) (Tropic.fork q7 13 (fun h => q2) fun h => q4))) (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => qi1) fun h => q5) (Tropic.fork q7 17
                              (fun h => q62) (Tropic.fork q7 18 (fun h => q63) fun h => q53)))) }) 9 q23 31 rfl rfl
                            have q96 := Tropic.spot_intro q7 ({ base := 31, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q61) fun h => q24) (Tropic.fork q7 2 (fun h => Scale.v (QS 503000000))
                                                                  (Tropic.fork q7 3 (fun h => q57) fun h => Tropic.Step.cost q7 q57))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => Q 505000000) fun h => Tropic.Step.cost q7 (Q 505000000))
                                                                  (Tropic.fork q7 7 (fun h => q27) (Tropic.fork q7 8 (fun h => Tropic.Step.cost q7 q27) fun h => q23)))) (Tropic.fork q7 14 (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h =>
                              Tropic.Step.cost q7 q23) fun h => q9) (Tropic.fork q7 12 (fun h => q3) (Tropic.fork q7 13 (fun h => q2) fun h => q4))) (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => qi1) fun h => q5) (Tropic.fork q7 17
                              (fun h => q62) (Tropic.fork q7 18 (fun h => q63) fun h => q53)))) }) 10 (Tropic.Step.cost q7 q23) 31 rfl rfl
                            have q97 := Tropic.Mag.weak _ _ _ q51 _ _ q95 _ _ q96 (Tropic.Step.cost_lb q7 q23) (Tropic.Step.cmp_z _ _ _ _ q94) (Tropic.Mag.twoMark q7 q58)
                            have q98 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 _ q58 q23 _ (@Tropic.spot_intro q7 _ 10 _ 31 rfl rfl) (@Tropic.Mag.rightMark q7 q58 _ q23 (Tropic.Mag.rootMark q7 q58))) _ q97
                            have q99 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ q58 _ (@Tropic.Mag.ofOne q7 _ _ q70)) _ q98
                            have q100 := Tropic.checked q7 ({ base := 31, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q61) fun h => q24) (Tropic.fork q7 2 (fun h => Scale.v (QS 503000000))
                                                                (Tropic.fork q7 3 (fun h => q57) fun h => Tropic.Step.cost q7 q57))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => Q 505000000) fun h => Tropic.Step.cost q7 (Q 505000000))
                                                                (Tropic.fork q7 7 (fun h => q27) (Tropic.fork q7 8 (fun h => Tropic.Step.cost q7 q27) fun h => q23)))) (Tropic.fork q7 14 (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h =>
                              Tropic.Step.cost q7 q23) fun h => q9) (Tropic.fork q7 12 (fun h => q3) (Tropic.fork q7 13 (fun h => q2) fun h => q4))) (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => qi1) fun h => q5) (Tropic.fork q7 17
                              (fun h => q62) (Tropic.fork q7 18 (fun h => q63) fun h => q53)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus
                              (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.swap (Tropic.Pack.spot
                              (Nat.pow 31 9))))))) 31 rfl rfl
                            have q101 := Tropic.Mag.forceOut _ _ _ _ _ _ q70 _ _ q95 q94 q56 _ q99 q100
                            have q102 := Tropic.Mag.ofUnit _ _ q58 _ (@Tropic.Mag.negUnit q7 _ _ (@Tropic.Mag.ofInv q7 _ q27 _ q85 q3 _ (@Tropic.spot_intro q7 _ 12 q3 31 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q84)))
                            have q106 := Tropic.spot_intro q7 ({ base := 31, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q61) fun h => q24) (Tropic.fork q7 2 (fun h => Scale.v (QS 503000000))
                                                                   (Tropic.fork q7 3 (fun h => q57) fun h => Tropic.Step.cost q7 q57))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => Q 505000000) fun h => Tropic.Step.cost q7 (Q 505000000))
                                                                   (Tropic.fork q7 7 (fun h => q27) (Tropic.fork q7 8 (fun h => Tropic.Step.cost q7 q27) fun h => q23)))) (Tropic.fork q7 14 (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h =>
                              Tropic.Step.cost q7 q23) fun h => q9) (Tropic.fork q7 12 (fun h => q3) (Tropic.fork q7 13 (fun h => q2) fun h => q4))) (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => qi1) fun h => q5) (Tropic.fork q7 17
                              (fun h => q62) (Tropic.fork q7 18 (fun h => q63) fun h => q53)))) }) 13 q2 31 rfl rfl
                            have q107 := Tropic.spot_intro q7 ({ base := 31, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q61) fun h => q24) (Tropic.fork q7 2 (fun h => Scale.v (QS 503000000))
                                                                   (Tropic.fork q7 3 (fun h => q57) fun h => Tropic.Step.cost q7 q57))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => Q 505000000) fun h => Tropic.Step.cost q7 (Q 505000000))
                                                                   (Tropic.fork q7 7 (fun h => q27) (Tropic.fork q7 8 (fun h => Tropic.Step.cost q7 q27) fun h => q23)))) (Tropic.fork q7 14 (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h =>
                              Tropic.Step.cost q7 q23) fun h => q9) (Tropic.fork q7 12 (fun h => q3) (Tropic.fork q7 13 (fun h => q2) fun h => q4))) (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => qi1) fun h => q5) (Tropic.fork q7 17
                              (fun h => q62) (Tropic.fork q7 18 (fun h => q63) fun h => q53)))) }) 12 q3 31 rfl rfl
                            have q108 := Tropic.spot_intro q7 ({ base := 31, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q61) fun h => q24) (Tropic.fork q7 2 (fun h => Scale.v (QS 503000000))
                                                                   (Tropic.fork q7 3 (fun h => q57) fun h => Tropic.Step.cost q7 q57))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => Q 505000000) fun h => Tropic.Step.cost q7 (Q 505000000))
                                                                   (Tropic.fork q7 7 (fun h => q27) (Tropic.fork q7 8 (fun h => Tropic.Step.cost q7 q27) fun h => q23)))) (Tropic.fork q7 14 (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h =>
                              Tropic.Step.cost q7 q23) fun h => q9) (Tropic.fork q7 12 (fun h => q3) (Tropic.fork q7 13 (fun h => q2) fun h => q4))) (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => qi1) fun h => q5) (Tropic.fork q7 17
                              (fun h => q62) (Tropic.fork q7 18 (fun h => q63) fun h => q53)))) }) 14 q4 31 rfl rfl
                            let q118 := Tropic.Op.inv q7 q57
                            have q120 := fun (q117 : ¬Tropic.Good q7 true false q118) => @Iff.mp (0 < q57) (¬Tropic.Good q7 true true q57) (Tropic.Op.ltNot q7 q8 q57) (@And.left _ _ (@Q_large _)) (@Iff.mp _ _
                              (@Tropic.Step.inv_good q7 q57 q118 rfl _ _) (@Tropic.Step.sign_cover q7 q118 q117))
                            have q121 := Iff.mp (@Tropic.Step.inv_good q7 q57 _ rfl _ _) (Classical.byContradiction q120)
                            have q122 := Tropic.Step.prod_sign q7 q2 q57 q63 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q63) false false (And.left (cost (jump f))) q121
                            let q123 := q62 / δ
                            have q124 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q118 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                              (Tropic.X.NF.setup q7)))
                            have q125 := @Cash.Proof.preL _ (Tropic.X.NF.setup q7) q62 _ _ _ 1 q124
                            have q126 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q125 (@Eq.refl Bool true)
                            have q127 := Tropic.X.NF.mul _ q62 _ q123 _ _ _ (Tropic.Op.divRow q7 q62 q57) (Tropic.X.NF.atom q7 q62) (Tropic.X.NF.atom q7 q118) q126
                            have q128 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q62 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                              (Tropic.X.NF.setup q7) q118 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7)))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q129 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                              (Tropic.X.NF.setup q7) q2 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7))))
                            have q130 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q128 q129
                            have q131 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q2 q123) (Tropic.X.NF.atom q7 q2) q127 q130
                            have q132 := @Cash.Proof.preL _ (Tropic.X.NF.setup q7) q57 _ _ _ 1 q124
                            have q133 := @Cash.Proof.preR _ (Tropic.X.NF.setup q7) q62 _ _ _ 1 q132
                            have q134 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q133 (@Eq.refl Bool true)
                            have q135 := @Cash.Proof.epsR (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q57 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                              (Tropic.X.NF.setup q7)))
                            have q136 := @Cash.Proof.preR _ (Tropic.X.NF.setup q7) q2 _ _ _ 1 q135
                            have q137 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q136 rfl
                            have q138 := @Cash.Proof.ajs (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                              (Tropic.X.NF.setup q7) q62 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q57 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q118 (nat_lit 1)
                              (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7)))))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q2
                              (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q57 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7)))))
                            have q139 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ q134 q137 q138
                            have q140 := Tropic.X.NF.mul _ q57 _ (Tropic.Op.mul q7 q57 (Tropic.Op.sub q7 q2 q123)) _ _ _ rfl (Tropic.X.NF.atom q7 q57) q131 q139
                            have q141 := Tropic.Step.of_zero _ _ true (@Tropic.Step.prod_right q7 q57 _ _ rfl (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q2 q123) (@jump_gain f)))
                            have q142 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q2 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                              (Tropic.X.NF.setup q7) q57 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7)))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q143 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q62 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                              (Tropic.X.NF.setup q7) q57 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q118 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7))))) (⟨0, 1, 0⟩)
                              (⟨1, 0, 0⟩) rfl
                            have q144 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q142 q143 q47
                            have q145 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q63 _ _ _ q140 q141) q144
                            have q146 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q62 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                              (Tropic.X.NF.setup q7)))
                            have q147 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q146 rfl
                            have q148 := @Cash.Proof.epsR (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q57 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                              (Tropic.X.NF.setup q7) q118 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7))))
                            have q149 := @Cash.Proof.preR _ (Tropic.X.NF.setup q7) q62 _ _ _ 1 q148
                            have q150 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q149 (@Eq.refl Bool true)
                            have q151 := @Cash.Proof.ajs (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                              (Tropic.X.NF.setup q7) q62 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7)))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El
                              (fixed ℝ)) (Tropic.X.NF.setup q7) q62 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q57 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q118 (nat_lit 1)
                              (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7))))))
                            have q152 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ q147 q150 q151
                            have q153 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (@Tropic.Op.mul q7 (Tropic.Op.sub q7 (Tropic.Op.mul q7 q57 q118) q24) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre
                              (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q62 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7)))))
                            have q154 := Tropic.Op.subRow q7 (Tropic.Op.mul q7 q57 q118) q24
                            have q155 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Op.mul q7 q57 q118)
                            have q156 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q132 rfl
                            have q157 := Tropic.X.NF.mul _ q57 _ (Tropic.Op.mul q7 q57 q118) _ _ _ q155 (Tropic.X.NF.atom q7 q57) (Tropic.X.NF.atom q7 q118) q156
                            have q158 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q159 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                              (Tropic.X.NF.setup q7) q57 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q118 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7)))))
                            have q160 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q158 q159
                            have q161 := Tropic.X.NF.sub _ _ _ _ _ _ _ q154 q157 (Tropic.X.NF.one q7) q160
                            have q162 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q62 (nat_lit 1)
                              (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7))))
                            have q163 := Tropic.X.NF.mul _ _ _ _ _ _ _ q153 q161 q162 q152
                            have q164 := Tropic.Step.of_zero _ (@Tropic.Op.mul q7 (Tropic.Op.sub q7 (Tropic.Op.mul q7 q57 q118) q24) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El
                              (fixed ℝ)) (Tropic.X.NF.setup q7) q62 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7))))) true (@Tropic.X.clearEq q7 q57 q118 _ rfl (Tropic.Step.cmp_z _ _ _ _ q67))
                            have q165 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q62 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                              (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q166 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q62 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                              (Tropic.X.NF.setup q7) q57 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q118 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7))))) (⟨1, 0, 0⟩)
                              (⟨0, 1, 0⟩) rfl
                            have q167 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q166 q165 q47
                            have q168 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q63 _ _ _ q163 q164) q167
                            have q169 := @Cash.Proof.azr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                              (Tropic.X.NF.setup q7) q2 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q57 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7)))))
                            have q170 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q166 q169
                            have q171 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                              (Tropic.X.NF.setup q7) q2 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q57 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7))))) (@Cash.Proof.leaf
                              (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q62 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7))))
                            have q172 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q170 q171
                            have q173 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q62 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                              (Tropic.X.NF.setup q7))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q175 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q165 q169
                            have q177 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q57 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                              (Tropic.X.NF.setup q7)))
                            have q178 := @Cash.Proof.preL _ (Tropic.X.NF.setup q7) q2 _ _ _ 1 q177
                            have q179 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q178 rfl
                            have q180 := Tropic.X.NF.mul q7 q2 q57 q63 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q2 (nat_lit 1)
                              (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7)))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q57
                              (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7)))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                              (Tropic.X.NF.setup q7) q2 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q57 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7))))) (@Eq.refl (NSA.Obj.El
                              (fixed ℝ)) q63) (Tropic.X.NF.atom q7 q2) (Tropic.X.NF.atom q7 q57) q179
                            have q181 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q2 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                              (Tropic.X.NF.setup q7) q57 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7)))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q190 := fun (q188 : Tropic.Good q7 false false q61) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q188)
                            have q195 := Tropic.spot_intro q7 ({ base := 31, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q61) fun h => q24) (Tropic.fork q7 2 (fun h => Scale.v (QS 503000000))
                                                                   (Tropic.fork q7 3 (fun h => q57) fun h => Tropic.Step.cost q7 q57))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => Q 505000000) fun h => Tropic.Step.cost q7 (Q 505000000))
                                                                   (Tropic.fork q7 7 (fun h => q27) (Tropic.fork q7 8 (fun h => Tropic.Step.cost q7 q27) fun h => q23)))) (Tropic.fork q7 14 (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h =>
                              Tropic.Step.cost q7 q23) fun h => q9) (Tropic.fork q7 12 (fun h => q3) (Tropic.fork q7 13 (fun h => q2) fun h => q4))) (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => qi1) fun h => q5) (Tropic.fork q7 17
                              (fun h => q62) (Tropic.fork q7 18 (fun h => q63) fun h => q53)))) }) 19 q53 31 rfl rfl
                            have q196 := @Iff.mp _ (¬Tropic.Cmp q7 q51 q53 q24) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                            have q197 := Tropic.checked q7 ({ base := 31, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q61) fun h => q24) (Tropic.fork q7 2 (fun h => Scale.v (QS 503000000))
                                                                (Tropic.fork q7 3 (fun h => q57) fun h => Tropic.Step.cost q7 q57))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => Q 505000000) fun h => Tropic.Step.cost q7 (Q 505000000))
                                                                (Tropic.fork q7 7 (fun h => q27) (Tropic.fork q7 8 (fun h => Tropic.Step.cost q7 q27) fun h => q23)))) (Tropic.fork q7 14 (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h =>
                              Tropic.Step.cost q7 q23) fun h => q9) (Tropic.fork q7 12 (fun h => q3) (Tropic.fork q7 13 (fun h => q2) fun h => q4))) (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => qi1) fun h => q5) (Tropic.fork q7 17
                              (fun h => q62) (Tropic.fork q7 18 (fun h => q63) fun h => q53)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 19)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1))))
                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 19))))) 31 rfl rfl
                            have q199 := fun (q187 : Tropic.Cmp q7 q51 q61 q24) => have q191 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 0 q61 31 rfl rfl) _ _ q70 q187 q190 (Tropic.Mag.rootMark q7 q51) :);
                              have q192 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ q51 _ (@Tropic.Mag.negUnit q7 _ _ (@Tropic.Mag.ofOne q7 _ _ q70))) _ q191 :); have q193 := (Tropic.Mag.forceMark _ _ _ _ _
                              (@Tropic.spot_intro q7 _ 0 q61 31 rfl rfl) _ q192 (@Tropic.checked q7 _ _ 31 rfl (@Eq.refl Bool true)) :); have q194 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 19 q53 31 rfl rfl) _ _ q70
                              (@And.right _ _ (@QS_cmp _)) q55 q193 :); have q198 := (Tropic.Mag.forceOut _ _ _ _ _ _ q70 _ _ q195 q196 q56 _ q194 q197 :); (Tropic.Mag.finish _ _ q198 :)
                            have q200 := Tropic.spot_intro q7 ({ base := 31, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q61) fun h => q24) (Tropic.fork q7 2 (fun h => Scale.v (QS 503000000))
                                                                   (Tropic.fork q7 3 (fun h => q57) fun h => Tropic.Step.cost q7 q57))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => Q 505000000) fun h => Tropic.Step.cost q7 (Q 505000000))
                                                                   (Tropic.fork q7 7 (fun h => q27) (Tropic.fork q7 8 (fun h => Tropic.Step.cost q7 q27) fun h => q23)))) (Tropic.fork q7 14 (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h =>
                              Tropic.Step.cost q7 q23) fun h => q9) (Tropic.fork q7 12 (fun h => q3) (Tropic.fork q7 13 (fun h => q2) fun h => q4))) (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => qi1) fun h => q5) (Tropic.fork q7 17
                              (fun h => q62) (Tropic.fork q7 18 (fun h => q63) fun h => q53)))) }) 0 q61 31 rfl rfl
                            have q201 := Tropic.spot_intro q7 ({ base := 31, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q61) fun h => q24) (Tropic.fork q7 2 (fun h => Scale.v (QS 503000000))
                                                                   (Tropic.fork q7 3 (fun h => q57) fun h => Tropic.Step.cost q7 q57))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => Q 505000000) fun h => Tropic.Step.cost q7 (Q 505000000))
                                                                   (Tropic.fork q7 7 (fun h => q27) (Tropic.fork q7 8 (fun h => Tropic.Step.cost q7 q27) fun h => q23)))) (Tropic.fork q7 14 (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h =>
                              Tropic.Step.cost q7 q23) fun h => q9) (Tropic.fork q7 12 (fun h => q3) (Tropic.fork q7 13 (fun h => q2) fun h => q4))) (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => qi1) fun h => q5) (Tropic.fork q7 17
                              (fun h => q62) (Tropic.fork q7 18 (fun h => q63) fun h => q53)))) }) 2 (Scale.v (QS 503000000)) 31 rfl rfl
                            have q202 := Tropic.Mag.weak _ _ _ q51 _ _ q200 _ _ q201 (Tropic.Step.cost_ub _ _ q199) q190 (Tropic.Mag.twoMark q7 q58)
                            have q203 := Tropic.Mag.plus _ _ _ _ q202 _ (@Tropic.Mag.weak q7 _ q58 q53 _ _ q201 q24 _ q70 (@And.left _ _ (@QS_cmp _)) (@Tropic.Step.cmp_link q7 q51 q61 _ (Tropic.Step.cost_ub _ _ q199) q190)
                              (@Tropic.Mag.leftMark q7 q58 q53 q57 q60))
                            have q204 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ q58 _ (@Tropic.Mag.negUnit q7 _ _ (@Tropic.Mag.ofOne q7 _ _ q70))) _ q203
                            have q205 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q7 _ 0 q61 31 rfl rfl) _ q204 (@Tropic.checked q7 _ _ 31 rfl (@Eq.refl Bool true))
                            have q207 := Tropic.Mag.strong _ _ q58 _ _ _ q70 _ _ q71 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q56
                            have q222 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q23 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                              (Tropic.X.NF.setup q7))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q223 := Tropic.Op.subRow q7 (hnatCast (QN 507400000)) q23
                            have q224 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q23 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                              (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q225 := @Cash.Proof.azr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                              (Tropic.X.NF.setup q7) (hnatCast (QN 507400000)) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7))))
                            have q226 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q224 q225
                            have q227 := Tropic.X.NF.sub _ _ _ _ _ _ _ q223 (Tropic.X.NF.atom q7 (hnatCast (QN 507400000))) (Tropic.X.NF.atom q7 q23) q226
                            have q228 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 _ q23) (@QN_cast _))
                            have q229 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (hnatCast (QN 507400000)) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El
                              (fixed ℝ)) (Tropic.X.NF.setup q7))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q230 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q229 q224 q47
                            have q231 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ qi1 _ _ _ q227 q228) q230
                            have q232 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q224 q43
                            have q234 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                              (Tropic.X.NF.setup q7) qi1 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7))))
                            have q235 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q229 q234
                            have q238 := Tropic.Op.subRow q7 qi1 (hintCast (hnatCast (QN 507400000)))
                            have q239 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q37 q234
                            have q240 := Tropic.X.NF.sub _ _ _ _ _ _ _ q238 (Tropic.X.NF.atom q7 qi1) q36 q239
                            have q241 := Tropic.Op.leSub q7 qi1 (hintCast (hnatCast (QN 507400000)))
                            have q242 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 qi1 (hintCast (hnatCast (QN 507400000))))) q241 (And.right (@And.right _ _ qi2))
                            have q243 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) qi1 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                              (Tropic.X.NF.setup q7))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q244 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q37 q243 q47
                            have q245 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ qi1 _ _ _ q240 q242) q244
                            have q246 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                              (Tropic.X.NF.setup q7) qi1 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7))))
                            have q247 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q229 q246
                            have q251 := fun (q21 : Tropic.Promo q7 true q9 q5) => have q105 := (fun (q103 : Tropic.Good q7 false false q4) => Tropic.Step.cmp_link _ q51 _ _ (Tropic.Step.promo_cmp _ _ _ _ q21)
                              (Tropic.Step.cmp_z _ _ _ _ q25) (Tropic.Step.prod_left q7 q4 qi1 q5 rfl q103) :); have q109 := (Tropic.Mag.ofMul _ _ _ _ q106 _ _ q107 _ _ q108 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q4) q105 :);
                              have q110 := (Tropic.Mag.plus _ _ _ _ q102 _ (Tropic.Mag.ofUnit _ _ q58 _ q109) :); have q111 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 _ q58 _ (@Tropic.Mag.ofUnit q7 _ q58 _
                              (@Tropic.Mag.ofOne q7 _ _ q70)) 2) _ q110 :); have q116 := (fun (q113 : Tropic.Good q7 false false q2) => have q114 := (Tropic.Step.prod_left q7 q4 qi1 q5 rfl (Tropic.Step.prod_left q7 q2 q3 q4 rfl q113) :);
                              (Tropic.Step.cmp_link _ q51 _ _ (Tropic.Step.promo_cmp _ _ _ _ q21) (Tropic.Step.cmp_z _ _ _ _ q25) q114 :) :); have q184 := (fun (q112 : ¬Tropic.Cmp q7 q51 q63 q62) =>
                              have q174 := (Tropic.X.D.small q7 true q63 true q62 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q62 (nat_lit 1)
                              (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7)))) (Tropic.X.NF.atom q7 q62) q112 :); have q176 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q174 q173)
                              (Tropic.X.D.plus _ _ _ _ _ _ q145 q168 q172) q175 :); have q182 := (Tropic.Step.sign_zero _ _ q122 (Tropic.X.D.doneNeg _ _ _ _ _ q176 q180 q181) :); (Tropic.Step.prod_nz q7 q2 q57 q63 (@Eq.refl (NSA.Obj.El
                              (fixed ℝ)) q63) q116 (Tropic.Step.cmp_z _ _ _ _ q67) q182 :) :); have q185 := (Tropic.Step.prod_nz q7 q2 q57 q63 rfl q116 (Tropic.Step.cmp_z _ _ _ _ q67) :); have q186 := (Tropic.Step.cmp_link _ _ _ _
                              (Classical.byContradiction q184) q185 :); have q206 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 17 q62 31 rfl rfl) _ _ q70 (@And.right _ _ (@And.right _ _ (@launch_gain f))) q186 q205 :);
                              have q208 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ q58 _ (@Tropic.Mag.ofMul q7 _ q4 _ q108 qi1 _ (@Tropic.spot_intro q7 _ 15 qi1 31 rfl rfl) q5 _ (@Tropic.spot_intro q7 _ 16 q5 31 rfl rfl) rfl
                              (@Tropic.Step.cmp_link q7 q51 q9 q5 (Tropic.Step.promo_cmp _ _ _ _ q21) (Tropic.Step.cmp_z _ _ _ _ q25)))) _ (Tropic.Mag.plus _ _ _ _ q206 _ q207) :); have q209 := (Tropic.Mag.ofUnit _ _ q58 _
                              (@Tropic.Mag.negUnit q7 _ _ (@Tropic.Mag.ofMul q7 _ q2 _ q106 q57 _ q71 q63 _ (@Tropic.spot_intro q7 _ 18 q63 31 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q63) rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q63) q185)) :);
                              have q210 := (Tropic.Mag.plus _ _ _ _ q209 _ (@Tropic.Mag.weak q7 _ q58 q51 q9 _ (@Tropic.spot_intro q7 _ 11 q9 31 rfl rfl) q5 _ (@Tropic.spot_intro q7 _ 16 q5 31 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q21)
                              (Tropic.Step.cmp_z _ _ _ _ q25) (Tropic.Mag.twoMark q7 q58)) :); have q213 := (fun (q211 : Tropic.Good q7 false false qi1) => Tropic.Step.cmp_link _ q51 _ _ (Tropic.Step.promo_cmp _ _ _ _ q21)
                              (Tropic.Step.cmp_z _ _ _ _ q25) (Tropic.Step.prod_right q7 q4 qi1 q5 rfl q211) :); have q220 := (fun (q50 : Tropic.Cmp q7 q51 qi1 q23) => have q214 := (Tropic.Mag.weak _ _ _ _ _ _
                              (@Tropic.spot_intro q7 _ 15 qi1 31 rfl rfl) _ _ q95 q50 q213 (Tropic.Mag.twoMark q7 q58) :); have q215 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 _ q58 q51 q63 _ (@Tropic.spot_intro q7 _ 18 q63 31
                              (@Eq.refl (NSA.Obj.El (fixed ℝ)) q63) rfl) q62 _ (@Tropic.spot_intro q7 _ 17 q62 31 rfl rfl) (Classical.byContradiction q184) q185 (Tropic.Mag.twoMark q7 q58)) _ q214 :); have q216 := (Tropic.Mag.plus _ _ _ _
                              (@Tropic.Mag.plus q7 _ q58 _ (@Tropic.Mag.strong q7 _ q58 _ q24 _ q70 q27 _ q85 q84 q56) _ q98) _ (Tropic.Mag.plus _ _ _ _ q210 _ q215) :); have q217 := (Tropic.Mag.plus _ _ _ _
                              (Tropic.Mag.plus _ _ _ _ q111 _ q208) _ q216 :); have q218 := (Tropic.Mag.forceOut _ _ _ _ _ _ q70 _ _ (@Tropic.spot_intro q7 _ 11 q9 31 rfl rfl) q25 q56 _ q217 (@Tropic.checked q7 _ _ 31 rfl
                              (@Eq.refl Bool true)) :); have q219 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q92 q101) q218 :); (Tropic.Mag.finish _ _ q219 :) :); have q221 := (Tropic.X.D.small q7 true qi1 true q23
                              (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q23 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                              (Tropic.X.NF.setup q7)))) (Tropic.X.NF.atom q7 q23) q220 :); have q233 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q221 q222) q231 q232 :); have q236 := (Tropic.X.D.donePos _ _ _ _
                              (Tropic.X.D.plus _ _ _ _ _ _ q49 q233 q235) (Tropic.X.NF.atom q7 qi1) :); have q237 := (Tropic.Step.prod_sign q7 q4 qi1 q5 rfl false false q30 q236 :); have q248 := (Tropic.X.D.doneNeg _ _ _ _ _
                              (Tropic.X.D.plus _ _ _ _ _ _ q245 q233 q247) (Tropic.X.NF.atom q7 qi1) q42 :); have q249 := (Tropic.Step.prod_sign q7 q4 qi1 q5 rfl false true q30 q248 :);
                              (Tropic.Step.cmp_link _ q51 _ _ (Tropic.Step.promo_cmp _ _ _ _ q21) (Tropic.Step.cmp_z _ _ _ _ q25) (Tropic.Step.sign_zero _ _ q237 q249) :)
                            have q252 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q2 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                              (Tropic.X.NF.setup q7) q3 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) qi1 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7))))) (⟨1, 0, 0⟩)
                              (⟨0, 1, 0⟩) rfl
                            have q253 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack q7 q9 true q5 q19 q20 q251) q252
                            let q256 := Tropic.Op.sub q7 (-certRadius) q5
                            have q292 := fun (q257 : Tropic.Promo q7 false q9 q5) => have q260 := (fun (q258 : Tropic.Good q7 false false q4) => Tropic.Step.cmp_link _ q51 _ _ (Tropic.Step.promo_cmp _ _ _ _ q257)
                              (Tropic.Step.cmp_z _ _ _ _ q25) (Tropic.Step.prod_left q7 q4 qi1 q5 rfl q258) :); have q261 := (Tropic.Mag.ofMul _ _ _ _ q106 _ _ q107 _ _ q108 rfl q260 :); have q262 := (Tropic.Mag.plus _ _ _ _ q102 _
                              (Tropic.Mag.ofUnit _ _ q58 _ q261) :); have q263 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 _ q58 _ (@Tropic.Mag.ofUnit q7 _ q58 _ (@Tropic.Mag.ofOne q7 _ _ q70)) 2) _ q262 :); have q268 := (fun
                              (q265 : Tropic.Good q7 false false q2) => have q266 := (Tropic.Step.prod_left q7 q4 qi1 q5 rfl (Tropic.Step.prod_left q7 q2 q3 q4 rfl q265) :); (Tropic.Step.cmp_link _ q51 _ _
                              (Tropic.Step.promo_cmp _ _ _ _ q257) (Tropic.Step.cmp_z _ _ _ _ q25) q266 :) :); have q271 := (fun (q264 : ¬Tropic.Cmp q7 q51 q63 q62) => have q269 := (Tropic.X.D.doneNeg _ _ _ _ _
                              (@Tropic.X.D.plus q7 _ q63 _ _ _ (@Tropic.X.D.negate q7 _ q63 _ _ (@Tropic.X.D.small q7 _ q63 _ q62 _ (Tropic.X.NF.atom q7 q62) q264) q173) (Tropic.X.D.plus _ _ _ _ _ _ q145 q168 q172) q175) q180 q181 :);
                              (Tropic.Step.prod_nz q7 q2 q57 q63 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q63) q268 (Tropic.Step.cmp_z _ _ _ _ q67) (Tropic.Step.sign_zero _ _ q122 q269) :) :);
                              have q272 := (Tropic.Step.prod_nz q7 q2 q57 q63 rfl q268 (Tropic.Step.cmp_z _ _ _ _ q67) :); have q273 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q271) q272 :);
                              have q274 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 17 q62 31 rfl rfl) _ _ q70 (@And.right _ _ (@And.right _ _ (@launch_gain f))) q273 q205 :); have q275 := (Tropic.Mag.plus _ _ _ _
                              (@Tropic.Mag.ofUnit q7 _ q58 _ (@Tropic.Mag.ofMul q7 _ q4 _ q108 qi1 _ (@Tropic.spot_intro q7 _ 15 qi1 31 rfl rfl) q5 _ (@Tropic.spot_intro q7 _ 16 q5 31 rfl rfl) rfl (@Tropic.Step.cmp_link q7 q51 q9 q5
                              (Tropic.Step.promo_cmp _ _ _ _ q257) (Tropic.Step.cmp_z _ _ _ _ q25)))) _ (Tropic.Mag.plus _ _ _ _ q274 _ q207) :); have q276 := (Tropic.Mag.ofUnit _ _ q58 _ (@Tropic.Mag.negUnit q7 _ _
                              (@Tropic.Mag.ofMul q7 _ q2 _ q106 q57 _ q71 q63 _ (@Tropic.spot_intro q7 _ 18 q63 31 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q63) rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q63) q272)) :);
                              have q277 := (Tropic.Mag.plus _ _ _ _ q276 _ (@Tropic.Mag.weak q7 _ q58 q51 q9 _ (@Tropic.spot_intro q7 _ 11 q9 31 rfl rfl) q5 _ (@Tropic.spot_intro q7 _ 16 q5 31 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q257)
                              (Tropic.Step.cmp_z _ _ _ _ q25) (Tropic.Mag.twoMark q7 q58)) :); have q282 := (fun (q278 : ¬Tropic.Cmp q7 q51 qi1 q23) => have q279 := (Tropic.X.D.plus _ _ _ _ _ _ q49 (@Tropic.X.D.plus q7 _ qi1 _ _ q39
                              (@Tropic.X.D.negate q7 _ qi1 _ _ (@Tropic.X.D.small q7 _ qi1 _ q23 _ (Tropic.X.NF.atom q7 q23) q278) q222) q231 q232) q235 :); have q280 := (Tropic.X.D.donePos _ _ _ _ q279 (Tropic.X.NF.atom q7 qi1) :);
                              have q281 := (Tropic.Step.prod_sign q7 q4 qi1 q5 rfl false false q30 q280 :); (Tropic.Step.promo_sign _ _ _ _ q257 q281 :) :); have q285 := (fun (q283 : Tropic.Good q7 false false qi1) =>
                              Tropic.Step.cmp_link _ q51 _ _ (Tropic.Step.promo_cmp _ _ _ _ q257) (Tropic.Step.cmp_z _ _ _ _ q25) (Tropic.Step.prod_right q7 q4 qi1 q5 rfl q283) :); have q286 := (Tropic.Mag.weak _ _ _ _ _ _
                              (@Tropic.spot_intro q7 _ 15 qi1 31 rfl rfl) _ _ q95 (Classical.byContradiction q282) q285 (Tropic.Mag.twoMark q7 q58) :); have q287 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 _ q58 q51 q63 _
                              (@Tropic.spot_intro q7 _ 18 q63 31 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q63) rfl) q62 _ (@Tropic.spot_intro q7 _ 17 q62 31 rfl rfl) (Classical.byContradiction q271) q272 (Tropic.Mag.twoMark q7 q58)) _ q286 :);
                              have q288 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 _ q58 _ (@Tropic.Mag.strong q7 _ q58 _ q24 _ q70 q27 _ q85 q84 q56) _ q98) _ (Tropic.Mag.plus _ _ _ _ q277 _ q287) :);
                              have q289 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q263 _ q275) _ q288 :); have q290 := (Tropic.Mag.forceOut _ _ _ _ _ _ q70 _ _ (@Tropic.spot_intro q7 _ 11 q9 31 rfl rfl) q25 q56 _ q289
                              (@Tropic.checked q7 _ _ 31 rfl (@Eq.refl Bool true)) :); have q291 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q92 q101) q290 :); (Tropic.Mag.finish _ _ q291 :)
                            have q293 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q9 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                              (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q294 := Tropic.X.NF.sub _ q8 _ _ (@Cash.Proof.z (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7)) _ _ (Tropic.Op.negRow q7 q9) rfl (Tropic.X.NF.atom q7 q9) q293
                            have q295 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q2 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                              (Tropic.X.NF.setup q7) q3 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) qi1 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7))))) (⟨0, 1, 0⟩)
                              (⟨1, 0, 0⟩) rfl
                            have q296 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                              (Tropic.X.NF.setup q7) q9 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7))))
                            have q297 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q295 q296
                            have q298 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 (-certRadius) q5) q294 q20 q297
                            have q299 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q252 q296
                            have q303 := fun (q255 : Tropic.Good q7 true false q256) => have q300 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.lack q7 q9 false q5 q19 q20 q292) (Tropic.X.D.good _ _ q9 _ _ _ q298 q255) q299 :);
                              have q301 := (Tropic.X.D.doneNeg _ _ _ _ _ q300 (Tropic.X.NF.atom q7 q9) q293 :); (@Iff.mp (0 < q9) (¬Tropic.Good q7 true true q9) (Tropic.Op.ltNot q7 q8 q9) (@And.left _ _ (@Q_large _)) q301 :)
                            have q304 := @Iff.mpr _ (Tropic.Good q7 true true q256) (Tropic.Op.leSub q7 (-certRadius) q5) (Tropic.Step.sign_cover _ _ q303)
                            have q307 := @Cash.Proof.azr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q19
                            have q308 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q293 q307
                            have q309 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q5 q9) q20 (Tropic.X.NF.atom q7 q9) q308
                            have q311 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q295 q296
                            have q314 := fun (q1 : ¬(-certRadius ≤ q5 ∧ q5 ≤ certRadius)) => have q306 := (fun (q254 : ¬Tropic.Good q7 true false (Tropic.Op.sub q7 q5 q9)) => have q305 := (And.intro q304 (@Iff.mpr _ _
                              (@Tropic.Op.leSub q7 q5 q9) (@Tropic.Step.sign_cover q7 _ q254)) :); (q1 q305 :) :); have q310 := (Tropic.X.D.good _ _ q9 _ _ _ q309 (Classical.byContradiction q306) :);
                              have q312 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q253 q310 q311) (Tropic.X.NF.atom q7 q9) q293 :);
                              (@Iff.mp (0 < q9) (¬Tropic.Good q7 true true q9) (Tropic.Op.ltNot q7 q8 q9) (@And.left _ _ (@Q_large _)) q312 :)
                            exact Classical.byContradiction q314)
  unfold Deck.field; split
  · rw [Ray.zero_val]
    unfold HX.Obj.Flag.box
    (suffices q0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → -certRadius ≤ 0 ∧ 0 ≤ certRadius from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 _
        have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
        have q3 := Tropic.spot_intro ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 })
          ({ base := 3, env := fun h => Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 } }) 0
          (Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }) 3 rfl rfl
        have q5 := Tropic.Op.ltNot ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }) (Tropic.Step.zero { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }) (Q 510000000)
        have q8 := fun (q4 : Tropic.Good { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 } false false (Q 510000000)) => have q6 := (Tropic.Step.of_zero
          ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }) (Q 510000000) true q4 :);
          (@Iff.mp (0 < Q 510000000) (¬Tropic.Good { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 } true true (Q 510000000)) q5 (@And.left _ _ (@Q_large _)) q6 :)
        have q9 := Tropic.Step.cmp_link ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }) (Scale.v G) (Q 510000000)
          (Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }) (@tall _ qi1) q8
        have q10 := Tropic.Mag.zero ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 })
          ({ base := 3, env := fun h => Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 } }) (Scale.v G)
        have q12 := fun (q1 : ¬Scale.Mod G 1) => have q11 := (Tropic.Mag.forceOut _ _ _ _ _ _ q3 _ _ q3 q1 q9 _ q10 (@Tropic.checked _ _ _ 3 rfl rfl) :); (Tropic.Mag.finish _ _ q11 :)
        have q13 := Classical.byContradiction q12
        have q14 := @Obj.Stage.Eval.zero G κ C (E.V w) ((const E 1 q13).val w) ((const E 1 q13).val w) (Obj.stageOf ((const E 1 q13).val w) ((const E 1 q13).val w))
        have q15 := Obj.Stage.Eval.within_iff q14 (-certRadius) certRadius
        exact Obj.Stage.finish _ (Obj.Stage.Two.goal q15) q0)); intros; (set_option backward.isDefEq.respectTransparency false in
                                                                         let q2 := Q 508000000
                                                                         have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                         let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                         have q5 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => -certRadius) (Tropic.fork q4 1 (fun h => q2) fun h => Tropic.Step.zero q4) }) 0
                                                                           (-certRadius) 7 rfl rfl
                                                                         have q6 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => -certRadius) (Tropic.fork q4 1 (fun h => q2) fun h =>
                                                                           Tropic.Step.zero q4) }) 1 q2 7 rfl rfl
                                                                         have q7 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => -certRadius) (Tropic.fork q4 1 (fun h => q2) fun h => Tropic.Step.zero q4) }) 2
                                                                           (Tropic.Step.zero q4) 7 rfl rfl
                                                                         have q8 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 (Tropic.Op.negRow q4 q2)
                                                                         have q9 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzNeg _ _ _ q8)
                                                                         have q13 := fun (q11 : ¬Tropic.Good q4 true false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q4 true true q2) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q2) (@And.left _ _
                                                                           (@Q_large _)) (Tropic.Step.sign_cover _ _ q11)
                                                                         have q17 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q4)
                                                                         have q18 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ q7 (Tropic.Step.of_zero _ _ true q17)
                                                                         have q21 := fun (q1 : ¬(-certRadius ≤ 0 ∧ 0 ≤ certRadius)) => have q15 := (fun (q10 : ¬Tropic.Good q4 true false (-certRadius)) => have q14 := (@And.intro _
                                                                           (0 ≤ certRadius) (Tropic.Step.sign_cover _ _ q10) (Classical.byContradiction q13) :); (q1 q14 :) :); have q16 := (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q5
                                                                           (Classical.byContradiction q15) :); have q19 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) q18 (Tropic.Pack.spot
                                                                           (Nat.pow 7 0)) q16 :); (Tropic.Lin.finish q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => -certRadius) (Tropic.fork q4 1 (fun h => q2) fun h =>
                                                                                                     Tropic.Step.zero q4) }) true q2 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (Tropic.Pack.plus
                                                                                                     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap
                                                                                                     (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.spot
                                                                                                     (Nat.pow 7 0)))) (Tropic.Lin.plus _ _ _ _ _ q9 _ q19) 0 (@Tropic.checked q4 _ _ 7 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q4
                                                                           (Tropic.Step.zero q4) q2) (@And.left _ _ (@Q_large _))) :)
                                                                         exact Classical.byContradiction q21)
  · exact k _

variable {Ω : NSA.Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V : C.Obj} {pos : 0 < V.dim}
open _root_.OAI.NumberTheory.RankCircuits.Normal

set_option maxHeartbeats 4000000 in
/-- Displacement: program difference by linearity;
apply CLT to difference. Thus displaced tail law by continuity. -/
theorem Late.field [HFinite I] {e : Seats I} {f : Fuel} {d : Deck (room Ω pos)}
    (l : d.Late f) (free : d.Free) (h : Seating e)
    {v w : Temp I} {a}
    (mv : ∀ i, accuracy.Mod (v i)) (mw : ∀ i, accuracy.Mod (w i)) (ma : accuracy.Mod a) :
    ((d.field e f v).tail2 (d.field e f w) (G.res a)).val =ₐ[accuracy.v]
      htail (sigma v w) a ^ 2 := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4 qi5
   let q2 := fixed ℝ
   let q3 := Scale.v accuracy
   let q4 := Scale.R.val (Ray.tail2 (Deck.field d e f v) (Deck.field d e f w) (Scale.res G a))
   let q5 := sigma v w
   let q6 := htail q5 a
   let q7 := q6 ^ 2
   have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q10 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q9 }
   let q11 := Tropic.Step.two q10
   let q12 := Scale.R.val (Scale.res G q3)
   let q14 := q3 - q12
   let q16 := Tropic.Step.one q10
   have q17 := @Nat.le_of_ble_eq_true (Nat.succ 503000000) 510000000 rfl
   let q18 := Q 503000000
   let q19 := Q 510000000
   have q20 := @Iff.mp _ (¬Tropic.Cmp q10 q18 q19 q16) (@Iff.refl _) (Q_gap q17)
   have q21 := Tropic.Step.cmp_link q10 (Scale.v G) q19 q16 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q20)
   let q22 := Tropic.Step.cost q10 q3
   let q23 := line d (jump f) (stamp e (changeBy (quant v) (quant w))) plus N
   let q24 := Ray.tail2 q23 0 (Scale.res G a)
   let q25 := Scale.R.val q24
   let q26 := q4 - q25
   let q27 := q4 - q7
   let q28 := q25 - q7
   have q29 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q30 := Tropic.Op.sub q10 2 q3
   let q31 : (Tropic.Basis q10) := { base := 15, env := Tropic.fork q10 6 (Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => q14) (Tropic.fork q10 1 (fun h => q12) fun h => q3)) (Tropic.fork q10 4 (Tropic.fork q10 3 (fun h => q16) fun h =>
                                       q22) (Tropic.fork q10 5 (fun h => q19) fun h => q26))) (Tropic.fork q10 10 (Tropic.fork q10 8 (Tropic.fork q10 7 (fun h => q27) fun h => q7) (Tropic.fork q10 9 (fun h => q4) fun h => q28))
     (Tropic.fork q10 12 (Tropic.fork q10 11 (fun h => q25) fun h => 2) (Tropic.fork q10 13 (fun h => q30) fun h => Tropic.Step.cost q10 q12))) }
   have q32 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q31 5 q19 15 rfl rfl) _ _ (Tropic.spot_intro q10 q31 3 q16 15 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q20) (@Tropic.Mag.rightMark q10 _ q18 _
     (@Tropic.Mag.rootMark q10 _))
   have q33 := Tropic.checked q10 q31 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 15 5))))) 15 rfl rfl
   have q34 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q31 3 q16 15 rfl rfl) _ _ (Tropic.spot_intro q10 q31 5 q19 15 rfl rfl) q20 q21 _ q32 q33
   have q37 := @Plays.field _ qi1 _ _ _ I _ (@plays _ qi1 _ _ _ _ _ l) e f v
   have q38 := @congrArg _ Prop _ _ (fun _a => Ray.Near (peak G) (line d (jump f) (stamp e (quant v)) plus N) (line d (jump f) (stamp e (quant w)) plus N + _a)) (@rfl (Ray (room Ω pos)) q23)
   have q39 := Eq.mp q38 (@Plays.line_add G qi1 κ C _ d _ _ _ (@plays _ qi1 _ _ _ _ _ l) _ (@stamp_valid I e v) (@stamp_valid I e w) (@stamp_change_valid I e v w) (@stamp_change I e _ _))
   have q40 := Ray.Near.trans (Ray.Near.trans q37 q39) (@Ray.Near.add G κ C _ _ _ q23 q23 _ (@Ray.Near.symm G κ C _ _ _ _ (@Plays.field G qi1 κ C _ I d (@plays _ qi1 _ _ _ _ _ l) e f w)) (@Ray.Near.refl G κ C _ _ q23))
   have q43 := @Nat.le_of_ble_eq_true (Nat.succ 503000000) 509000000 rfl
   let q44 := Q 509000000
   have q45 := @Iff.mp _ (¬Tropic.Cmp q10 q18 q44 q16) (@Iff.refl _) (Q_gap q43)
   let q46 := Scale.v polish
   have q47 := Tropic.Step.cmp_link q10 q46 q44 q16 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q45)
   let q48 := Tropic.Step.cost q10 q46
   let q49 := Scale.R.val (Scale.res G q46)
   let q50 := q46 - q49
   let q51 : (Tropic.Basis q10) := { base := 11, env := Tropic.fork q10 6 (Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => q14) (Tropic.fork q10 1 (fun h => q16) fun h => q12)) (Tropic.fork q10 4 (Tropic.fork q10 3 (fun h => q22) fun h =>
                                       q3) (Tropic.fork q10 5 (fun h => q18) fun h => q48))) (Tropic.fork q10 10 (Tropic.fork q10 8 (Tropic.fork q10 7 (fun h => Tropic.Step.cost q10 q49) fun h => q49) (Tropic.fork q10 9 (fun h => q46)
     fun h => q44)) (Tropic.fork q10 12 (Tropic.fork q10 11 (fun h => q50) fun h => q19) (Tropic.fork q10 13 (fun h => 2) fun h => q30))) }
   have q52 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q10 q51 1 q16 11 rfl rfl)
   have q53 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q52)
   let q56 := Tropic.Step.zero q10
   have q58 := fun (q55 : Tropic.Good q10 false false q18) => @Iff.mp (0 < q18) (¬Tropic.Good q10 true true q18) (Tropic.Op.ltNot q10 q56 q18) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q10 q18 true q55)
   have q59 := Tropic.Mag.ofUnit _ _ q11 _ (Tropic.Mag.negUnit _ _ _ q52)
   have q62 := fun (q60 : Tropic.Good q10 false false q22) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q60)
   have q66 := @Iff.mp _ (¬Tropic.Cmp q10 q11 q18 q16) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q67 := Tropic.checked q10 q51 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 5))))) 11 rfl rfl
   have q69 := fun (q54 : Tropic.Cmp q10 q11 q22 q16) => have q63 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q51 3 q22 11 rfl rfl) _ _ (Tropic.spot_intro q10 q51 1 q16 11 rfl rfl) q54 q62 (Tropic.Mag.rootMark q10 q11) :);
     have q64 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q10 q51 3 q22 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q59 _ q63) (@Tropic.checked q10 q51 _ 11 rfl rfl) :); have q65 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q10 q51 5 q18 11 rfl rfl) _ _ (Tropic.spot_intro q10 q51 1 q16 11 rfl rfl) (@And.right _ _ (@QS_cmp _)) q58 q64 :); have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q51 1 q16 11 rfl rfl) _ _
     (Tropic.spot_intro q10 q51 5 q18 11 rfl rfl) q66 q47 _ q65 q67 :); (Tropic.Mag.finish _ _ q68 :)
   have q70 := Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q10 q51 3 q22 11 rfl rfl) _ _ (Tropic.spot_intro q10 q51 4 q3 11 rfl rfl) (Tropic.Step.cost_ub _ _ q69) q62 (Tropic.Mag.twoMark q10 (Scale.v G))
   have q79 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
   have q80 := @Iff.mp _ (¬Tropic.Cmp q10 q44 q19 q16) (@Iff.refl _) (Q_gap q79)
   have q81 := Tropic.Mag.rootMark q10 (Tropic.Mag.join q10 q44 (Scale.v G))
   have q82 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q51 12 q19 11 rfl rfl) _ _ (Tropic.spot_intro q10 q51 1 q16 11 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q80) (Tropic.Mag.rightMark _ _ _ _ q81)
   have q83 := Tropic.checked q10 q51 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 12))))) 11 rfl rfl
   have q84 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q51 1 q16 11 rfl rfl) _ _ (Tropic.spot_intro q10 q51 12 q19 11 rfl rfl) q80 q47 _ q82 q83
   have q86 := Tropic.Mag.ofUnit _ _ q18 _ (Tropic.Mag.negUnit _ _ _ q52)
   have q89 := fun (q87 : Tropic.Good q10 false false q48) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q87)
   have q94 := fun (q85 : Tropic.Cmp q10 q11 q48 q16) => have q90 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q51 6 q48 11 rfl rfl) _ _ (Tropic.spot_intro q10 q51 1 q16 11 rfl rfl) q85 q89 (Tropic.Mag.twoMark q10 q18) :);
     have q91 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q10 q51 6 q48 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q86 _ q90) (@Tropic.checked q10 q51 _ 11 rfl rfl) :); have q92 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q10 q51 10 q44 11 rfl rfl) _ _ (Tropic.spot_intro q10 q51 1 q16 11 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q45) q91 :); have q93 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q10 q51 1 q16 11 rfl rfl) _ _ (Tropic.spot_intro q10 q51 10 q44 11 rfl rfl) q45 q47 _ q92 (@Tropic.checked q10 q51 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q93 :)
   have q95 := Tropic.Step.cmp_link _ q11 _ _ (Tropic.Step.cost_ub _ _ q94) q89
   have q96 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q51 9 q46 11 rfl rfl) _ _ (Tropic.spot_intro q10 q51 1 q16 11 rfl rfl) (@And.left _ _ (@QS_cmp _)) q95 (@Tropic.Mag.leftMark q10 _ q44 _ q81)
   have q99 := fun (q78 : ¬Tropic.Cmp q10 (Scale.v G) q46 q16) => have q97 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q51 1 q16 11 rfl rfl) _ _ (Tropic.spot_intro q10 q51 9 q46 11 rfl rfl) q78 q47 _ q96
     (@Tropic.checked q10 q51 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q84 q97) :)
   have q100 := Tropic.Op.impApp _ _ (@Scale.res_approx G q46) (Classical.byContradiction q99)
   have q101 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v G) q16 q50) (@Iff.refl _) q100
   have q103 := fun (q77 : Tropic.Cmp q10 q11 q46 q50) => have q102 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q51 11 q50 11 rfl rfl) _ _ (Tropic.spot_intro q10 q51 1 q16 11 rfl rfl) q101
     (Tropic.Step.cmp_link _ _ _ _ q77 q95) _ (@Tropic.Mag.plus q10 q51 _ _ (@Tropic.Mag.plus q10 q51 _ _ q53 _ (@Tropic.Mag.scaleLB q10 q51 _ q46 _ (Tropic.spot_intro q10 q51 6 q48 11 rfl rfl))) _ (@Tropic.Mag.plus q10 q51 _ _
     (@Tropic.Mag.weak q10 q51 _ q11 q48 _ (Tropic.spot_intro q10 q51 6 q48 11 rfl rfl) q46 _ (Tropic.spot_intro q10 q51 9 q46 11 rfl rfl) (Tropic.Step.cost_ub _ _ q94) q89 (Tropic.Mag.twoMark q10 (Scale.v G))) _
     (@Tropic.Mag.weak q10 q51 _ q11 q46 _ (Tropic.spot_intro q10 q51 9 q46 11 rfl rfl) q50 _ (Tropic.spot_intro q10 q51 11 q50 11 rfl rfl) q77 q95 (Tropic.Mag.twoMark q10 (Scale.v G))))) (@Tropic.checked q10 q51 _ 11 rfl rfl) :);
     (Tropic.Mag.finish _ _ q102 :)
   have q104 := Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q10 q51 11 q50 11 rfl rfl) q103
   have q108 := fun (q75 : ¬Tropic.Cmp q10 q11 q46 q49) => have q76 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q10 q51 8 q49 11 rfl rfl) q75 :); have q105 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 8))) q76 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 11))) q104 :); have q106 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q51 _ q46 _ (@Tropic.Lin.radd q10 q51 q50 _
     (@Tropic.spot_intro q10 q51 11 q50 11 rfl rfl) q49 _ (Tropic.spot_intro q10 q51 8 q49 11 rfl rfl) q46 _ (Tropic.spot_intro q10 q51 9 q46 11 rfl rfl) (@Tropic.Op.subRow q10 q46 q49))) _ q105 :);
     (Tropic.Lin.finish q10 q51 false q46 true (Tropic.Pack.spot (Nat.pow 11 9)) (Tropic.spot_intro q10 q51 9 q46 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 11)) (Tropic.Pack.spot
        (Nat.pow 11 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 11))))) q106 0
        (@Tropic.checked q10 q51 _ 11 rfl rfl) q95 :)
   have q109 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q108) q95
   have q110 := Tropic.spot_intro q10 q51 7 (Tropic.Step.cost q10 q49) 11 rfl rfl
   have q111 := Tropic.Mag.twoMark q10 (Tropic.Mag.join q10 q18 q49)
   have q112 := Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q10 q51 8 q49 11 rfl rfl) _ _ q110 (Tropic.Step.cost_lb q10 q49) q109 q111
   have q113 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q10 q51 _ q49 _ (@Tropic.spot_intro q10 q51 7 _ 11 rfl rfl) (@Tropic.Mag.rightMark q10 _ q18 q49 (@Tropic.Mag.rootMark q10 _))) _ q112
   have q114 := Tropic.Mag.plus _ _ _ _ q113 _ (@Tropic.Mag.plus q10 q51 _ _ (@Tropic.Mag.weak q10 q51 _ q11 q48 _ (Tropic.spot_intro q10 q51 6 q48 11 rfl rfl) q46 _ (Tropic.spot_intro q10 q51 9 q46 11 rfl rfl)
     (Tropic.Step.cost_ub _ _ q94) q89 q111) _ (@Tropic.Mag.weak q10 q51 _ q11 q46 _ (Tropic.spot_intro q10 q51 9 q46 11 rfl rfl) q49 _ (Tropic.spot_intro q10 q51 8 q49 11 rfl rfl) (Classical.byContradiction q108) q95 q111))
   have q115 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q10 q51 6 q48 11 rfl rfl) _ q114 (@Tropic.checked q10 q51 _ 11 rfl rfl)
   have q116 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q51 10 q44 11 rfl rfl) _ _ (Tropic.spot_intro q10 q51 1 q16 11 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q45) q115
   have q117 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q51 1 q16 11 rfl rfl) _ _ (Tropic.spot_intro q10 q51 10 q44 11 rfl rfl) q45 q47 _ q116 (@Tropic.checked q10 q51 _ 11 rfl rfl)
   have q121 := Tropic.Mag.ofUnit _ _ q49 _ q52
   have q136 := Tropic.Lin.ofZero _ _ true q16 _ (@Tropic.Lin.rzPlus q10 q51 _ (@Tropic.Lin.rscale q10 q51 _ _ (@Tropic.spot_intro q10 q51 13 _ 11 rfl rfl) q16 _ (Tropic.spot_intro q10 q51 1 q16 11 rfl rfl) 1 2 (@Tropic.Op.castRow q10 2)) _
     (@Tropic.Lin.radd q10 q51 q30 _ (@Tropic.spot_intro q10 q51 14 q30 11 rfl rfl) q3 _ (Tropic.spot_intro q10 q51 4 q3 11 rfl rfl) _ _ (@Tropic.spot_intro q10 q51 13 _ 11 rfl rfl) (@Tropic.Op.subRow q10 _ q3)))
   have q138 := @Iff.mp _ (Tropic.Good q10 true true q30) (Tropic.Op.leSub q10 2 q3) (Scale.two_le (QS 503000000))
   have q139 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q10 q51 14 q30 11 rfl rfl) q138
   have q142 := fun (q135 : ¬Tropic.Promo q10 true q16 q3) => have q137 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q51 4 q3 11 rfl rfl) q135 :); have q140 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 4))) q137 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 14))) q139 :); (Tropic.Lin.finish q10 q51 true q16 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q10 q51 1 q16 11 rfl rfl) (Tropic.Pack.plus
                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                             (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 14)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap
                                                                                             (Tropic.Pack.spot (Nat.pow 11 13))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                             (Nat.pow 11 14))))) (Tropic.Lin.plus _ _ _ _ _ q136 _ q140) 1 (@Tropic.checked q10 q51 _ 11 rfl rfl) (Tropic.Step.pos_one q10) :)
   have q143 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q142)
   have q148 := Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q10 q51 4 q3 11 rfl rfl) _ _ (Tropic.spot_intro q10 q51 3 q22 11 rfl rfl) (Tropic.Step.cost_lb q10 q3) (Tropic.Step.cmp_link _ q11 _ _ q143 q47) (Tropic.Mag.twoMark q10
     (Scale.v G))
   have q155 := Tropic.Lin.ofZero _ _ false q12 _ (@Tropic.Lin.rzNeg q10 q51 _ (@Tropic.Lin.radd q10 q51 q14 _ (@Tropic.spot_intro q10 q51 0 q14 11 rfl rfl) q12 _ (Tropic.spot_intro q10 q51 2 q12 11 rfl rfl) q3 _
     (Tropic.spot_intro q10 q51 4 q3 11 rfl rfl) (@Tropic.Op.subRow q10 q3 q12)))
   have q163 := fun (q41 : ¬Grow (peak G) (aim G) 1) => have q72 := (fun (q71 : Tropic.Cmp q10 q49 q12 q16) => q41 (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q71) :); have q73 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q10 q51 2 q12 11 rfl rfl) _ _ (Tropic.spot_intro q10 q51 1 q16 11 rfl rfl) (@Scale.R.mod G (Scale.res G q3)) (Tropic.Step.cmp_z _ _ _ _ q72) (Tropic.Mag.rootMark q10 (Scale.v G)) :); have q134 := (fun
     (q74 : Tropic.Cmp q10 q11 q12 q3) => have q124 := (fun (q118 : Tropic.Cmp q10 q11 q22 q16) => have q119 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q10 q51 3 q22 11 rfl rfl) _ (@Tropic.Mag.plus q10 q51 q49 _
     (@Tropic.Mag.ofUnit q10 q51 q49 _ (Tropic.Mag.negUnit _ _ _ q52)) _ (@Tropic.Mag.weak q10 q51 q49 q11 q22 _ (Tropic.spot_intro q10 q51 3 q22 11 rfl rfl) q16 _ (Tropic.spot_intro q10 q51 1 q16 11 rfl rfl) q118 q62
     (@Tropic.Mag.twoMark q10 q49))) (@Tropic.checked q10 q51 _ 11 rfl rfl) :); have q120 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q10 q51 3 q22 11 rfl rfl) q119 :); have q122 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q121 _ q120) _ (@Tropic.Mag.plus q10 q51 q49 _ (@Tropic.Mag.weak q10 q51 q49 q11 q3 _ (Tropic.spot_intro q10 q51 4 q3 11 rfl rfl) q22 _ (Tropic.spot_intro q10 q51 3 q22 11 rfl rfl) (@Tropic.Step.cost_lb q10 q3)
     (@Tropic.Step.cmp_link q10 q11 q12 q3 q74 (Tropic.Step.cmp_z _ _ _ _ q72)) (@Tropic.Mag.twoMark q10 q49)) _ (@Tropic.Mag.weak q10 q51 q49 q11 q12 _ (Tropic.spot_intro q10 q51 2 q12 11 rfl rfl) q3 _
     (Tropic.spot_intro q10 q51 4 q3 11 rfl rfl) q74 (Tropic.Step.cmp_z _ _ _ _ q72) (@Tropic.Mag.twoMark q10 q49))) :); have q123 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q51 1 q16 11 rfl rfl) _ _
     (Tropic.spot_intro q10 q51 2 q12 11 rfl rfl) q72 q47 _ q122 (@Tropic.checked q10 q51 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q123 :) :); have q125 := (Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q10 q51 3 q22 11 rfl rfl) _ _
     (Tropic.spot_intro q10 q51 4 q3 11 rfl rfl) (Tropic.Step.cost_ub _ _ q124) q62 q111 :); have q126 := (Tropic.Mag.plus _ _ _ _ q125 _ (@Tropic.Mag.weak q10 q51 _ q18 q3 _ (Tropic.spot_intro q10 q51 4 q3 11 rfl rfl) q16 _
     (Tropic.spot_intro q10 q51 1 q16 11 rfl rfl) (@And.left _ _ (@QS_cmp _)) (@Tropic.Step.cmp_link q10 q11 q12 q3 q74 (Tropic.Step.cmp_z _ _ _ _ q72)) (@Tropic.Mag.leftMark q10 _ q18 q49 (@Tropic.Mag.rootMark q10 _))) :);
     have q127 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q51 _ _ (Tropic.Mag.negUnit _ _ _ q52)) _ q126 :); have q128 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q10 q51 3 q22 11 rfl rfl) _ q127
     (@Tropic.checked q10 q51 _ 11 rfl rfl) :); have q129 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q10 q51 3 q22 11 rfl rfl) q128 :); have q130 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q51 _ _ q52) _ q129 :);
     have q131 := (Tropic.Mag.plus _ _ _ _ q130 _ (@Tropic.Mag.plus q10 q51 _ _ (@Tropic.Mag.weak q10 q51 _ q11 q3 _ (Tropic.spot_intro q10 q51 4 q3 11 rfl rfl) q22 _ (Tropic.spot_intro q10 q51 3 q22 11 rfl rfl)
     (@Tropic.Step.cost_lb q10 q3) (@Tropic.Step.cmp_link q10 q11 q12 q3 q74 (Tropic.Step.cmp_z _ _ _ _ q72)) q111) _ (@Tropic.Mag.weak q10 q51 _ q11 q12 _ (Tropic.spot_intro q10 q51 2 q12 11 rfl rfl) q3 _
     (Tropic.spot_intro q10 q51 4 q3 11 rfl rfl) q74 (Tropic.Step.cmp_z _ _ _ _ q72) q111)) :); have q132 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q51 1 q16 11 rfl rfl) _ _
     (Tropic.spot_intro q10 q51 2 q12 11 rfl rfl) q72 q47 _ q131 (@Tropic.checked q10 q51 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q117 q132) :) :); have q144 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _
     (Tropic.spot_intro q10 q51 4 q3 11 rfl rfl) _ _ (Tropic.spot_intro q10 q51 2 q12 11 rfl rfl) q134 (Tropic.Step.cmp_link _ q11 _ _ q143 q47) :); have q145 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q53 _ q70) _
     (Tropic.Mag.plus _ _ _ _ q73 _ q144) :); have q146 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q10 _ 3 q22 11 rfl rfl) _ q145 (@Tropic.checked q10 q51 _ 11 rfl rfl) :); have q147 := (Tropic.Mag.marked _ _ _ _ _
     (Tropic.spot_intro q10 q51 3 q22 11 rfl rfl) q146 :); have q149 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 _ _ _ (@Tropic.Mag.ofOne q10 _ _ (@Tropic.spot_intro q10 _ 1 q16 11 rfl rfl))) _
     (Tropic.Mag.plus _ _ _ _ q147 _ q148) :); have q151 := (fun (q42 : ¬Tropic.Cmp q10 (Scale.v G) q3 q16) => have q150 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q10 _ 1 q16 11 rfl rfl) _ _
     (@Tropic.spot_intro q10 _ 4 q3 11 rfl rfl) q42 q47 _ q149 (@Tropic.checked q10 q51 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q150 :) :); have q152 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q3) (Classical.byContradiction q151) :);
     have q153 := (@Iff.mp _ (¬Tropic.Cmp q10 (Scale.v G) q16 q14) (@Iff.refl _) q152 :); have q156 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q10 q51 4 q3 11 rfl rfl) q134 :); have q160 := (fun
     (q154 : ¬Tropic.Cmp q10 q11 q12 q14) => have q157 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q10 q51 0 q14 11 rfl rfl) q154 :); have q158 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 4))) q156 (Tropic.Pack.spot (Nat.pow 11 0)) q157 :); (Tropic.Lin.finish q10 q51 false q12 true (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q10 q51 2 q12 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))
     (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Lin.plus _ _ _ _ _ q155 _ q158) 0 (@Tropic.checked q10 q51 _ 11 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q72) :) :); have q161 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q160)
     (Tropic.Step.cmp_z _ _ _ _ q72) :); have q162 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q10 _ 0 q14 11 rfl rfl) _ _ (@Tropic.spot_intro q10 _ 1 q16 11 rfl rfl) q153 q161 _ (@Tropic.Mag.plus q10 q51 _ _
     (@Tropic.Mag.strong q10 q51 _ q49 q16 _ (Tropic.spot_intro q10 q51 1 q16 11 rfl rfl) q12 _ (Tropic.spot_intro q10 q51 2 q12 11 rfl rfl) q72 q47) _ (@Tropic.Mag.weak q10 q51 _ q11 q12 _ (Tropic.spot_intro q10 q51 2 q12 11 rfl rfl) q14 _
     (Tropic.spot_intro q10 q51 0 q14 11 rfl rfl) (Classical.byContradiction q160) (Tropic.Step.cmp_z _ _ _ _ q72) (Tropic.Mag.twoMark q10 (Scale.v G)))) (@Tropic.checked q10 q51 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q162 :)
   have q164 := Ray.Near.mono q40 (Classical.byContradiction q163)
   let q167 : Tropic.Kit := { K := NSA.Obj.El q2, field := instFieldHy, order := instLinearOrderHy, strict := q9 }
   let q168 := Tropic.Step.zero q167
   have q170 := fun (q166 : Tropic.Good q167 false false q18) => @Iff.mp (0 < q18) (¬Tropic.Good q167 true true q18) (Tropic.Op.ltNot q167 q168 q18) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q167 q18 true q166)
   let q171 := Tropic.Step.one q167
   have q172 := Tropic.Step.cmp_link q167 q3 q18 q171 (@And.right _ _ (@QS_cmp _)) q170
   have q173 := @Iff.mp _ (¬Tropic.Cmp q167 q18 q19 q171) (@Iff.refl _) (Q_gap q17)
   let q174 := Tropic.Step.cost q167 q3
   let q175 := Tropic.Op.sub q167 2 q3
   let q176 : (Tropic.Basis q167) := { base := 11, env := Tropic.fork q167 2 (Tropic.fork q167 0 (fun h => q174) (Tropic.fork q167 1 (fun h => q171) fun h => q3)) (Tropic.fork q167 4 (Tropic.fork q167 3 (fun h => q19) fun h => a)
     (Tropic.fork q167 5 (fun h => 2) fun h => q175)) }
   let q177 := Tropic.Mag.join q167 q18 (Scale.v G)
   have q178 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q167 q177)
   have q179 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q167 q176 3 q19 11 rfl rfl) _ _ (Tropic.spot_intro q167 q176 1 q171 11 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q173) q178
   have q180 := Tropic.checked q167 q176 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 3))))) 11 rfl rfl
   have q181 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q167 q176 1 q171 11 rfl rfl) _ _ (Tropic.spot_intro q167 q176 3 q19 11 rfl rfl) q173 q172 _ q179 q180
   have q182 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q167 q176 1 q171 11 rfl rfl)
   have q183 := Tropic.Mag.ofUnit _ _ q177 _ (Tropic.Mag.negUnit _ _ _ q182)
   let q185 := Tropic.Step.two q167
   have q186 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q182)
   have q189 := fun (q187 : Tropic.Good q167 false false q174) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q187)
   have q197 := Tropic.Lin.ofZero _ _ true q171 _ (@Tropic.Lin.rzPlus q167 q176 _ (@Tropic.Lin.rscale q167 q176 _ _ (@Tropic.spot_intro q167 q176 5 _ 11 rfl rfl) q171 _ (Tropic.spot_intro q167 q176 1 q171 11 rfl rfl) 1 2
     (@Tropic.Op.castRow q167 2)) _ (@Tropic.Lin.radd q167 q176 q175 _ (@Tropic.spot_intro q167 q176 6 q175 11 rfl rfl) q3 _ (Tropic.spot_intro q167 q176 2 q3 11 rfl rfl) _ _ (@Tropic.spot_intro q167 q176 5 _ 11 rfl rfl)
     (@Tropic.Op.subRow q167 _ q3)))
   have q199 := @Iff.mp _ (Tropic.Good q167 true true q175) (Tropic.Op.leSub q167 2 q3) (Scale.two_le (QS 503000000))
   have q200 := Tropic.Lin.ofGood _ _ _ q171 _ _ _ (Tropic.spot_intro q167 q176 6 q175 11 rfl rfl) q199
   have q203 := fun (q196 : ¬Tropic.Promo q167 true q171 q3) => have q198 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q167 q176 2 q3 11 rfl rfl) q196 :); have q201 := (Tropic.Lin.plus q167 q176 true q171 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 2))) q198 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) q200 :);
     (Tropic.Lin.finish q167 q176 true q171 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q167 q176 1 q171 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 5)) 1)
        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 11 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))) (Tropic.Lin.plus _ _ _ _ _ q197 _ q201) 1 (@Tropic.checked q167 q176 _ 11 rfl rfl)
        (Tropic.Step.pos_one q167) :)
   have q204 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q203)
   have q205 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q167 q177)
   have q206 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q167 q176 2 q3 11 rfl rfl) _ _ (Tropic.spot_intro q167 q176 1 q171 11 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q185 _ _ q204 q172) q205
   have q212 := fun (q165 : ¬Scale.Mod G a) => have q194 := (fun (q184 : Tropic.Cmp q167 q185 q174 q171) => have q190 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q167 q176 0 q174 11 rfl rfl) _ _
     (Tropic.spot_intro q167 q176 1 q171 11 rfl rfl) q184 q189 (Tropic.Mag.twoMark q167 (Scale.v G)) :); have q191 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q167 q176 0 q174 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q186 _ q190)
     (@Tropic.checked q167 q176 _ 11 rfl rfl) :); have q192 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q167 q176 4 a 11 rfl rfl) _ _ (Tropic.spot_intro q167 q176 1 q171 11 rfl rfl) ma (Tropic.Step.cmp_z q167
     (Scale.v G) a q171 q165) q191 :); have q193 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q167 q176 1 q171 11 rfl rfl) _ _ (Tropic.spot_intro q167 q176 4 a 11 rfl rfl) q165 q172 _ q192
     (@Tropic.checked q167 q176 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q193 :) :); have q195 := (Tropic.Mag.weak q167 q176 q177 q185 q174 (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.spot_intro q167 q176 0 q174 11 rfl rfl) q3
     (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q167 q176 2 q3 11 rfl rfl) (Tropic.Step.cost_ub _ _ q194) q189 (Tropic.Mag.twoMark q167 q177) :); have q207 := (Tropic.Mag.plus _ _ _ _ q183 _
     (Tropic.Mag.plus _ _ _ _ q195 _ q206) :); have q208 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q167 q176 0 q174 11 rfl rfl) _ q207 (@Tropic.checked q167 q176 _ 11 rfl rfl) :); have q209 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q167 q176 4 a 11 rfl rfl) _ _ (Tropic.spot_intro q167 q176 1 q171 11 rfl rfl) ma (Tropic.Step.cmp_z q167 (Scale.v G) a q171 q165) q208 :); have q210 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q167 q176 1 q171 11 rfl rfl) _ _ (Tropic.spot_intro q167 q176 4 a 11 rfl rfl) q165 q172 _ q209 (@Tropic.checked q167 q176 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q181 q210) :)
   have q214 := Tropic.Step.cmp_link q10 q3 q18 q16 (@And.right _ _ (@QS_cmp _)) q58
   let q215 := Tropic.Op.neg q10 q5
   let q216 := |q5|
   let q217 := Tropic.Op.sub q10 q216 q215
   let q218 := Tropic.Op.sub q10 |a| a
   let q219 := Tropic.Op.sub q10 q6 (q216 + |a|)
   let q220 := Tropic.Op.neg q10 a
   let q221 := Tropic.Op.sub q10 |a| q220
   let q222 : (Tropic.Basis q10) := { base := 27, env := Tropic.fork q10 12 (Tropic.fork q10 5 (Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => q22) (Tropic.fork q10 1 (fun h => q16) fun h => q18)) (Tropic.fork q10 3 (fun h => q3)
                                        (Tropic.fork q10 4 (fun h => q19) fun h => 2))) (Tropic.fork q10 8 (Tropic.fork q10 6 (fun h => q30) (Tropic.fork q10 7 (fun h => q14) fun h => q12)) (Tropic.fork q10 10 (Tropic.fork q10 9 (fun h =>
                                        q25) fun h => q6) (Tropic.fork q10 11 (fun h => q7) fun h => q5)))) (Tropic.fork q10 19 (Tropic.fork q10 15 (Tropic.fork q10 13 (fun h => Tropic.Step.cost q10 q12) (Tropic.fork q10 14 (fun h => q215)
     fun h => q56)) (Tropic.fork q10 17 (Tropic.fork q10 16 (fun h => Tropic.Op.sub q10 q216 q5) fun h => q216) (Tropic.fork q10 18 (fun h => q217) fun h => a))) (Tropic.fork q10 22 (Tropic.fork q10 20 (fun h => q218) (Tropic.fork q10 21
     (fun h => |a|) fun h => q216 + |a|)) (Tropic.fork q10 24 (Tropic.fork q10 23 (fun h => q219) fun h => q220) (Tropic.fork q10 25 (fun h => q221) fun h => q28)))) }
   have q223 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q10 q222 1 q16 27 rfl rfl)
   have q224 := Tropic.Mag.ofUnit _ _ q11 _ (Tropic.Mag.negUnit _ _ _ q223)
   have q227 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q222 1 q16 27 rfl rfl) _ _ (Tropic.spot_intro q10 q222 4 q19 27 rfl rfl) q20 q214 _ (@Tropic.Mag.weak q10 q222 _ _ q19 _
     (Tropic.spot_intro q10 q222 4 q19 27 rfl rfl) q16 _ (Tropic.spot_intro q10 q222 1 q16 27 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q20) (@Tropic.Mag.rightMark q10 _ q18 _ (@Tropic.Mag.rootMark q10 _)))
     (@Tropic.checked q10 q222 _ 27 rfl rfl)
   have q229 := Tropic.Lin.ofZero _ _ true q16 _ (@Tropic.Lin.rzPlus q10 q222 _ (@Tropic.Lin.rscale q10 q222 _ _ (@Tropic.spot_intro q10 q222 5 _ 27 rfl rfl) q16 _ (Tropic.spot_intro q10 q222 1 q16 27 rfl rfl) 1 2
     (@Tropic.Op.castRow q10 2)) _ (@Tropic.Lin.radd q10 q222 q30 _ (@Tropic.spot_intro q10 q222 6 q30 27 rfl rfl) q3 _ (Tropic.spot_intro q10 q222 3 q3 27 rfl rfl) _ _ (@Tropic.spot_intro q10 q222 5 _ 27 rfl rfl)
     (@Tropic.Op.subRow q10 _ q3)))
   have q231 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q10 q222 6 q30 27 rfl rfl) q138
   have q234 := fun (q228 : ¬Tropic.Promo q10 true q16 q3) => have q230 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q222 3 q3 27 rfl rfl) q228 :); have q232 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 3))) q230 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))) q231 :); (Tropic.Lin.finish q10 q222 true q16 true (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.spot_intro q10 q222 1 q16 27 rfl rfl) (Tropic.Pack.plus
                                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                            (Nat.pow 27 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap
                                                                                            (Tropic.Pack.spot (Nat.pow 27 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                            (Nat.pow 27 6))))) (Tropic.Lin.plus _ _ _ _ _ q229 _ q232) 1 (@Tropic.checked q10 q222 _ 27 rfl rfl) (Tropic.Step.pos_one q10) :)
   have q235 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q234)
   let q236 := Tropic.Mag.join q10 q18 (Scale.v G)
   have q237 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q10 q236)
   have q238 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q222 3 q3 27 rfl rfl) _ _ (Tropic.spot_intro q10 q222 1 q16 27 rfl rfl) (And.left (QS_cmp 503000000)) (Tropic.Step.cmp_link _ q11 _ _ q235 q214) q237
   have q243 := Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q10 q222 3 q3 27 rfl rfl) _ _ (Tropic.spot_intro q10 q222 0 q22 27 rfl rfl) (Tropic.Step.cost_lb q10 q3) (Tropic.Step.cmp_link _ q11 _ _ q235 q214)
     (Tropic.Mag.twoMark q10 q236)
   have q251 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q222 7 q14 27 rfl rfl) _ _ (Tropic.spot_intro q10 q222 8 q12 27 rfl rfl) _ _ (Tropic.spot_intro q10 q222 3 q3 27 rfl rfl) (Tropic.Op.subRow q10 q3 q12)
   have q252 := Tropic.Lin.rzPlus _ _ _ q251 _ (@Tropic.Lin.rzPlus q10 q222 _ (@Tropic.Lin.rscale q10 q222 _ _ (@Tropic.spot_intro q10 q222 5 _ 27 rfl rfl) q16 _ (Tropic.spot_intro q10 q222 1 q16 27 rfl rfl) 1 2
     (@Tropic.Op.castRow q10 2)) _ (@Tropic.Lin.radd q10 q222 q30 _ (Tropic.spot_intro q10 q222 6 q30 27 rfl rfl) q3 _ (Tropic.spot_intro q10 q222 3 q3 27 rfl rfl) _ _ (@Tropic.spot_intro q10 q222 5 _ 27 rfl rfl)
     (@Tropic.Op.subRow q10 _ q3)))
   have q257 := Tropic.Mag.ofUnit _ _ q236 _ (Tropic.Mag.negUnit _ _ _ q223)
   have q261 := Tropic.Mag.ofUnit _ _ q12 _ (Tropic.Mag.negUnit _ _ _ q223)
   have q267 := Tropic.Step.cmp_link q167 (Scale.v G) q19 q171 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q173)
   let q268 := sigma (point (quant v)) (point (quant w))
   let q269 := q5 - q268
   let q270 := htail q268 a
   let q271 := q6 - q270
   let q272 := |q271|
   let q273 := Tropic.Op.neg q167 q271
   let q274 := Tropic.Op.sub q167 q272 q273
   let q275 := q270 ^ 2
   let q276 := Tropic.Op.sub q167 q272 q271
   let q277 := Tropic.Op.mul q167 q6 q276
   let q278 := q25 - q275
   let q279 := |q5 - q268|
   let q280 := Tropic.Op.sub q167 q279 q269
   let q281 := Tropic.Op.mul q167 q6 q274
   let q282 := Tropic.Op.mul q167 q270 q276
   let q283 := Tropic.Op.mul q167 q270 q274
   let q284 := Tropic.Op.sub q167 |a| a
   let q285 : (Tropic.Basis q167) := { base := 43, env := Tropic.fork q167 9 (Tropic.fork q167 4 (Tropic.fork q167 1 (Tropic.fork q167 0 (fun h => q171) fun h => q18) (Tropic.fork q167 2 (fun h => q269) (Tropic.fork q167 3 (fun h => q6)
                                         fun h => q7))) (Tropic.fork q167 6 (Tropic.fork q167 5 (fun h => q28) fun h => q274) (Tropic.fork q167 7 (fun h => q270) (Tropic.fork q167 8 (fun h => q275) fun h => q25)))) (Tropic.fork q167 14
     (Tropic.fork q167 11 (Tropic.fork q167 10 (fun h => q5) fun h => q276) (Tropic.fork q167 12 (fun h => q277) (Tropic.fork q167 13 (fun h => q278) fun h => q280))) (Tropic.fork q167 16 (Tropic.fork q167 15 (fun h => q281) fun h => q282)
     (Tropic.fork q167 17 (fun h => q283) (Tropic.fork q167 18 (fun h => a) fun h => q284)))) }
   have q286 := @Iff.mp _ (¬Tropic.Cmp q167 q185 q18 q171) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q287 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q167 q285 1 q18 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 0 q171 43 rfl rfl) (@And.right _ _ (QS_cmp 503000000)) q170 (@Tropic.Mag.rightMark q167 _ q185 q3
     (@Tropic.Mag.rootMark q167 _))
   have q288 := Tropic.checked q167 q285 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 43 1))))) 43 rfl rfl
   have q289 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q167 q285 0 q171 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 1 q18 43 rfl rfl) q286 q267 _ q287 q288
   have q298 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q167))
   have q299 := @Cash.Proof.preB _ (Tropic.X.NF.setup q167) q270 _ _ _ 1 1 q298
   have q300 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q167) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q299 rfl
   let q301 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q270 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q167))
   let q302 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨1, 0, 0⟩) q301
   let q303 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q270 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q167))
   let q304 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨1, 0, 0⟩) q303
   have q305 := Tropic.X.NF.mul q167 q270 q270 q275 q302 q302 q304 (Tropic.Op.powTwo q167 q270) (Tropic.X.NF.atom q167 q270) (Tropic.X.NF.atom q167 q270) q300
   let q322 := Tropic.Mag.join q167 q185 q3
   have q325 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q167 q322)
   have q332 := Tropic.Step.square q167 q6 q7 (Tropic.Op.powTwo q167 q6)
   have q334 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q167 q285 0 q171 43 rfl rfl)
   have q335 := Tropic.Mag.ofUnit _ _ q322 _ (Tropic.Mag.negUnit _ _ _ q334)
   have q341 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q167 q322)
   let q351 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q25 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q167))
   let q352 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨1, 0, 0⟩) q351
   have q354 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q351 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q356 := @Cash.Proof.preB _ (Tropic.X.NF.setup q167) q6 _ _ _ 1 1 q298
   have q357 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q167) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q356 rfl
   have q358 := Tropic.X.NF.mul _ q6 q6 q7 _ _ _ (Tropic.Op.powTwo q167 q6) (Tropic.X.NF.atom q167 q6) (Tropic.X.NF.atom q167 q6) q357
   let q359 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q6 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q167))
   have q360 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q359 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q361 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q352
   have q362 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q167) _ _ _ _ _ q360 q361
   have q363 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q167 q25 q7) (Tropic.X.NF.atom q167 q25) q358 q362
   have q364 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q351 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q365 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨0, 1, 0⟩) q359
   have q366 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q365
   have q367 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q167) _ _ _ _ _ q364 q366
   have q381 := Tropic.Step.prod_sign q167 q270 q274 q283 rfl false false (@And.left _ _ (@htail_bounds q268 a)) (Tropic.Op.maxY q167 q271 q273)
   let q406 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q268 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q167))
   have q407 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q406 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q408 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q5 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q167))
   let q409 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨1, 0, 0⟩) q408
   have q410 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q409
   have q411 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q167) _ _ _ _ _ q407 q410
   have q412 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q167 q5 q268) (Tropic.X.NF.atom q167 q5) (Tropic.X.NF.atom q167 q268) q411
   let q413 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨0, 1, 0⟩) q406
   let q414 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q409 q413
   have q416 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q408
   have q417 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q167) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q416 rfl
   have q418 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q406
   have q419 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q167) _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q418 (@Eq.refl Bool true)
   let q420 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨0, 2, 0⟩) q408
   let q421 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨2, 0, 0⟩) q406
   have q422 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q420 q421
   have q423 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q167) _ _ _ _ _ _ q417 q419 q422
   have q424 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q301 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q425 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q6 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q167))
   let q426 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨1, 0, 0⟩) q425
   have q427 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q426
   have q428 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q167) _ _ _ _ _ q424 q427
   have q429 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q167 q6 q270) (Tropic.X.NF.atom q167 q6) (Tropic.X.NF.atom q167 q270) q428
   have q430 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q425 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q431 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q301 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q432 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q167))
   let q433 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨0, 1, 0⟩) q425
   let q434 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨0, 1, 0⟩) q301
   have q435 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q433 q302 q426 q434 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q167)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q167)) (@Cash.Proof.z (NSA.Obj.El q2)
     (Tropic.X.NF.setup q167)) q430 q431 q432
   let q436 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q272 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q167))
   let q437 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨1, 0, 0⟩) q436
   have q438 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q437
   have q439 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q167) _ _ _ _ _ q435 q438
   have q440 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q167 q272 q271) (Tropic.X.NF.atom q167 q272) q429 q439
   have q441 := Tropic.X.D.good _ true q274 false _ _ q440 (Tropic.Op.maxX q167 q271 q273)
   let q442 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q433 q302
   have q443 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q421 q442
   let q444 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q421 q442
   have q445 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q437 q444
   have q446 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q167) _ _ _ _ _ q443 q445
   have q447 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q420 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q437 q444)
   have q448 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q167) _ _ _ _ _ q446 q447
   have q450 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q406 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q451 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q408 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q452 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q279 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q167))
   let q453 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨1, 0, 0⟩) q452
   have q454 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q453
   have q455 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q167) _ _ _ _ _ q451 q454
   have q456 := @Cash.Proof.both _ (Tropic.X.NF.setup q167) _ _ _ _ _ _ _ q455 q450 q454
   have q457 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q167 q279 q269) (Tropic.X.NF.atom q167 q279) q412 q456
   have q458 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q167) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q418 rfl
   have q459 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q452
   have q460 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q167) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q459 (@Eq.refl Bool true)
   have q461 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q167) _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q416 rfl
   let q462 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨0, 2, 0⟩) q452
   let q463 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨2, 0, 0⟩) q408
   have q464 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q462 q463
   have q465 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q167) _ _ _ _ _ _ q460 q461 q464
   let q466 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨0, 2, 0⟩) q406
   have q467 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q462 q463) q466
   have q468 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q167) _ _ _ _ _ _ q465 q458 q467
   let q471 := a - a
   let q472 := |q471|
   let q473 := Tropic.Op.sub q167 q472 q471
   let q474 := Tropic.Op.neg q167 q471
   let q475 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q167) a (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q167))
   let q476 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨1, 0, 0⟩) q475
   have q477 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q476
   have q478 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q167 a a) (Tropic.X.NF.atom q167 a) (Tropic.X.NF.atom q167 a) q477
   have q479 := Tropic.X.NF.sub _ q168 _ _ (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q167)) _ _ (Tropic.Op.negRow q167 q471) rfl q478 q432
   let q480 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q472 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q167))
   let q481 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨1, 0, 0⟩) q480
   have q482 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q481
   have q483 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q167 q472 q474) (Tropic.X.NF.atom q167 q472) q479 q482
   have q484 := Tropic.X.D.good _ true q473 false _ _ q483 (Tropic.Op.maxY q167 q471 q474)
   have q485 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q167 q472 q471) (Tropic.X.NF.atom q167 q472) q478 q482
   have q486 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q480 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q488 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q480 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q490 := fun (q470 : ¬Tropic.Good q167 false false q473) => have q487 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.good q167 _ q473 _ _ q481 q483 (@Tropic.Step.of_zero q167 _ _ (@Tropic.Op.maxComp q167 q471 q474 q470))) q486 :);
     have q489 := (Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q484 q485) (Tropic.X.D.doneNeg _ _ _ _ _ q487 q485 q488) :); (q470 q489 :)
   have q491 := Tropic.Step.of_zero _ _ true (Classical.byContradiction q490)
   have q492 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q480
   have q493 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q167) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q492 rfl
   have q494 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q274 _ _ _ q485 q491) q493
   let q495 := q279 + q472
   have q496 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q453 q481
   have q497 := Tropic.X.NF.add q167 q279 q472 q495 q453 q481 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q453 q481) (@Eq.refl (NSA.Obj.El q2) q495) (Tropic.X.NF.atom q167 q279) (Tropic.X.NF.atom q167 q472) q496
   have q498 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q452 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q499 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q437
   have q500 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨0, 1, 0⟩) q480) q437 q481 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q167)) q437 q488 q499
   have q501 := @Cash.Proof.both _ (Tropic.X.NF.setup q167) _ _ _ _ _ _ _ q498 q500 q499
   have q502 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q167 q272 q495) (Tropic.X.NF.atom q167 q272) q497 q501
   have q503 := @Iff.mp _ (Tropic.Good q167 true true (Tropic.Op.sub q167 q272 q495)) (Tropic.Op.leSub q167 q272 q495) (htail_lip q5 a q268 a)
   have q504 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q167) _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q459 rfl
   have q505 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q167) _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q492 rfl
   have q506 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q436
   have q507 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q167) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q506 (@Eq.refl Bool true)
   let q508 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨0, 2, 0⟩) q436
   have q509 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨2, 0, 0⟩) q480) q508
   have q510 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q167) _ _ _ _ _ _ q505 q507 q509
   let q511 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨2, 0, 0⟩) q452
   have q512 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q511 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨2, 0, 0⟩) q480) q508)
   have q513 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q167) _ _ _ _ _ _ q504 q510 q512
   have q514 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q274 _ _ _ q502 q503) q513
   have q515 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q511 q508
   have q516 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q480 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q517 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q508
   have q518 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨2, 0, 0⟩) q480) q508 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨0, 2, 0⟩) q480)
     (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q167)) q508 q516 q517
   have q519 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q167) _ _ _ _ _ q518 q515
   have q520 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q452 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q521 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q463
   have q522 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q462 q463 q511 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q167)) q463 q520 q521
   have q523 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q466 q508
   have q524 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q463 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q508 q466)
   have q525 := @Cash.Proof.both _ (Tropic.X.NF.setup q167) _ _ _ _ _ _ _ q522 q523 q524
   have q527 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q408 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q528 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q436 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
   have q529 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q406 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q530 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q442
   have q531 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q421 q442 q466 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q167)) q442 q529 q530
   let q532 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨0, 1, 0⟩) q436
   have q533 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q532 q442
   have q534 := @Cash.Proof.both _ (Tropic.X.NF.setup q167) _ _ _ _ _ _ _ q528 q531 q533
   have q535 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q532 q442)
   have q536 := @Cash.Proof.both _ (Tropic.X.NF.setup q167) _ _ _ _ _ _ _ q527 q534 q535
   have q537 := Tropic.X.NF.sub _ q168 _ _ (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q167)) _ _ (Tropic.Op.negRow q167 q271) rfl q429 q435
   have q538 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q425 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q539 := @Cash.Proof.both _ (Tropic.X.NF.setup q167) _ _ _ _ _ _ _ q538 q424 q432
   let q540 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q426 q434
   have q541 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q437 q540 q442 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q167)) q437 q539 q438
   have q542 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q167 q272 q273) (Tropic.X.NF.atom q167 q272) q537 q541
   have q543 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q436 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q544 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q532 q442 q437 q540 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q167)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q167)) (@Cash.Proof.z (NSA.Obj.El q2)
     (Tropic.X.NF.setup q167)) q543 q435 q432
   let q549 := Tropic.Op.neg q167 q269
   have q550 := @Cash.Proof.both _ (Tropic.X.NF.setup q167) _ _ _ _ _ _ _ q451 q450 q432
   have q551 := Tropic.X.NF.sub _ q168 _ _ (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q167)) _ _ (Tropic.Op.negRow q167 q269) (@Eq.refl (NSA.Obj.El q2) q168) q412 q550
   have q552 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q408 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q553 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q167) _ _ _ _ _ q552 q454
   have q554 := @Cash.Proof.both _ (Tropic.X.NF.setup q167) _ _ _ _ _ _ _ q553 q407 q454
   have q555 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q167 q279 q549) (Tropic.X.NF.atom q167 q279) q551 q554
   let q557 := Tropic.Op.sub q167 q279 q549
   have q559 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q452 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q560 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨0, 1, 0⟩) q452
   let q561 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨0, 1, 0⟩) q408
   have q562 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q453 q409 q560 q561 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q167)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q167)) (@Cash.Proof.z (NSA.Obj.El q2)
     (Tropic.X.NF.setup q167)) q559 q552 q432
   have q563 := @Cash.Proof.both _ (Tropic.X.NF.setup q167) _ _ _ _ _ _ _ q562 q407 q432
   have q565 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q167) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q416 rfl
   have q566 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q167) _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) q418 rfl
   have q567 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q463 q466
   have q568 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q409 q413 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨2, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q167))) q463 q466
     (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q463 q466) q565 q566 q567
   have q570 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q406 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q571 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q408 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q572 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q560 q409
   have q573 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q560 q561 q463 q409 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q560 q409) q571 q572
   have q574 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q560 q409) q413
   have q575 := @Cash.Proof.both _ (Tropic.X.NF.setup q167) _ _ _ _ _ _ _ q573 q570 q574
   have q576 := @Cash.Proof.both _ (Tropic.X.NF.setup q167) _ _ _ _ _ _ _ q498 q552 q432
   let q577 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨1, 0, 0⟩) q406
   have q578 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q560 q409) q413 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q453 q561) q577 (@Cash.Proof.z
     (NSA.Obj.El q2) (Tropic.X.NF.setup q167)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q167)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q167)) q576 q407 q432
   have q586 := Tropic.checked q167 q285 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 14)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6)))))) 43 rfl rfl
   have q595 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q303 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q596 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q167) _ _ _ _ _ q595 q361
   have q597 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q167 q25 q275) (Tropic.X.NF.atom q167 q25) q305 q596
   let q598 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨0, 1, 0⟩) q303
   let q599 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q352 q598
   have q601 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q167) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q356 rfl
   have q602 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q301
   have q603 := @Cash.Proof.preL (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q6 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q167)) q301 q301 1 q602
   have q604 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q167) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q603 (@Eq.refl Bool true)
   let q605 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q6 (nat_lit 1) q301
   let q606 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨1, 0, 0⟩) q605
   have q607 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q365 q606
   have q608 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q167) _ _ _ _ _ _ q601 q604 q607
   have q609 := @Cash.Proof.preL _ (Tropic.X.NF.setup q167) q6 _ _ _ 1 q506
   have q610 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q167) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q609 (@Eq.refl Bool true)
   let q611 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q6 (nat_lit 1) q436
   let q612 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨1, 0, 0⟩) q611
   have q613 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q612 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q606 q365)
   have q614 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q167) _ _ _ _ _ _ q610 q608 q613
   have q615 := Tropic.X.NF.mul _ q6 _ q277 _ _ _ rfl (Tropic.X.NF.atom q167 q6) q440 q614
   have q621 := Tropic.Step.prod_sign q167 q270 q276 q282 rfl false false (And.left (htail_bounds q268 a)) (Tropic.Op.maxX q167 q271 q273)
   have q639 := Tropic.Step.prod_sign q167 q6 q276 q277 rfl false false (@And.left _ _ (@htail_bounds q5 a)) (Tropic.Op.maxX q167 q271 q273)
   have q640 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q611
   have q641 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q167) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q640 (@Eq.refl Bool true)
   have q642 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q605
   have q643 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q167) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q642 (@Eq.refl Bool true)
   have q644 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q359
   have q645 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q167) _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) q644 rfl
   let q646 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨1, 0, 1⟩) q605
   let q647 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨0, 1, 1⟩) q359
   have q648 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q646 q647
   have q649 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q167) _ _ _ _ _ _ q643 q645 q648
   let q650 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨1, 0, 1⟩) q611
   let q651 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q646 q647
   have q652 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q650 q651
   have q653 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q167) _ _ _ _ _ _ q641 q649 q652
   have q654 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q7 false _ _ q615 q639) q653
   have q655 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q352 q650
   have q656 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q598 q647
   let q657 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q647 q598
   have q658 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q646 q657
   have q659 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q167) _ _ _ _ _ q656 q658
   let q660 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q646 q657
   have q661 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q650 q352) q660
   have q662 := @Cash.Proof.both _ (Tropic.X.NF.setup q167) _ _ _ _ _ _ _ q655 q659 q661
   have q664 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q650 q660
   have q665 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q650
   have q666 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q650 q352 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨0, 1, 0⟩) q351) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q167)) q650 q364 q665
   have q667 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q167) _ _ _ _ _ q666 q664
   have q669 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q167) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q603 rfl
   let q670 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨1, 0, 0⟩) q359
   let q671 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨0, 1, 0⟩) q605
   have q672 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q670 q671
   have q673 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q167) _ _ _ _ _ _ q357 q669 q672
   have q674 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q612 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q671 q670)
   have q675 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q167) _ _ _ _ _ _ q610 q673 q674
   have q676 := Tropic.X.NF.mul _ q6 _ q281 _ _ _ (@Eq.refl (NSA.Obj.El q2) q281) (Tropic.X.NF.atom q167 q6) q542 q675
   have q679 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q167) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q640 rfl
   have q680 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q167) _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) q642 rfl
   have q681 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q167) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q644 rfl
   have q682 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q671 q670 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨0, 1, 1⟩) (@Cash.Proof.eps (NSA.Obj.El q2)
     (Tropic.X.NF.setup q167))) q646 q647 q651 q680 q681 q648
   let q683 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨0, 1, 1⟩) q611
   have q684 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q683 q651
   have q685 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q167) _ _ _ _ _ _ q679 q682 q684
   have q686 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q301
   have q687 := @Cash.Proof.preR (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q6 q301 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q167)) q301 1 q686
   have q688 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q167) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q687 (@Eq.refl Bool true)
   have q689 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q671 q304
   let q690 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q671 q304
   have q691 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q433 q302 q302 q671 q304 q690 q688 q300 q689
   have q692 := @Cash.Proof.preL _ (Tropic.X.NF.setup q167) q270 _ _ _ 1 q506
   have q693 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q167) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q692 (@Eq.refl Bool true)
   let q694 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q270 (nat_lit 1) q436
   let q695 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨1, 0, 0⟩) q694
   have q696 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q695 q690
   have q697 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q167) _ _ _ _ _ _ q693 q691 q696
   have q698 := Tropic.X.NF.mul _ q270 _ q282 _ _ _ rfl (Tropic.X.NF.atom q167 q270) q440 q697
   have q699 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q694
   have q700 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q167) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q699 (@Eq.refl Bool true)
   have q701 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q167) _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) q642 rfl
   have q702 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q303
   have q703 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q167) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q702 rfl
   let q704 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨0, 1, 1⟩) q605
   let q705 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨1, 0, 1⟩) q303
   have q706 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q704 q705
   have q707 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q167) _ _ _ _ _ _ q701 q703 q706
   let q708 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q704 q705
   have q709 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨1, 0, 1⟩) q694) q708
   have q710 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q167) _ _ _ _ _ _ q700 q707 q709
   have q711 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q7 false _ _ q698 q621) q710
   have q712 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q167) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q687 rfl
   have q713 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q167) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q299 rfl
   have q714 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q606 q598
   have q715 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q426 q434 q302 q606 q598 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q606 q598) q712 q713 q714
   have q716 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q695 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q606 q598)
   have q717 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q167) _ _ _ _ _ _ q693 q715 q716
   have q718 := Tropic.X.NF.mul _ q270 _ q283 _ _ _ (@Eq.refl (NSA.Obj.El q2) q283) (Tropic.X.NF.atom q167 q270) q542 q717
   have q721 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q167) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q699 rfl
   have q722 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q167) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q642 rfl
   have q723 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q167) _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) q702 rfl
   have q724 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q606 q598 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨0, 1, 1⟩) (@Cash.Proof.eps (NSA.Obj.El q2)
     (Tropic.X.NF.setup q167))) q704 q705 q708 q722 q723 q706
   have q725 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨0, 1, 1⟩) q694) q708
   have q726 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q167) _ _ _ _ _ _ q721 q724 q725
   have q727 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q694 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q728 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q605 (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) rfl
   have q729 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q303 (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
   have q730 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q704 q705 q704 q705 q671 q304 q690 q728 q729 q689
   have q731 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q690
   have q732 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨1, 0, 1⟩) q694) q708 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨0, 1, 1⟩) q694) q708
     (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q167)) q690 q690 q727 q730 q731
   have q734 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q605 (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) rfl
   have q735 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q647 q304
   let q736 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q647 q304
   have q737 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q704 q736
   have q738 := @Cash.Proof.both _ (Tropic.X.NF.setup q167) _ _ _ _ _ _ _ q734 q735 q737
   have q739 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q683 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q704 q736)
   have q740 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q167) _ _ _ _ _ q738 q739
   have q742 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q611 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q743 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q605 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q744 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q359 (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) rfl
   have q745 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q365
   have q746 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q647 q598 q647 q304 q365 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q167)) q365 q744 q595 q745
   have q747 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q646 q657 q704 q736 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q167)) q365 q365 q743 q746 q366
   have q748 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q650 q660 q683 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q704 q736) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q167)) q365 q365 q742 q747 q366
   have q761 := Tropic.X.D.good _ true q276 false _ _ q542 (Tropic.Op.maxY q167 q271 q273)
   have q762 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q421 q540
   let q763 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q421 q540
   have q764 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q437 q763
   have q765 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q167) _ _ _ _ _ q762 q764
   have q766 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q420 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q437 q763)
   have q767 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q167) _ _ _ _ _ q765 q766
   have q803 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (@Tropic.X.D.good q167 _ q276 _ _ _ q502 q503) q513
   have q805 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q540
   have q806 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q421 q540 q466 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q167)) q540 q529 q805
   have q807 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q532 q540
   have q808 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q437 q763 q508 q466 q532 q540 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q532 q540) q528 q806 q807
   have q809 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q532 q540)
   have q810 := @Cash.Proof.both _ (Tropic.X.NF.setup q167) _ _ _ _ _ _ _ q527 q808 q809
   have q812 := @Cash.Proof.both _ (Tropic.X.NF.setup q167) _ _ _ _ _ _ _ q543 q539 q432
   have q833 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q352
   have q834 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q167) _ _ _ _ _ q742 q833
   have q835 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q352 q365
   have q836 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q650 q352) q660 q683 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q704 q736) q352 q365
     (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q352 q365) q834 q747 q835
   have q858 := @Cash.Proof.both _ (Tropic.X.NF.setup q167) _ _ _ _ _ _ _ q552 q407 q432
   have q989 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q475 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q990 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨0, 1, 0⟩) q475
   have q991 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q577 q990
   let q992 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q990 q577
   have q993 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q561 q992
   have q994 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q167) _ _ _ _ _ q991 q993
   have q996 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q992
   have q997 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q561 q992 q409 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q167)) q992 q552 q996
   let q1018 := Tropic.Op.neg q167 a
   have q1020 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q475
   have q1021 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q167) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q1020 rfl
   have q1022 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q475 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1023 := Tropic.X.NF.sub _ q168 _ _ (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q167)) _ _ (Tropic.Op.negRow q167 a) rfl (Tropic.X.NF.atom q167 a) q1022
   let q1024 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (|a|) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q167))
   let q1025 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨1, 0, 0⟩) q1024
   have q1026 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q1025
   have q1027 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q167) _ _ _ _ _ q989 q1026
   have q1028 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q167 (|a|) q1018) (Tropic.X.NF.atom q167 (|a|)) q1023 q1027
   have q1031 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q1024 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1032 := @Cash.Proof.both _ (Tropic.X.NF.setup q167) _ _ _ _ _ _ _ q989 q1031 q432
   have q1034 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q475 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1035 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q476 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨0, 1, 0⟩) q1024)
   have q1036 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q167) _ _ _ _ _ q1034 q1035
   have q1038 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q1024 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1039 := @Cash.Proof.both _ (Tropic.X.NF.setup q167) _ _ _ _ _ _ _ q989 q1038 q432
   have q1040 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q167) _ _ _ _ _ q1022 q1026
   have q1041 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q167 (|a|) a) (Tropic.X.NF.atom q167 (|a|)) (Tropic.X.NF.atom q167 a) q1040
   have q1048 := @Cash.Proof.both _ (Tropic.X.NF.setup q167) _ _ _ _ _ _ _ q1022 q1031 q432
   let q1051 := |q268|
   let q1052 := Tropic.Op.neg q167 q268
   have q1245 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q413 q990
   let q1246 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q990 q413
   have q1247 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q409 q1246
   have q1248 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q167) _ _ _ _ _ q1245 q1247
   have q1250 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q1246
   have q1251 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q409 q1246 q561 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q167)) q1246 q451 q1250
   let q1253 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q1051 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q167))
   let q1254 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨1, 0, 0⟩) q1253
   have q1255 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q1254
   have q1256 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q167) _ _ _ _ _ q407 q1255
   have q1257 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q167 q1051 q268) (Tropic.X.NF.atom q167 q1051) (Tropic.X.NF.atom q167 q268) q1256
   have q1258 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q1253 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1259 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q1254 q413 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨0, 1, 0⟩) q1253) q577 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q167)) (@Cash.Proof.z
     (NSA.Obj.El q2) (Tropic.X.NF.setup q167)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q167)) q1258 q407 q432
   let q1261 := q1051 + |a|
   have q1262 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q1254 q1025
   have q1263 := Tropic.X.NF.add q167 q1051 (|a|) q1261 q1254 q1025 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q1254 q1025) (@Eq.refl (NSA.Obj.El q2) q1261) (Tropic.X.NF.atom q167 q1051) (Tropic.X.NF.atom q167 (|a|)) q1262
   have q1264 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q1253 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1265 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q302
   have q1266 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q167) _ _ _ _ _ q1038 q1265
   have q1267 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨0, 1, 0⟩) q1253) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (@Cash.Proof.leaf
     (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨0, 1, 0⟩) q1024) q302) q1254 q1025 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q167)) q302 q302 q1264 q1266 q1265
   have q1268 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q167 q270 q1261) (Tropic.X.NF.atom q167 q270) q1263 q1267
   have q1269 := @Iff.mp _ (Tropic.Good q167 true true (Tropic.Op.sub q167 q270 q1261)) (Tropic.Op.leSub q167 q270 q1261) (@And.right _ _ (htail_bounds q268 a))
   have q1270 := @Cash.Proof.both _ (Tropic.X.NF.setup q167) _ _ _ _ _ _ _ q1038 q431 q432
   have q1271 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨0, 1, 0⟩) q1253) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (@Cash.Proof.leaf
     (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨0, 1, 0⟩) q1024) q302) q1254 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q1025 q434) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q167)) (@Cash.Proof.z (NSA.Obj.El q2)
     (Tropic.X.NF.setup q167)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q167)) q1264 q1270 q432
   have q1272 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q270 _ _ _ q1268 q1269) q1271
   have q1273 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q577 q1025
   let q1274 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q1025 q577
   have q1275 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q1274 q434
   have q1276 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q167) _ _ _ _ _ q1273 q1275
   have q1277 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q1274 q434)
   have q1278 := @Cash.Proof.both _ (Tropic.X.NF.setup q167) _ _ _ _ _ _ _ q1264 q1276 q1277
   have q1279 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q577
   have q1280 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q1025 q577 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨0, 1, 0⟩) q1024) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q167)) q577 q1038 q1279
   have q1281 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q577 q434
   let q1282 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q577 q434
   have q1283 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q1274 q434 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨0, 1, 0⟩) q1024) q577 q1282 q1280 q1281
   have q1284 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q476 q1282
   have q1285 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q167) _ _ _ _ _ q1283 q1284
   have q1287 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q434
   have q1288 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q577 q434 q413 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q167)) q434 q407 q1287
   have q1289 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q990 q413 q476 q1282 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q167)) q434 q434 q1022 q1288 q1287
   have q1299 := Tropic.X.NF.sub _ q168 _ _ (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q167)) _ _ (Tropic.Op.negRow q167 q268) rfl (Tropic.X.NF.atom q167 q268) q407
   have q1300 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q167) _ _ _ _ _ q450 q1255
   have q1301 := Tropic.X.NF.sub q167 q1051 q1052 (Tropic.Op.sub q167 q1051 q1052) q1254 q413 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q1254 q577) (Tropic.Op.subRow q167 q1051 q1052)
     (Tropic.X.NF.atom q167 q1051) q1299 q1300
   have q1302 := @Cash.Proof.both _ (Tropic.X.NF.setup q167) _ _ _ _ _ _ _ q1258 q450 q432
   have q1304 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q413 q1025
   let q1305 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q1025 q413
   have q1306 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q1305 q434
   have q1307 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q167) _ _ _ _ _ q1304 q1306
   have q1308 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q1305 q434)
   have q1309 := @Cash.Proof.both _ (Tropic.X.NF.setup q167) _ _ _ _ _ _ _ q1264 q1307 q1308
   have q1310 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q413
   have q1311 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q1025 q413 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨0, 1, 0⟩) q1024) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q167)) q413 q1038 q1310
   have q1312 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q413 q434
   have q1313 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q1305 q434 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨0, 1, 0⟩) q1024) q413 (@Cash.Proof.node (NSA.Obj.El q2)
     (Tropic.X.NF.setup q167) q413 q434) q1311 q1312
   have q1314 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q476 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q413 q434)
   have q1315 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q167) _ _ _ _ _ q1313 q1314
   have q1317 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q167) _ _ _ _ _ q450 q1287
   have q1318 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q990 q577 q476 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q413 q434) (@Cash.Proof.z (NSA.Obj.El q2)
     (Tropic.X.NF.setup q167)) q434 q434 q1022 q1317 q1287
   have q1325 := Tropic.X.D.good _ true q270 false _ _ q542 (Tropic.Op.maxY q167 q271 q273)
   have q1326 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q577 q540
   let q1327 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q577 q540
   have q1328 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q437 q1327
   have q1329 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q167) _ _ _ _ _ q1326 q1328
   have q1330 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q561 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q437 q1327)
   have q1331 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q167) _ _ _ _ _ q1329 q1330
   have q1332 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q167) _ _ _ _ _ q430 q1287
   have q1333 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q577 q540 q433 q434 q1282 q1332 q1281
   have q1334 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q437 q1282
   have q1335 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q437 q1327 q433 q1282 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q437 q1282) q1333 q1334
   have q1336 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q561 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q437 q1282)
   have q1337 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q167) _ _ _ _ _ q1335 q1336
   have q1339 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q436 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1340 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨0, 1, 0⟩) q480) q437 q481 q532 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q167)) (@Cash.Proof.z
     (NSA.Obj.El q2) (Tropic.X.NF.setup q167)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q167)) q488 q1339 q432
   have q1341 := @Cash.Proof.both _ (Tropic.X.NF.setup q167) _ _ _ _ _ _ _ q498 q1340 q432
   have q1342 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q270 _ _ _ q502 q503) q1341
   have q1343 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q270 _ _ _ q485 q491) q486
   have q1344 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q453 q532
   have q1345 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q532
   have q1346 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q481 q532 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨0, 1, 0⟩) q480) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q167)) q532 q488 q1345
   have q1347 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q167) _ _ _ _ _ q1346 q1344
   have q1348 := @Cash.Proof.both _ (Tropic.X.NF.setup q167) _ _ _ _ _ _ _ q559 q451 q432
   have q1349 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q453 q561) q577 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q560 q409) q413 (@Cash.Proof.z
     (NSA.Obj.El q2) (Tropic.X.NF.setup q167)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q167)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q167)) q1348 q450 q432
   have q1351 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q409
   have q1352 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q167) _ _ _ _ _ q498 q1351
   have q1353 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q413 q532
   have q1354 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q409 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q532 q413)
   have q1355 := @Cash.Proof.both _ (Tropic.X.NF.setup q167) _ _ _ _ _ _ _ q1352 q1353 q1354
   have q1357 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q167) _ _ _ _ _ q450 q1287
   have q1358 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q437 q1282 q532 q413 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q167)) q434 q434 q1339 q1357 q1287
   have q1359 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q561 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q437 q1282) q409 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q532 q413) (@Cash.Proof.z
     (NSA.Obj.El q2) (Tropic.X.NF.setup q167)) q434 q434 q451 q1358 q1287
   have q1377 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q167) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q506 rfl
   have q1378 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q425
   have q1379 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q167) _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) q1378 rfl
   have q1380 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q167) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q602 rfl
   let q1381 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨1, 0, 1⟩) q425
   let q1382 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨0, 1, 1⟩) q301
   have q1383 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q1381 q1382
   have q1384 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q167) _ _ _ _ _ _ q1379 q1380 q1383
   let q1385 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨0, 1, 1⟩) q436
   let q1386 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q1381 q1382
   have q1387 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q1385 q1386
   have q1388 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q167) _ _ _ _ _ _ q1377 q1384 q1387
   have q1390 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q167) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q506 rfl
   have q1391 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q167) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q1378 rfl
   have q1392 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q167) _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) q602 rfl
   have q1393 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q426 q434 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨1, 0, 1⟩) (@Cash.Proof.eps (NSA.Obj.El q2)
     (Tropic.X.NF.setup q167))) q1381 q1382 q1386 q1391 q1392 q1383
   let q1394 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨1, 0, 1⟩) q436
   have q1395 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q1394 q1386
   have q1396 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q167) _ _ _ _ _ _ q1390 q1393 q1395
   have q1397 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q436 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q1398 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q425 (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
   have q1399 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q301 (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) rfl
   have q1400 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q426 q434
   have q1401 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q1381 q1382 q1381 q1382 q426 q434 q540 q1398 q1399 q1400
   have q1402 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q1385 q1386 q1394 q1386 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q167)) q540 q540 q1397 q1401 q805
   have q1440 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q303 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1441 := @Cash.Proof.both _ (Tropic.X.NF.setup q167) _ _ _ _ _ _ _ q354 q595 q432
   have q1443 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨0, 1, 0⟩) q351)
   have q1444 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q167) _ _ _ _ _ q595 q1443
   have q1454 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q359 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1465 := Tropic.Step.square q167 q270 q275 (Tropic.Op.powTwo q167 q270)
   have q1475 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q598
   have q1476 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q352 q598 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨0, 1, 0⟩) q351) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q167)) q598 q364 q1475
   have q1500 := Tropic.X.D.good _ true q6 false _ _ q440 (Tropic.Op.maxX q167 q271 q273)
   have q1501 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q577 q442
   let q1502 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q577 q442
   have q1503 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q437 q1502
   have q1504 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q167) _ _ _ _ _ q1501 q1503
   have q1505 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q561 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q437 q1502)
   have q1506 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q167) _ _ _ _ _ q1504 q1505
   have q1507 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q433
   have q1508 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q433 q302 q434 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q167)) q433 q424 q1507
   have q1509 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q577 q433
   let q1510 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q577 q433
   have q1511 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q577 q442 q434 q433 q1510 q1508 q1509
   have q1512 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q437 q1510
   have q1513 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q167) _ _ _ _ _ q1511 q1512
   have q1514 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q561 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q437 q1510)
   have q1515 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q167) _ _ _ _ _ q1513 q1514
   have q1518 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q433
   have q1519 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q577 q433 q413 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q167)) q433 q450 q1518
   have q1520 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q437 q1510 q532 q413 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q167)) q433 q433 q1339 q1519 q1518
   have q1521 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q561 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q437 q1510) q409 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q532 q413) (@Cash.Proof.z
     (NSA.Obj.El q2) (Tropic.X.NF.setup q167)) q433 q433 q451 q1520 q1518
   have q1540 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q167) _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) q1378 rfl
   have q1541 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q167) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q602 rfl
   let q1542 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨0, 1, 1⟩) q425
   let q1543 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨1, 0, 1⟩) q301
   have q1544 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q1542 q1543
   have q1545 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q167) _ _ _ _ _ _ q1540 q1541 q1544
   let q1546 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q1542 q1543
   have q1547 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q1394 q1546
   have q1548 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q167) _ _ _ _ _ _ q1390 q1545 q1547
   have q1549 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q167) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q1378 rfl
   have q1550 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q167) _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) q602 rfl
   have q1551 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q426 q434 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨0, 1, 1⟩) (@Cash.Proof.eps (NSA.Obj.El q2)
     (Tropic.X.NF.setup q167))) q1542 q1543 q1546 q1549 q1550 q1544
   have q1552 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q1385 q1546
   have q1553 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q437 q540 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨0, 1, 1⟩) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q167))) q1385 q1546
     (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q1385 q1546) q1377 q1551 q1552
   have q1555 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q436 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q1556 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q425 (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) rfl
   have q1557 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q301 (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
   have q1558 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q433 q302
   have q1559 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q1542 q1543 q1542 q1543 q433 q302 q442 q1556 q1557 q1558
   have q1560 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q1394 q1546 q1385 q1546 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q167)) q442 q442 q1555 q1559 q530
   have q1569 := Tropic.Step.prod_sign q167 q6 q274 q281 rfl false false (@And.left _ _ (@htail_bounds q5 a)) (Tropic.Op.maxY q167 q271 q273)
   have q1590 := fun (q266 : ¬AlmostEq q3 q25 q7) => have q294 := (fun (q293 : ¬Tropic.Cmp q167 q3 q171 q28) => q266 (@Iff.mpr _ _ (@Iff.refl _) q293) :); have q297 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q294) q267 :);
     have q326 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q167 q285 0 q171 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 5 q28 43 rfl rfl) (Classical.byContradiction q294) q267 q325 :); have q594 := (fun
     (q591 : Tropic.Cmp q167 q185 q28 q278) => have q592 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q167 q285 13 q278 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 0 q171 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
     (@clt G qi1 κ C Ω qi2 qi3 qi4 V pos d f _ _ _ q268 a l free (@Seating.walk I qi5 e h f v w mv mw) ma _)) (Tropic.Step.cmp_link _ _ _ _ q591 q297) _ (@Tropic.Mag.plus q167 q285 q322 _ q326 _ (@Tropic.Mag.weak q167 q285 q322 q185 q28 _
     (Tropic.spot_intro q167 q285 5 q28 43 rfl rfl) q278 _ (Tropic.spot_intro q167 q285 13 q278 43 rfl rfl) q591 q297 q341)) (@Tropic.checked q167 q285 _ 43 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q289 q592) :) :); have q600 := (Tropic.X.D.small q167 false q28 false q278 q599 q597 q594 :); have q1451 := (fun (q295 : Tropic.Cmp q167 q185 q28 q25) => have q852 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q167 q285 5 q28 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 9 q25 43 rfl rfl) q295 q297 q341 :); have q966 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q167 q285 5 q28 43 rfl rfl) _ _
     (Tropic.spot_intro q167 q285 9 q25 43 rfl rfl) q295 q297 (Tropic.Mag.rootMark q167 q185) :); have q1438 := (fun (q306 : Tropic.Cmp q167 q185 q25 q275) => have q319 := (fun (q316 : Tropic.Good q167 false false q270) =>
     have q317 := (Tropic.Step.prod_left q167 q270 q270 q275 (Tropic.Op.powTwo q167 q270) q316 :); (Tropic.Step.cmp_link _ _ _ _ q306 (Tropic.Step.cmp_link _ _ _ _ q295 q297) q317 :) :); have q342 := (Tropic.Mag.weak q167 q285 q322 q185 q25
     (Tropic.Pack.spot (Nat.pow 43 9)) (Tropic.spot_intro q167 q285 9 q25 43 rfl rfl) q275 (Tropic.Pack.spot (Nat.pow 43 8)) (Tropic.spot_intro q167 q285 8 q275 43 rfl rfl) q306 (Tropic.Step.cmp_link _ _ _ _ q295 q297) q341 :);
     have q850 := (Tropic.Mag.plus _ _ _ _ q326 _ (@Tropic.Mag.ofUnit q167 q285 q322 _ (@Tropic.Mag.ofMul q167 q285 q270 _ (Tropic.spot_intro q167 q285 7 q270 43 rfl rfl) q270 _ (Tropic.spot_intro q167 q285 7 q270 43 rfl rfl) q275 _
     (Tropic.spot_intro q167 q285 8 q275 43 rfl rfl) (Tropic.Op.powTwo q167 q270) (@Tropic.Step.cmp_link q167 q185 q25 q275 q306 (Tropic.Step.cmp_link _ _ _ _ q295 q297)))) :); have q857 := (fun (q848 : Tropic.Promo q167 true q270 q269) =>
     have q849 := (Tropic.Step.cmp_link _ q185 _ _ (Tropic.Step.promo_cmp _ _ _ _ q848) q319 :); have q851 := (Tropic.Mag.strong _ _ q322 _ _ _ (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl) _ _
     (Tropic.spot_intro q167 q285 0 q171 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Sigma.stable I qi5 v w _ _ _ (Seating.size h) mv mw (@point_near I v mv) (@point_near I w mw))) q849 :); have q853 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q851 _ q852) _ (@Tropic.Mag.plus q167 q285 q322 _ q342 _ (@Tropic.Mag.times q167 q285 q322 _ (@Tropic.Mag.weak q167 q285 q322 q185 q270 _ (Tropic.spot_intro q167 q285 7 q270 43 rfl rfl) q269 _
     (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q848) q319 q341) 2)) :); have q854 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q335 _ q850) _ q853 :);
     have q855 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 0 q171 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Sigma.stable I qi5 v w _ _ _ (Seating.size h) mv mw
     (@point_near I v mv) (@point_near I w mw))) q849 _ q854 (@Tropic.checked q167 q285 _ 43 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q289 q855) :) :);
     have q859 := (Tropic.X.D.negate q167 true q270 q414 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q561 q577) (Tropic.X.D.lack _ _ _ _ _ q412 q857) q858 :); have q967 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q167 q285 q185 _ (@Tropic.Mag.ofMul q167 q285 q270 _ (Tropic.spot_intro q167 q285 7 q270 43 rfl rfl) q270 _ (Tropic.spot_intro q167 q285 7 q270 43 rfl rfl) q275 _ (Tropic.spot_intro q167 q285 8 q275 43 rfl rfl)
     (Tropic.Op.powTwo q167 q270) (@Tropic.Step.cmp_link q167 q185 q25 q275 q306 (Tropic.Step.cmp_link _ _ _ _ q295 q297)))) _ q966 :); have q971 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q167 q285 9 q25 43 rfl rfl) _ _
     (Tropic.spot_intro q167 q285 8 q275 43 rfl rfl) q306 (Tropic.Step.cmp_link _ _ _ _ q295 q297) (Tropic.Mag.rootMark q167 q185) :); have q972 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q167 q285 q185 _
     (@Tropic.Mag.ofMul q167 q285 q270 _ (Tropic.spot_intro q167 q285 7 q270 43 rfl rfl) q270 _ (Tropic.spot_intro q167 q285 7 q270 43 rfl rfl) q275 _ (Tropic.spot_intro q167 q285 8 q275 43 rfl rfl) (Tropic.Op.powTwo q167 q270)
     (@Tropic.Step.cmp_link q167 q185 q25 q275 q306 (Tropic.Step.cmp_link _ _ _ _ q295 q297)))) _ q971 :); have q1244 := (fun (q1237 : Tropic.Promo q167 false q270 q269) => have q1238 := (Tropic.Step.cmp_link _ q185 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q1237) q319 :); have q1239 := (Tropic.Mag.strong _ _ q322 _ _ _ (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 0 q171 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
     (@Sigma.stable I qi5 v w _ _ _ (Seating.size h) mv mw (@point_near I v mv) (@point_near I w mw))) q1238 :); have q1240 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q1239 _ q852) _ (@Tropic.Mag.plus q167 q285 q322 _ q342 _
     (@Tropic.Mag.times q167 q285 q322 _ (@Tropic.Mag.weak q167 q285 q322 q185 q270 _ (Tropic.spot_intro q167 q285 7 q270 43 rfl rfl) q269 _ (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q1237) q319 q341) 2)) :); have q1241 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q335 _ q850) _ q1240 :); have q1242 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 0 q171 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Sigma.stable I qi5 v w _ _ _ (Seating.size h) mv mw (@point_near I v mv)
     (@point_near I w mw))) q1238 _ q1241 (@Tropic.checked q167 q285 _ 43 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q289 q1242) :) :); have q1323 := (fun (q309 : Tropic.Cmp q167 q185 q270 q6) =>
     have q320 := (Tropic.Step.prod_nz q167 q6 q6 q7 (Tropic.Op.powTwo q167 q6) (Tropic.Step.cmp_link _ _ _ _ q309 q319) (Tropic.Step.cmp_link _ _ _ _ q309 q319) :); have q321 := (Tropic.Mag.ofMul q167 q285 q6 (Tropic.Pack.spot
     (Nat.pow 43 3)) (Tropic.spot_intro q167 q285 3 q6 43 rfl rfl) q6 (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.spot_intro q167 q285 3 q6 43 rfl rfl) q7 (Tropic.Pack.spot (Nat.pow 43 4)) (Tropic.spot_intro q167 q285 4 q7 43 rfl rfl)
     (Tropic.Op.powTwo q167 q6) q320 :); have q323 := (Tropic.Mag.ofUnit _ _ q322 _ (Tropic.Mag.negUnit _ _ _ q321) :); have q324 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q167 q285 _ _ (@Tropic.Mag.negUnit q167 q285 _
     (@Tropic.Mag.ofOne q167 q285 _ (Tropic.spot_intro q167 q285 0 q171 43 rfl rfl)))) _ q323 :); have q336 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q335 2) _ (@Tropic.Mag.plus q167 q285 q322 _ q323 _
     (@Tropic.Mag.times q167 q285 q322 _ q326 2)) :); have q846 := (fun (q310 : Tropic.Promo q167 false q270 q5) => have q337 := (Tropic.Step.cmp_link _ q185 _ _ (Tropic.Step.promo_cmp _ _ _ _ q310) q319 :);
     have q338 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q167 q285 10 q5 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 0 q171 43 rfl rfl) (@Sigma.mild _ qi5 _ _ _ (Seating.size h) mv mw) q337 q325 :);
     have q343 := (Tropic.Mag.weak q167 q285 q322 q185 q270 (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.spot_intro q167 q285 7 q270 43 rfl rfl) q5 (Tropic.Pack.spot (Nat.pow 43 10)) (Tropic.spot_intro q167 q285 10 q5 43 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q310) q319 q341 :); have q344 := (Tropic.Mag.times q167 q285 q322 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 7)))) q343 2 :); have q588 := (fun
     (q311 : Tropic.Cmp q167 q185 q28 q281) => have q315 := (fun (q313 : Tropic.Good q167 false false q274) => Tropic.Step.cmp_link _ _ _ _ q311 q297 (Tropic.Step.prod_right _ q6 _ q281 rfl q313) :); have q329 := (Tropic.Mag.times _ _ _ _
     (@Tropic.Mag.ofUnit q167 q285 q322 _ (@Tropic.Mag.ofMul q167 q285 q6 _ (Tropic.spot_intro q167 q285 3 q6 43 rfl rfl) q274 _ (Tropic.spot_intro q167 q285 6 q274 43 rfl rfl) q281 _ (Tropic.spot_intro q167 q285 15 q281 43 rfl rfl) rfl
     (@Tropic.Step.cmp_link q167 q185 q28 q281 q311 q297))) 2 :); have q330 := (Tropic.Mag.plus _ _ _ _ q329 _ (@Tropic.Mag.times q167 q285 q322 _ (@Tropic.Mag.weak q167 q285 q322 q185 q28 _
     (Tropic.spot_intro q167 q285 5 q28 43 rfl rfl) q281 _ (Tropic.spot_intro q167 q285 15 q281 43 rfl rfl) q311 q297 (@Tropic.Mag.leftMark q167 q322 q185 q3 (Tropic.Mag.rootMark q167 q322))) 2) :);
     have q345 := (Tropic.Mag.plus _ _ _ _ q329 _ (Tropic.Mag.plus _ _ _ _ q342 _ q344) :); have q378 := (fun (q312 : Tropic.Cmp q167 q185 q274 q269) => have q327 := (Tropic.Mag.strong _ _ q322 _ _ _
     (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 0 q171 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Sigma.stable I qi5 v w _ _ _ (@Seating.size I e h) mv mw (@point_near I v mv) (@point_near I w mw)))
     (Tropic.Step.cmp_link _ _ _ _ q312 q315) :); have q328 := (Tropic.Mag.plus _ _ _ _ q324 _ (Tropic.Mag.plus _ _ _ _ q326 _ q327) :); have q339 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q338 2) _ q327 :);
     have q340 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q167 q285 q322 _ (@Tropic.Mag.ofMul q167 q285 q270 _ (@Tropic.spot_intro q167 q285 7 q270 43 rfl rfl) q270 _ (@Tropic.spot_intro q167 q285 7 q270 43 rfl rfl) q275 _
     (@Tropic.spot_intro q167 q285 8 q275 43 rfl rfl) (Tropic.Op.powTwo q167 q270) (@Tropic.Step.cmp_link q167 q185 q25 q275 q306 (Tropic.Step.cmp_link _ _ _ _ q295 q297)))) _ q339 :); have q350 := (fun
     (q333 : Tropic.Promo q167 true q7 q25) => have q346 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q167 q285 q322 _ (@Tropic.Mag.weak q167 q285 q322 q185 q28 _ (Tropic.spot_intro q167 q285 5 q28 43 rfl rfl) q281 _
     (Tropic.spot_intro q167 q285 15 q281 43 rfl rfl) q311 q297 q341) 2) _ (@Tropic.Mag.plus q167 q285 q322 _ (@Tropic.Mag.weak q167 q285 q322 q185 q7 _ (Tropic.spot_intro q167 q285 4 q7 43 rfl rfl) q25 _
     (Tropic.spot_intro q167 q285 9 q25 43 rfl rfl) (@Tropic.Step.promo_cmp q167 q7 q25 _ q333) q320 q341) _ (@Tropic.Mag.times q167 q285 q322 _ (@Tropic.Mag.weak q167 q285 q322 q185 q274 _
     (Tropic.spot_intro q167 q285 6 q274 43 rfl rfl) q269 _ (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl) q312 q315 q341) 2)) :); have q347 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q336 _ q340) _
     (Tropic.Mag.plus _ _ _ _ q345 _ q346) :); have q348 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 0 q171 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
     (@Sigma.stable I qi5 v w _ _ _ (@Seating.size I e h) mv mw (@point_near I v mv) (@point_near I w mw))) (Tropic.Step.cmp_link _ _ _ _ q312 q315) _ q347 (@Tropic.checked q167 q285 _ 43 rfl rfl) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q289 q348) :) :); have q353 := (Tropic.X.D.lack q167 q7 true q25 q352 (Tropic.X.NF.atom q167 q25) q350 :); have q355 := (Tropic.X.D.negate q167 true q7 q352 (@Cash.Proof.leaf (NSA.Obj.El q2)
     (Tropic.X.NF.setup q167) (⟨0, 1, 0⟩) q351) q353 q354 :); have q371 := (fun (q331 : ¬Tropic.Promo q167 false q7 q28) => have q368 := (Tropic.X.D.plus _ _ _ _ _ _ q355 (Tropic.X.D.lack _ _ _ _ _ q363 q331) q367 :);
     have q369 := (Tropic.Step.sign_zero _ _ q332 (Tropic.X.D.doneNeg _ _ _ _ _ q368 q358 q360) :); (Tropic.Step.prod_nz q167 q6 q6 q7 (Tropic.Op.powTwo q167 q6) (Tropic.Step.cmp_link _ _ _ _ q309 q319)
     (Tropic.Step.cmp_link _ _ _ _ q309 q319) q369 :) :); have q372 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q371) :); have q373 := (Tropic.Mag.weak _ _ _ q185 _ _ (Tropic.spot_intro q167 q285 4 q7 43 rfl rfl) _ _
     (Tropic.spot_intro q167 q285 5 q28 43 rfl rfl) q372 q320 q341 :); have q374 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q167 q285 q322 _ (@Tropic.Mag.weak q167 q285 q322 q185 q274 _
     (Tropic.spot_intro q167 q285 6 q274 43 rfl rfl) q269 _ (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl) q312 q315 (@Tropic.Mag.leftMark q167 q322 q185 q3 (Tropic.Mag.rootMark q167 q322))) 2) _ q373 :);
     have q375 := (Tropic.Mag.plus _ _ _ _ q328 _ (Tropic.Mag.plus _ _ _ _ q330 _ q374) :); have q376 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 0 q171 43 rfl rfl)
     (@Iff.mp _ _ (@Iff.refl _) (@Sigma.stable I qi5 v w _ _ _ (@Seating.size I e h) mv mw (@point_near I v mv) (@point_near I w mw))) (Tropic.Step.cmp_link _ _ _ _ q312 q315) _ q375 (@Tropic.checked q167 q285 _ 43 rfl rfl) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q289 q376) :) :); have q405 := (fun (q382 : Tropic.Promo q167 true q274 q269) => have q383 := (Tropic.Step.cmp_link _ q185 _ _ (Tropic.Step.promo_cmp _ _ _ _ q382) q315 :);
     have q384 := (Tropic.Mag.strong _ _ q322 _ _ _ (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 0 q171 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Sigma.stable I qi5 v w _ _ _ (Seating.size h) mv mw
     (@point_near I v mv) (@point_near I w mw))) q383 :); have q385 := (Tropic.Mag.plus _ _ _ _ q324 _ (Tropic.Mag.plus _ _ _ _ q326 _ q384) :); have q388 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q167 q285 q322 _
     (@Tropic.Mag.ofMul q167 q285 q270 _ (Tropic.spot_intro q167 q285 7 q270 43 rfl rfl) q270 _ (Tropic.spot_intro q167 q285 7 q270 43 rfl rfl) q275 _ (Tropic.spot_intro q167 q285 8 q275 43 rfl rfl) (Tropic.Op.powTwo q167 q270)
     (@Tropic.Step.cmp_link q167 q185 q25 q275 q306 (Tropic.Step.cmp_link _ _ _ _ q295 q297)))) _ (@Tropic.Mag.plus q167 q285 q322 _ (Tropic.Mag.times _ _ _ _ q338 2) _ q384) :); have q393 := (fun (q387 : Tropic.Promo q167 true q7 q25) =>
     have q389 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q167 q285 q322 _ (@Tropic.Mag.weak q167 q285 q322 q185 q28 _ (Tropic.spot_intro q167 q285 5 q28 43 rfl rfl) q281 _
     (Tropic.spot_intro q167 q285 15 q281 43 rfl rfl) q311 q297 q341) 2) _ (@Tropic.Mag.plus q167 q285 q322 _ (@Tropic.Mag.weak q167 q285 q322 q185 q7 _ (Tropic.spot_intro q167 q285 4 q7 43 rfl rfl) q25 _
     (Tropic.spot_intro q167 q285 9 q25 43 rfl rfl) (@Tropic.Step.promo_cmp q167 q7 q25 _ q387) q320 q341) _ (@Tropic.Mag.times q167 q285 q322 _ (@Tropic.Mag.weak q167 q285 q322 q185 q274 _
     (Tropic.spot_intro q167 q285 6 q274 43 rfl rfl) q269 _ (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q382) q315 q341) 2)) :); have q390 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q336 _ q388) _ (Tropic.Mag.plus _ _ _ _ q345 _ q389) :); have q391 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 0 q171 43 rfl rfl)
     (@Iff.mp _ _ (@Iff.refl _) (@Sigma.stable I qi5 v w _ _ _ (Seating.size h) mv mw (@point_near I v mv) (@point_near I w mw))) q383 _ q390 (@Tropic.checked q167 q285 _ 43 rfl rfl) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q289 q391) :) :); have q394 := (Tropic.X.D.lack q167 q7 true q25 q352 (Tropic.X.NF.atom q167 q25) q393 :); have q398 := (fun (q386 : ¬Tropic.Promo q167 false q7 q28) =>
     have q395 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q394 q354) (@Tropic.X.D.lack q167 q7 _ q28 _ q363 q386) q367 :); have q396 := (Tropic.Step.sign_zero _ _ q332 (Tropic.X.D.doneNeg _ _ _ _ _ q395 q358 q360) :);
     (Tropic.Step.prod_nz q167 q6 q6 q7 (Tropic.Op.powTwo q167 q6) (Tropic.Step.cmp_link _ _ _ _ q309 q319) (Tropic.Step.cmp_link _ _ _ _ q309 q319) q396 :) :); have q399 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q398) :); have q400 := (Tropic.Mag.weak _ _ _ q185 _ _ (Tropic.spot_intro q167 q285 4 q7 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 5 q28 43 rfl rfl) q399 q320 q341 :); have q401 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.times q167 q285 q322 _ (@Tropic.Mag.weak q167 q285 q322 q185 q274 _ (Tropic.spot_intro q167 q285 6 q274 43 rfl rfl) q269 _ (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q382) q315 q341) 2) _ q400 :); have q402 := (Tropic.Mag.plus _ _ _ _ q385 _ (Tropic.Mag.plus _ _ _ _ q330 _ q401) :); have q403 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 0 q171 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Sigma.stable I qi5 v w _ _ _ (Seating.size h) mv mw (@point_near I v mv)
     (@point_near I w mw))) q383 _ q402 (@Tropic.checked q167 q285 _ 43 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q289 q403) :) :); have q415 := (Tropic.X.D.lack q167 q274 true q269 q414 q412 q405 :);
     have q449 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q415 q423) q441 q448 :); have q548 := (fun (q380 : ¬Tropic.Cmp q167 q185 q274 q280) => have q469 := (Tropic.X.D.scale _ _ _ _ _ _ _ _
     (Tropic.X.D.small _ true _ true _ _ q457 q380) q468 :); have q526 := (Tropic.X.D.plus _ _ _ _ _ _ q469 (Tropic.X.D.plus _ _ _ _ _ _ q494 q514 q519) q525 :); have q545 := (Tropic.X.D.doneNeg q167 true q274 (@Cash.Proof.node
     (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q532 q442) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q437 q540) (Tropic.X.D.plus _ _ _ _ _ _ q449 q526 q536) q542 q544 :);
     have q546 := (Tropic.Step.prod_sign q167 q270 q274 q283 (@Eq.refl (NSA.Obj.El q2) q283) false true (And.left (htail_bounds q268 a)) q545 :); (Tropic.Step.prod_nz q167 q270 q274 q283 (@Eq.refl (NSA.Obj.El q2) q283) q319 q315
     (Tropic.Step.sign_zero _ _ q381 q546) :) :); have q556 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q548) q315 :); have q558 := (Tropic.Step.of_zero _ q557 true (Tropic.Op.maxComp q167 q269 q549 q556) :);
     have q564 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q280 _ _ _ q555 q558) q563 :); have q582 := (fun (q379 : ¬Tropic.Promo q167 false q280 q269) => have q569 := (Tropic.X.D.scale _ _ _ _ _ _ _ _
     (Tropic.X.D.lack _ _ _ _ _ q412 q379) q568 :); have q579 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q569 q564 q575) q457 q578 :); have q580 := (Tropic.Step.sign_zero _ q280 (@Tropic.Op.maxX q167 q269 _) q579 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q548) q315 q580 :) :); have q583 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q582) :); have q584 := (Tropic.Mag.weak _ _ _ q185 _ _
     (Tropic.spot_intro q167 q285 14 q280 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl) q583 q556 (Tropic.Mag.rootMark q167 q185) :); have q585 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q167 q285 6 q274 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 14 q280 43 rfl rfl) (Classical.byContradiction q548) q315 (Tropic.Mag.rootMark q167 q185) :); have q587 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 6 q274 43 rfl rfl) q378 (Tropic.Step.cmp_link _ q185 _ _ q583 q556) _ (Tropic.Mag.plus _ _ _ _ q584 _ q585) q586 :); (Tropic.Mag.finish _ _ q587 :) :);
     have q818 := (fun (q616 : Tropic.Cmp q167 q185 q28 q277) => have q620 := (fun (q618 : Tropic.Good q167 false false q276) => Tropic.Step.cmp_link _ _ _ _ q616 q297 (Tropic.Step.prod_right _ q6 _ q277 rfl q618) :);
     have q629 := (Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q167 q285 q322 _ (@Tropic.Mag.ofMul q167 q285 q6 _ (Tropic.spot_intro q167 q285 3 q6 43 rfl rfl) q276 _ (@Tropic.spot_intro q167 q285 11 q276 43 rfl rfl) q277 _
     (@Tropic.spot_intro q167 q285 12 q277 43 rfl rfl) rfl (@Tropic.Step.cmp_link q167 q185 q28 q277 q616 q297))) 2 :); have q630 := (Tropic.Mag.plus _ _ _ _ q629 _ (Tropic.Mag.plus _ _ _ _ q342 _ q344) :);
     have q677 := (Tropic.Step.prod_right _ q6 q274 q281 rfl (Tropic.Op.maxComp q167 q271 q273 q620) :); have q678 := (Tropic.X.D.good _ _ q7 _ _ _ q676 (Tropic.Step.of_zero _ _ true q677) :);
     have q719 := (Tropic.Step.prod_right _ q270 q274 q283 rfl (Tropic.Op.maxComp q167 q271 q273 q620) :); have q720 := (Tropic.X.D.good _ _ q7 _ _ _ q718 (Tropic.Step.of_zero _ _ true q719) :);
     have q733 := (Tropic.X.D.plus _ _ _ _ _ _ q711 (Tropic.X.D.scale _ _ _ _ _ _ _ _ q720 q726) q732 :); have q741 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q678 q685) q733 q740 :);
     have q753 := (Tropic.Mag.plus _ _ _ _ q629 _ (@Tropic.Mag.times q167 q285 q322 _ (@Tropic.Mag.weak q167 q285 q322 q185 q28 _ (Tropic.spot_intro q167 q285 5 q28 43 rfl rfl) q277 _
     (@Tropic.spot_intro q167 q285 12 q277 43 rfl rfl) q616 q297 q341) 2) :); have q759 := (fun (q622 : Tropic.Promo q167 true q276 q269) => have q625 := (Tropic.Step.cmp_link _ q185 _ _ (Tropic.Step.promo_cmp _ _ _ _ q622) q620 :);
     have q626 := (Tropic.Mag.strong _ _ q322 _ _ _ (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 0 q171 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Sigma.stable I qi5 v w _ _ _ (Seating.size h) mv mw
     (@point_near I v mv) (@point_near I w mw))) q625 :); have q627 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q338 2) _ q626 :); have q628 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q167 q285 q322 _
     (@Tropic.Mag.ofMul q167 q285 q270 _ (Tropic.spot_intro q167 q285 7 q270 43 rfl rfl) q270 _ (Tropic.spot_intro q167 q285 7 q270 43 rfl rfl) q275 _ (Tropic.spot_intro q167 q285 8 q275 43 rfl rfl) (Tropic.Op.powTwo q167 q270)
     (@Tropic.Step.cmp_link q167 q185 q25 q275 q306 (Tropic.Step.cmp_link _ _ _ _ q295 q297)))) _ q627 :); have q637 := (fun (q624 : Tropic.Promo q167 true q7 q25) => have q631 := (Tropic.Mag.weak _ _ _ q185 _ _
     (Tropic.spot_intro q167 q285 4 q7 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 9 q25 43 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q624) q320 q341 :); have q632 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q167 q285 q322 _
     (@Tropic.Mag.weak q167 q285 q322 q185 q276 _ (@Tropic.spot_intro q167 q285 11 q276 43 rfl rfl) q269 _ (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q622) q620 q341) 2) _ q631 :);
     have q633 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q167 q285 q322 _ (@Tropic.Mag.weak q167 q285 q322 q185 q28 _ (Tropic.spot_intro q167 q285 5 q28 43 rfl rfl) q277 _
     (@Tropic.spot_intro q167 q285 12 q277 43 rfl rfl) q616 q297 q341) 2) _ q632 :); have q634 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q336 _ q628) _ (Tropic.Mag.plus _ _ _ _ q630 _ q633) :);
     have q635 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 0 q171 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Sigma.stable I qi5 v w _ _ _ (Seating.size h) mv mw
     (@point_near I v mv) (@point_near I w mw))) q625 _ q634 (@Tropic.checked q167 q285 _ 43 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q289 q635) :) :);
     have q638 := (Tropic.X.D.lack q167 q7 true q25 q352 (Tropic.X.NF.atom q167 q25) q637 :); have q751 := (fun (q623 : ¬Tropic.Promo q167 false q7 q278) => have q663 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.lack _ _ _ _ _ q597 q623) q654 q662 :); have q668 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q638 q354) q663 q667 :); have q749 := (Tropic.X.D.doneNeg _ _ _ _ _
     (Tropic.X.D.plus _ _ _ _ _ _ q668 q741 q748) q358 q360 :); (Tropic.Step.prod_nz q167 q6 q6 q7 (Tropic.Op.powTwo q167 q6) (Tropic.Step.cmp_link _ _ _ _ q309 q319) (Tropic.Step.cmp_link _ _ _ _ q309 q319)
     (Tropic.Step.sign_zero _ _ q332 q749) :) :); have q752 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q751) :); have q754 := (Tropic.Mag.weak _ _ _ q185 _ _ (Tropic.spot_intro q167 q285 4 q7 43 rfl rfl) _ _
     (Tropic.spot_intro q167 q285 13 q278 43 rfl rfl) q752 q320 q341 :); have q755 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q167 q285 q322 _ (@Tropic.Mag.weak q167 q285 q322 q185 q276 _
     (@Tropic.spot_intro q167 q285 11 q276 43 rfl rfl) q269 _ (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q622) q620 q341) 2) _ q754 :); have q756 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q167 q285 q322 _ q324 _ (@Tropic.Mag.plus q167 q285 q322 _ (@Tropic.Mag.times q167 q285 q322 _ q326 2) _ (@Tropic.Mag.times q167 q285 q322 _ q626 2))) _ (Tropic.Mag.plus _ _ _ _ q753 _ q755) :);
     have q757 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q167 q285 13 q278 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 0 q171 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@clt G qi1 κ C Ω qi2 qi3 qi4 V pos d f _ _ _ q268 a l free
     (@Seating.walk I qi5 e h f v w mv mw) ma _)) (Tropic.Step.cmp_link _ q185 _ _ q752 q320) _ q756 (@Tropic.checked q167 q285 _ 43 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q289 q757) :) :);
     have q760 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q412 q759) q423 :); have q790 := (fun (q769 : Tropic.Cmp q167 q185 q276 q269) => have q772 := (Tropic.Mag.strong _ _ q322 _ _ _
     (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 0 q171 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Sigma.stable I qi5 v w _ _ _ (Seating.size h) mv mw (@point_near I v mv) (@point_near I w mw)))
     (Tropic.Step.cmp_link _ _ _ _ q769 q620) :); have q773 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q338 2) _ q772 :); have q774 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q167 q285 q322 _
     (@Tropic.Mag.ofMul q167 q285 q270 _ (Tropic.spot_intro q167 q285 7 q270 43 rfl rfl) q270 _ (Tropic.spot_intro q167 q285 7 q270 43 rfl rfl) q275 _ (Tropic.spot_intro q167 q285 8 q275 43 rfl rfl) (Tropic.Op.powTwo q167 q270)
     (@Tropic.Step.cmp_link q167 q185 q25 q275 q306 (Tropic.Step.cmp_link _ _ _ _ q295 q297)))) _ q773 :); have q779 := (fun (q771 : Tropic.Promo q167 true q7 q25) => have q775 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q167 q285 q322 _
     (@Tropic.Mag.weak q167 q285 q322 q185 q28 _ (Tropic.spot_intro q167 q285 5 q28 43 rfl rfl) q277 _ (@Tropic.spot_intro q167 q285 12 q277 43 rfl rfl) q616 q297 q341) 2) _ (@Tropic.Mag.plus q167 q285 q322 _
     (@Tropic.Mag.times q167 q285 q322 _ (@Tropic.Mag.weak q167 q285 q322 q185 q276 _ (Tropic.spot_intro q167 q285 11 q276 43 rfl rfl) q269 _ (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl) q769 q620 q341) 2) _
     (@Tropic.Mag.weak q167 q285 q322 q185 q7 _ (Tropic.spot_intro q167 q285 4 q7 43 rfl rfl) q25 _ (Tropic.spot_intro q167 q285 9 q25 43 rfl rfl) (@Tropic.Step.promo_cmp q167 q7 q25 _ q771) q320 q341)) :);
     have q776 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q336 _ q774) _ (Tropic.Mag.plus _ _ _ _ q630 _ q775) :); have q777 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl) _ _
     (Tropic.spot_intro q167 q285 0 q171 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Sigma.stable I qi5 v w _ _ _ (Seating.size h) mv mw (@point_near I v mv) (@point_near I w mw))) (Tropic.Step.cmp_link _ _ _ _ q769 q620) _ q776
     (@Tropic.checked q167 q285 _ 43 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q289 q777) :) :); have q780 := (Tropic.X.D.lack q167 q7 true q25 q352 (Tropic.X.NF.atom q167 q25) q779 :);
     have q784 := (fun (q770 : ¬Tropic.Promo q167 false q7 q278) => have q781 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q780 q354) (@Tropic.X.D.plus q167 _ q7 q599 _ _
     (@Tropic.X.D.lack q167 q7 _ q278 q599 q597 q770) q654 q662) q667 :); have q782 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q781 q741 q748) q358 q360 :); (Tropic.Step.prod_nz q167 q6 q6 q7 (Tropic.Op.powTwo q167 q6)
     (Tropic.Step.cmp_link _ _ _ _ q309 q319) (Tropic.Step.cmp_link _ _ _ _ q309 q319) (Tropic.Step.sign_zero _ _ q332 q782) :) :); have q785 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q784) :);
     have q786 := (Tropic.Mag.plus _ _ _ _ q753 _ (@Tropic.Mag.plus q167 q285 q322 _ (@Tropic.Mag.times q167 q285 q322 _ (@Tropic.Mag.weak q167 q285 q322 q185 q276 _ (Tropic.spot_intro q167 q285 11 q276 43 rfl rfl) q269 _
     (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl) q769 q620 q341) 2) _ (@Tropic.Mag.weak q167 q285 q322 q185 q7 _ (Tropic.spot_intro q167 q285 4 q7 43 rfl rfl) q278 _ (Tropic.spot_intro q167 q285 13 q278 43 rfl rfl) q785 q320 q341)) :);
     have q787 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q167 q285 q322 _ q324 _ (@Tropic.Mag.plus q167 q285 q322 _ (@Tropic.Mag.times q167 q285 q322 _ q326 2) _ (@Tropic.Mag.times q167 q285 q322 _ q772 2))) _ q786 :);
     have q788 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q167 q285 13 q278 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 0 q171 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@clt G qi1 κ C Ω qi2 qi3 qi4 V pos d f _ _ _ q268 a l free
     (@Seating.walk I qi5 e h f v w mv mw) ma _)) (Tropic.Step.cmp_link _ q185 _ _ q785 q320) _ q787 (@Tropic.checked q167 q285 _ 43 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q289 q788) :) :);
     have q800 := (fun (q768 : Tropic.Cmp q167 q185 q276 q280) => have q792 := (Tropic.Op.maxComp q167 q269 q549 (Tropic.Step.cmp_link _ _ _ _ q768 q620) :); have q793 := (Tropic.X.D.good q167 true q280 true q557 (@Cash.Proof.node
     (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q453 q409) q413) q555 (Tropic.Step.of_zero _ q557 true q792) :); have q796 := (fun (q791 : ¬Tropic.Promo q167 false q280 q269) =>
     have q794 := (Tropic.X.D.plus _ _ _ _ _ _ (@Tropic.X.D.scale q167 _ q280 _ 2 0 q414 _ (@Tropic.X.D.lack q167 q280 _ q269 q414 q412 q791) q568) (Tropic.X.D.negate _ _ _ _ _ q793 q563) q575 :); have q795 := (Tropic.Step.sign_zero _ q280
     (Tropic.Op.maxX q167 q269 q549) (Tropic.X.D.doneNeg _ _ _ _ _ q794 q457 q578) :); (Tropic.Step.cmp_link _ _ _ _ q768 q620 q795 :) :); have q797 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q796) :);
     have q798 := (Tropic.Step.cmp_link _ q185 _ _ q797 (Tropic.Step.cmp_link _ _ _ _ q768 q620) :); have q799 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl) _ _
     (Tropic.spot_intro q167 q285 11 q276 43 rfl rfl) q790 q798 _ (@Tropic.Mag.plus q167 q285 q185 _ (@Tropic.Mag.weak q167 q285 q185 q185 q276 _ (Tropic.spot_intro q167 q285 11 q276 43 rfl rfl) q280 _
     (Tropic.spot_intro q167 q285 14 q280 43 rfl rfl) q768 q620 (Tropic.Mag.rootMark q167 q185)) _ (@Tropic.Mag.weak q167 q285 q185 q185 q280 _ (Tropic.spot_intro q167 q285 14 q280 43 rfl rfl) q269 _
     (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl) q797 (Tropic.Step.cmp_link _ _ _ _ q768 q620) (Tropic.Mag.rootMark q167 q185))) (@Tropic.checked q167 q285 _ 43 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q799 :) :);
     have q801 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q457 q800) q468 :); have q816 := (fun (q617 : ¬Tropic.Cmp q167 q185 q276 q473) => have q802 := (Tropic.X.D.scale q167 true q276 true 2 0 q481
     (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨0, 2, 0⟩) q480) (Tropic.X.D.small _ true _ true _ _ q485 q617) q493 :); have q804 := (Tropic.X.D.plus _ _ _ _ _ _ q801 (Tropic.X.D.plus _ _ _ _ _ _ q802 q803 q519) q525 :);
     have q811 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q760 q761 q767) q804 q810 :); have q813 := (Tropic.X.D.doneNeg q167 true q276 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q532 q540)
     (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q437 q442) q811 q440 q812 :); have q814 := (Tropic.Step.prod_sign q167 q270 q276 q282 (@Eq.refl (NSA.Obj.El q2) q282) false true (And.left (htail_bounds q268 a)) q813 :);
     (Tropic.Step.prod_nz q167 q270 q276 q282 (@Eq.refl (NSA.Obj.El q2) q282) q319 q620 (Tropic.Step.sign_zero _ _ q621 q814) :) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q816) q620 (Classical.byContradiction q490) :) :);
     have q819 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q615 q818) q653 :); have q828 := (fun (q820 : Tropic.Cmp q167 q185 q28 q282) => have q823 := (fun (q821 : Tropic.Good q167 false false q276) =>
     Tropic.Step.cmp_link _ _ _ _ q820 q297 (Tropic.Step.prod_right _ q270 _ q282 rfl q821) :); have q824 := (Tropic.Step.prod_nz _ q6 _ q277 rfl (Tropic.Step.cmp_link _ _ _ _ q309 q319) q823 :); have q825 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q167 q285 q185 _ (@Tropic.Mag.negUnit q167 q285 _ (@Tropic.Mag.ofMul q167 q285 q6 _ (Tropic.spot_intro q167 q285 3 q6 43 rfl rfl) q276 _ (Tropic.spot_intro q167 q285 11 q276 43 rfl rfl) q277 _
     (Tropic.spot_intro q167 q285 12 q277 43 rfl rfl) rfl q824))) _ (@Tropic.Mag.ofUnit q167 q285 q185 _ (@Tropic.Mag.ofMul q167 q285 q270 _ (Tropic.spot_intro q167 q285 7 q270 43 rfl rfl) q276 _
     (Tropic.spot_intro q167 q285 11 q276 43 rfl rfl) q282 _ (@Tropic.spot_intro q167 q285 16 q282 43 (@Eq.refl (NSA.Obj.El q2) q282) rfl) (@Eq.refl (NSA.Obj.El q2) q282) (@Tropic.Step.cmp_link q167 q185 q28 q282 q820 q297))) :);
     have q826 := (Tropic.Mag.plus _ _ _ _ q825 _ (@Tropic.Mag.plus q167 q285 q185 _ (@Tropic.Mag.weak q167 q285 q185 q185 q270 _ (Tropic.spot_intro q167 q285 7 q270 43 rfl rfl) q6 _ (Tropic.spot_intro q167 q285 3 q6 43 rfl rfl) q309 q319
     (Tropic.Mag.rootMark q167 q185)) _ (@Tropic.Mag.weak q167 q285 q185 q185 q28 _ (Tropic.spot_intro q167 q285 5 q28 43 rfl rfl) q282 _ (@Tropic.spot_intro q167 q285 16 q282 43 (@Eq.refl (NSA.Obj.El q2) q282) rfl) q820 q297
     (Tropic.Mag.rootMark q167 q185))) :); have q827 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q167 q285 12 q277 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 5 q28 43 rfl rfl) q818 q824 _ q826
     (@Tropic.checked q167 q285 _ 43 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q827 :) :); have q829 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q698 q828) q710 :);
     have q831 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q676 q588) q685 :); have q839 := (fun (q590 : ¬Tropic.Cmp q167 q185 q28 q283) => have q830 := (Tropic.X.D.scale _ _ _ _ _ _ _ _
     (Tropic.X.D.small _ false _ true _ _ q718 q590) q726 :); have q832 := (Tropic.X.D.plus _ _ _ _ _ _ q831 (Tropic.X.D.plus _ _ _ _ _ _ q829 q830 q732) q740 :); have q837 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.plus _ _ _ _ _ _ q600 q819 q662) q832 q836 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q294) q267 (Tropic.X.D.donePos _ _ _ _ q837 q363) :) :); have q841 := (fun
     (q589 : Tropic.Good q167 false false q274) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q839) q297 (Tropic.Step.prod_right _ q270 _ q283 rfl q589) :); have q842 := (Tropic.Step.prod_nz _ q6 _ q281 rfl
     (Tropic.Step.cmp_link _ _ _ _ q309 q319) q841 :); have q843 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q167 q285 q185 _ (@Tropic.Mag.negUnit q167 q285 _ (@Tropic.Mag.ofMul q167 q285 q6 _
     (Tropic.spot_intro q167 q285 3 q6 43 rfl rfl) q274 _ (Tropic.spot_intro q167 q285 6 q274 43 rfl rfl) q281 _ (Tropic.spot_intro q167 q285 15 q281 43 rfl rfl) (@Eq.refl (NSA.Obj.El q2) q281) q842))) _ (@Tropic.Mag.ofUnit q167 q285 q185 _
     (@Tropic.Mag.ofMul q167 q285 q270 _ (Tropic.spot_intro q167 q285 7 q270 43 rfl rfl) q274 _ (Tropic.spot_intro q167 q285 6 q274 43 rfl rfl) q283 _ (@Tropic.spot_intro q167 q285 17 q283 43 (@Eq.refl (NSA.Obj.El q2) q283) rfl) (@Eq.refl
     (NSA.Obj.El q2) q283) (@Tropic.Step.cmp_link q167 q185 q28 q283 (Classical.byContradiction q839) q297))) :); have q844 := (Tropic.Mag.plus _ _ _ _ q843 _ (@Tropic.Mag.plus q167 q285 q185 _ (@Tropic.Mag.weak q167 q285 q185 q185 q270 _
     (Tropic.spot_intro q167 q285 7 q270 43 rfl rfl) q6 _ (Tropic.spot_intro q167 q285 3 q6 43 rfl rfl) q309 q319 (Tropic.Mag.rootMark q167 q185)) _ (@Tropic.Mag.weak q167 q285 q185 q185 q28 _
     (Tropic.spot_intro q167 q285 5 q28 43 rfl rfl) q283 _ (@Tropic.spot_intro q167 q285 17 q283 43 (@Eq.refl (NSA.Obj.El q2) q283) rfl) (Classical.byContradiction q839) q297 (Tropic.Mag.rootMark q167 q185))) :);
     have q845 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q167 q285 15 q281 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 5 q28 43 rfl rfl) q588 q842 _ q844 (@Tropic.checked q167 q285 _ 43 rfl (@Eq.refl Bool true)) :);
     (Tropic.Mag.finish _ _ q845 :) :); have q847 := (Tropic.X.D.lack q167 q270 false q5 q409 (Tropic.X.NF.atom q167 q5) q846 :); have q964 := (fun (q861 : Tropic.Cmp q167 q185 q6 a) => have q867 := (Tropic.Mag.plus _ _ _ _ q335 _
     (@Tropic.Mag.plus q167 q285 q322 _ q326 _ (@Tropic.Mag.weak q167 q285 q322 q3 a _ (Tropic.spot_intro q167 q285 18 a 43 rfl rfl) q171 _ (Tropic.spot_intro q167 q285 0 q171 43 rfl rfl) ma (@Tropic.Step.cmp_link q167 q185 q6 a q861
     (Tropic.Step.cmp_link _ _ _ _ q309 q319)) q325)) :); have q898 := (fun (q862 : Tropic.Cmp q167 q185 q28 q281) => have q866 := (fun (q864 : Tropic.Good q167 false false q274) => Tropic.Step.cmp_link _ _ _ _ q862 q297
     (Tropic.Step.prod_right _ q6 _ q281 rfl q864) :); have q868 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q167 q285 5 q28 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 15 q281 43 rfl rfl) q862 q297 q341 :);
     have q869 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q167 q285 q322 _ (@Tropic.Mag.ofMul q167 q285 q6 _ (Tropic.spot_intro q167 q285 3 q6 43 rfl rfl) q274 _ (Tropic.spot_intro q167 q285 6 q274 43 rfl rfl) q281 _
     (Tropic.spot_intro q167 q285 15 q281 43 rfl rfl) (@Eq.refl (NSA.Obj.El q2) q281) (@Tropic.Step.cmp_link q167 q185 q28 q281 q862 q297))) _ q868 :); have q873 := (fun (q863 : Tropic.Cmp q167 q185 q274 q269) =>
     have q870 := (Tropic.Mag.plus _ _ _ _ q869 _ (@Tropic.Mag.plus q167 q285 q322 _ (@Tropic.Mag.weak q167 q285 q322 q185 q274 _ (Tropic.spot_intro q167 q285 6 q274 43 rfl rfl) q269 _
     (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl) q863 q866 q341) _ (@Tropic.Mag.weak q167 q285 q322 q185 q6 _ (Tropic.spot_intro q167 q285 3 q6 43 rfl rfl) a _ (Tropic.spot_intro q167 q285 18 a 43 rfl rfl) q861
     (Tropic.Step.cmp_link _ _ _ _ q309 q319) q341)) :); have q871 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 0 q171 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
     (@Sigma.stable I qi5 v w _ _ _ (Seating.size h) mv mw (@point_near I v mv) (@point_near I w mw))) (Tropic.Step.cmp_link _ _ _ _ q863 q866) _ (Tropic.Mag.plus _ _ _ _ q867 _ q870) (@Tropic.checked q167 q285 _ 43 rfl
     (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q289 q871) :) :); have q881 := (fun (q876 : Tropic.Promo q167 true q274 q269) => have q877 := (Tropic.Step.cmp_link _ q185 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q876) q866 :); have q878 := (Tropic.Mag.plus _ _ _ _ q867 _ (@Tropic.Mag.plus q167 q285 q322 _ q869 _ (@Tropic.Mag.plus q167 q285 q322 _ (@Tropic.Mag.weak q167 q285 q322 q185 q274 _
     (Tropic.spot_intro q167 q285 6 q274 43 rfl rfl) q269 _ (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q876) q866 q341) _ (@Tropic.Mag.weak q167 q285 q322 q185 q6 _
     (Tropic.spot_intro q167 q285 3 q6 43 rfl rfl) a _ (Tropic.spot_intro q167 q285 18 a 43 rfl rfl) q861 (Tropic.Step.cmp_link _ _ _ _ q309 q319) q341))) :); have q879 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 0 q171 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Sigma.stable I qi5 v w _ _ _ (Seating.size h) mv mw (@point_near I v mv)
     (@point_near I w mw))) q877 _ q878 (@Tropic.checked q167 q285 _ 43 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q289 q879) :) :); have q882 := (Tropic.X.D.scale _ _ _ _ _ _ _ _
     (Tropic.X.D.lack _ _ _ _ _ q412 q881) q423 :); have q888 := (fun (q875 : ¬Tropic.Cmp q167 q185 q274 q280) => have q883 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q457 q875) q468 :);
     have q884 := (Tropic.X.D.plus _ _ _ _ _ _ q883 (Tropic.X.D.plus _ _ _ _ _ _ q494 q514 q519) q525 :); have q885 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q882 q441 q448) q884 q536 :);
     have q886 := (Tropic.Step.prod_sign q167 q270 q274 q283 (@Eq.refl (NSA.Obj.El q2) q283) false true (And.left (htail_bounds q268 a)) (Tropic.X.D.doneNeg _ _ _ _ _ q885 q542 q544) :); (Tropic.Step.prod_nz q167 q270 q274 q283 (@Eq.refl
     (NSA.Obj.El q2) q283) q319 q866 (Tropic.Step.sign_zero _ _ q381 q886) :) :); have q889 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q888) q866 :); have q890 := (Tropic.Step.of_zero _ q557 true
     (Tropic.Op.maxComp q167 q269 q549 q889) :); have q891 := (Tropic.X.D.good q167 true q280 true q557 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (@Cash.Proof.node (NSA.Obj.El q2)
     (Tropic.X.NF.setup q167) q453 q409) q413) q555 q890 :); have q895 := (fun (q874 : ¬Tropic.Promo q167 false q280 q269) => have q892 := (Tropic.X.D.plus _ _ _ _ _ _ (@Tropic.X.D.scale q167 _ q280 _ 2 0 q414 _
     (@Tropic.X.D.lack q167 q280 _ q269 q414 q412 q874) q568) (Tropic.X.D.negate _ _ _ _ _ q891 q563) q575 :); have q893 := (Tropic.Step.sign_zero _ q280 (Tropic.Op.maxX q167 q269 q549) (Tropic.X.D.doneNeg _ _ _ _ _ q892 q457 q578) :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q888) q866 q893 :) :); have q896 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q895) :); have q897 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 6 q274 43 rfl rfl) q873 (Tropic.Step.cmp_link _ q185 _ _ q896 q889) _ (@Tropic.Mag.plus q167 q285 q185 _ (@Tropic.Mag.weak q167 q285 q185 q185 q280 _
     (Tropic.spot_intro q167 q285 14 q280 43 rfl rfl) q269 _ (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl) q896 q889 (Tropic.Mag.rootMark q167 q185)) _ (@Tropic.Mag.weak q167 q285 q185 q185 q274 _
     (Tropic.spot_intro q167 q285 6 q274 43 rfl rfl) q280 _ (Tropic.spot_intro q167 q285 14 q280 43 rfl rfl) (Classical.byContradiction q888) q866 (Tropic.Mag.rootMark q167 q185))) q586 :); (Tropic.Mag.finish _ _ q897 :) :);
     have q940 := (fun (q901 : Tropic.Cmp q167 q185 q28 q277) => have q905 := (fun (q903 : Tropic.Good q167 false false q276) => Tropic.Step.cmp_link _ _ _ _ q901 q297 (Tropic.Step.prod_right _ q6 _ q277 rfl q903) :);
     have q906 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q167 q285 5 q28 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 12 q277 43 rfl rfl) q901 q297 q341 :); have q907 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q167 q285 q322 _
     (@Tropic.Mag.ofMul q167 q285 q6 _ (Tropic.spot_intro q167 q285 3 q6 43 rfl rfl) q276 _ (Tropic.spot_intro q167 q285 11 q276 43 rfl rfl) q277 _ (Tropic.spot_intro q167 q285 12 q277 43 rfl rfl) rfl
     (@Tropic.Step.cmp_link q167 q185 q28 q277 q901 q297))) _ q906 :); have q911 := (fun (q902 : Tropic.Cmp q167 q185 q276 q269) => have q908 := (Tropic.Mag.plus _ _ _ _ q907 _ (@Tropic.Mag.plus q167 q285 q322 _
     (@Tropic.Mag.weak q167 q285 q322 q185 q276 _ (Tropic.spot_intro q167 q285 11 q276 43 rfl rfl) q269 _ (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl) q902 q905 q341) _ (@Tropic.Mag.weak q167 q285 q322 q185 q6 _
     (Tropic.spot_intro q167 q285 3 q6 43 rfl rfl) a _ (Tropic.spot_intro q167 q285 18 a 43 rfl rfl) q861 (Tropic.Step.cmp_link _ _ _ _ q309 q319) q341)) :); have q909 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 0 q171 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Sigma.stable I qi5 v w _ _ _ (Seating.size h) mv mw (@point_near I v mv) (@point_near I w mw)))
     (Tropic.Step.cmp_link _ _ _ _ q902 q905) _ (Tropic.Mag.plus _ _ _ _ q867 _ q908) (@Tropic.checked q167 q285 _ 43 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q289 q909) :) :); have q919 := (fun
     (q914 : Tropic.Promo q167 true q276 q269) => have q915 := (Tropic.Step.cmp_link _ q185 _ _ (Tropic.Step.promo_cmp _ _ _ _ q914) q905 :); have q916 := (Tropic.Mag.plus _ _ _ _ q867 _ (@Tropic.Mag.plus q167 q285 q322 _ q907 _
     (@Tropic.Mag.plus q167 q285 q322 _ (@Tropic.Mag.weak q167 q285 q322 q185 q276 _ (Tropic.spot_intro q167 q285 11 q276 43 rfl rfl) q269 _ (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q914) q905 q341) _
     (@Tropic.Mag.weak q167 q285 q322 q185 q6 _ (Tropic.spot_intro q167 q285 3 q6 43 rfl rfl) a _ (Tropic.spot_intro q167 q285 18 a 43 rfl rfl) q861 (Tropic.Step.cmp_link _ _ _ _ q309 q319) q341))) :);
     have q917 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 0 q171 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Sigma.stable I qi5 v w _ _ _ (Seating.size h) mv mw
     (@point_near I v mv) (@point_near I w mw))) q915 _ q916 (@Tropic.checked q167 q285 _ 43 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q289 q917) :) :); have q920 := (Tropic.X.D.scale _ _ _ _ _ _ _ _
     (Tropic.X.D.lack _ _ _ _ _ q412 q919) q423 :); have q923 := (fun (q921 : Tropic.Cmp q167 q185 q276 q473) => Tropic.Step.cmp_link _ _ _ _ q921 q905 (Classical.byContradiction q490) :); have q924 := (Tropic.X.D.scale _ _ _ _ _ _ _ _
     (Tropic.X.D.small _ true _ true _ _ q485 q923) q493 :); have q930 := (fun (q913 : ¬Tropic.Cmp q167 q185 q276 q280) => have q925 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q457 q913) q468 :);
     have q926 := (Tropic.X.D.plus _ _ _ _ _ _ q925 (Tropic.X.D.plus _ _ _ _ _ _ q924 q803 q519) q525 :); have q927 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q920 q761 q767) q926 q810 :);
     have q928 := (Tropic.Step.prod_sign q167 q270 q276 q282 (@Eq.refl (NSA.Obj.El q2) q282) false true (And.left (htail_bounds q268 a)) (Tropic.X.D.doneNeg _ _ _ _ _ q927 q440 q812) :); (Tropic.Step.prod_nz q167 q270 q276 q282 (@Eq.refl
     (NSA.Obj.El q2) q282) q319 q905 (Tropic.Step.sign_zero _ _ q621 q928) :) :); have q931 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q930) q905 :); have q932 := (Tropic.Step.of_zero _ q557 true
     (Tropic.Op.maxComp q167 q269 q549 q931) :); have q933 := (Tropic.X.D.good q167 true q280 true q557 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (@Cash.Proof.node (NSA.Obj.El q2)
     (Tropic.X.NF.setup q167) q453 q409) q413) q555 q932 :); have q937 := (fun (q912 : ¬Tropic.Promo q167 false q280 q269) => have q934 := (Tropic.X.D.plus _ _ _ _ _ _ (@Tropic.X.D.scale q167 _ q280 _ 2 0 q414 _
     (@Tropic.X.D.lack q167 q280 _ q269 q414 q412 q912) q568) (Tropic.X.D.negate _ _ _ _ _ q933 q563) q575 :); have q935 := (Tropic.Step.sign_zero _ q280 (Tropic.Op.maxX q167 q269 q549) (Tropic.X.D.doneNeg _ _ _ _ _ q934 q457 q578) :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q930) q905 q935 :) :); have q938 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q937) :); have q939 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 11 q276 43 rfl rfl) q911 (Tropic.Step.cmp_link _ q185 _ _ q938 q931) _ (@Tropic.Mag.plus q167 q285 q185 _ (@Tropic.Mag.weak q167 q285 q185 q185 q276 _
     (Tropic.spot_intro q167 q285 11 q276 43 rfl rfl) q280 _ (Tropic.spot_intro q167 q285 14 q280 43 rfl rfl) (Classical.byContradiction q930) q905 (Tropic.Mag.rootMark q167 q185)) _ (@Tropic.Mag.weak q167 q285 q185 q185 q280 _
     (Tropic.spot_intro q167 q285 14 q280 43 rfl rfl) q269 _ (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl) q938 q931 (Tropic.Mag.rootMark q167 q185))) (@Tropic.checked q167 q285 _ 43 rfl (@Eq.refl Bool true)) :);
     (Tropic.Mag.finish _ _ q939 :) :); have q941 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q615 q940) q653 :); have q950 := (fun (q942 : Tropic.Cmp q167 q185 q28 q282) => have q945 := (fun
     (q943 : Tropic.Good q167 false false q276) => Tropic.Step.cmp_link _ _ _ _ q942 q297 (Tropic.Step.prod_right _ q270 _ q282 rfl q943) :); have q946 := (Tropic.Step.prod_nz _ q6 _ q277 rfl
     (Tropic.Step.cmp_link _ _ _ _ q309 q319) q945 :); have q947 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q167 q285 q185 _ (@Tropic.Mag.negUnit q167 q285 _ (@Tropic.Mag.ofMul q167 q285 q6 _
     (Tropic.spot_intro q167 q285 3 q6 43 rfl rfl) q276 _ (Tropic.spot_intro q167 q285 11 q276 43 rfl rfl) q277 _ (Tropic.spot_intro q167 q285 12 q277 43 rfl rfl) rfl q946))) _ (@Tropic.Mag.ofUnit q167 q285 q185 _
     (@Tropic.Mag.ofMul q167 q285 q270 _ (Tropic.spot_intro q167 q285 7 q270 43 rfl rfl) q276 _ (Tropic.spot_intro q167 q285 11 q276 43 rfl rfl) q282 _ (@Tropic.spot_intro q167 q285 16 q282 43 (@Eq.refl (NSA.Obj.El q2) q282) rfl) (@Eq.refl
     (NSA.Obj.El q2) q282) (@Tropic.Step.cmp_link q167 q185 q28 q282 q942 q297))) :); have q948 := (Tropic.Mag.plus _ _ _ _ q947 _ (@Tropic.Mag.plus q167 q285 q185 _ (@Tropic.Mag.weak q167 q285 q185 q185 q270 _
     (Tropic.spot_intro q167 q285 7 q270 43 rfl rfl) q6 _ (Tropic.spot_intro q167 q285 3 q6 43 rfl rfl) q309 q319 (Tropic.Mag.rootMark q167 q185)) _ (@Tropic.Mag.weak q167 q285 q185 q185 q28 _
     (Tropic.spot_intro q167 q285 5 q28 43 rfl rfl) q282 _ (@Tropic.spot_intro q167 q285 16 q282 43 (@Eq.refl (NSA.Obj.El q2) q282) rfl) q942 q297 (Tropic.Mag.rootMark q167 q185))) :); have q949 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q167 q285 12 q277 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 5 q28 43 rfl rfl) q940 q946 _ q948 (@Tropic.checked q167 q285 _ 43 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q949 :) :);
     have q951 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q698 q950) q710 :); have q953 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q676 q898) q685 :); have q957 := (fun
     (q900 : ¬Tropic.Cmp q167 q185 q28 q283) => have q952 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q718 q900) q726 :); have q954 := (Tropic.X.D.plus _ _ _ _ _ _ q953
     (Tropic.X.D.plus _ _ _ _ _ _ q951 q952 q732) q740 :); have q955 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q600 q941 q662) q954 q836 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q294) q267
     (Tropic.X.D.donePos _ _ _ _ q955 q363) :) :); have q959 := (fun (q899 : Tropic.Good q167 false false q274) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q957) q297 (Tropic.Step.prod_right _ q270 _ q283 rfl q899) :);
     have q960 := (Tropic.Step.prod_nz _ q6 _ q281 rfl (Tropic.Step.cmp_link _ _ _ _ q309 q319) q959 :); have q961 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q167 q285 q185 _ (@Tropic.Mag.negUnit q167 q285 _
     (@Tropic.Mag.ofMul q167 q285 q6 _ (Tropic.spot_intro q167 q285 3 q6 43 rfl rfl) q274 _ (Tropic.spot_intro q167 q285 6 q274 43 rfl rfl) q281 _ (Tropic.spot_intro q167 q285 15 q281 43 rfl rfl) (@Eq.refl (NSA.Obj.El q2) q281) q960))) _
     (@Tropic.Mag.ofUnit q167 q285 q185 _ (@Tropic.Mag.ofMul q167 q285 q270 _ (Tropic.spot_intro q167 q285 7 q270 43 rfl rfl) q274 _ (Tropic.spot_intro q167 q285 6 q274 43 rfl rfl) q283 _ (@Tropic.spot_intro q167 q285 17 q283 43 (@Eq.refl
     (NSA.Obj.El q2) q283) rfl) (@Eq.refl (NSA.Obj.El q2) q283) (@Tropic.Step.cmp_link q167 q185 q28 q283 (Classical.byContradiction q957) q297))) :); have q962 := (Tropic.Mag.plus _ _ _ _ q961 _ (@Tropic.Mag.plus q167 q285 q185 _
     (@Tropic.Mag.weak q167 q285 q185 q185 q270 _ (Tropic.spot_intro q167 q285 7 q270 43 rfl rfl) q6 _ (Tropic.spot_intro q167 q285 3 q6 43 rfl rfl) q309 q319 (Tropic.Mag.rootMark q167 q185)) _ (@Tropic.Mag.weak q167 q285 q185 q185 q28 _
     (Tropic.spot_intro q167 q285 5 q28 43 rfl rfl) q283 _ (@Tropic.spot_intro q167 q285 17 q283 43 (@Eq.refl (NSA.Obj.El q2) q283) rfl) (Classical.byContradiction q957) q297 (Tropic.Mag.rootMark q167 q185))) :);
     have q963 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q167 q285 15 q281 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 5 q28 43 rfl rfl) q898 q960 _ q962 (@Tropic.checked q167 q285 _ 43 rfl (@Eq.refl Bool true)) :);
     (Tropic.Mag.finish _ _ q963 :) :); have q968 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q167 q285 q185 _ (Tropic.Mag.negUnit _ _ _ q321)) _ q967 :); have q973 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q167 q285 q185 _
     (Tropic.Mag.negUnit _ _ _ q321)) _ q972 :); have q987 := (fun (q860 : Tropic.Promo q167 true q270 a) => have q965 := (Tropic.Step.cmp_link _ q185 _ _ (Tropic.Step.promo_cmp _ _ _ _ q860) q319 :); have q976 := (fun
     (q970 : Tropic.Promo q167 true q7 q25) => have q974 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q167 q285 q185 _ (@Tropic.Mag.weak q167 q285 q185 q185 q270 _ (Tropic.spot_intro q167 q285 7 q270 43 rfl rfl) a _
     (Tropic.spot_intro q167 q285 18 a 43 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q860) q319 (Tropic.Mag.rootMark q167 q185)) 2) _ (@Tropic.Mag.plus q167 q285 q185 _ (@Tropic.Mag.weak q167 q285 q185 q185 q7 _
     (Tropic.spot_intro q167 q285 4 q7 43 rfl rfl) q25 _ (Tropic.spot_intro q167 q285 9 q25 43 rfl rfl) (@Tropic.Step.promo_cmp q167 q7 q25 _ q970) q320 (Tropic.Mag.rootMark q167 q185)) _ (@Tropic.Mag.strong q167 q285 q185 q185 a _
     (Tropic.spot_intro q167 q285 18 a 43 rfl rfl) q6 _ (Tropic.spot_intro q167 q285 3 q6 43 rfl rfl) q964 q965)) :); have q975 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q167 q285 18 a 43 rfl rfl) _ _
     (Tropic.spot_intro q167 q285 3 q6 43 rfl rfl) q964 q965 _ (Tropic.Mag.plus _ _ _ _ q973 _ q974) (@Tropic.checked q167 q285 _ 43 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q975 :) :);
     have q977 := (Tropic.X.D.lack q167 q7 true q25 q352 (Tropic.X.NF.atom q167 q25) q976 :); have q981 := (fun (q969 : ¬Tropic.Promo q167 false q7 q28) => have q978 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q977 q354)
     (@Tropic.X.D.lack q167 q7 _ q28 _ q363 q969) q367 :); have q979 := (Tropic.Step.sign_zero _ _ q332 (Tropic.X.D.doneNeg _ _ _ _ _ q978 q358 q360) :); (Tropic.Step.prod_nz q167 q6 q6 q7 (Tropic.Op.powTwo q167 q6)
     (Tropic.Step.cmp_link _ _ _ _ q309 q319) (Tropic.Step.cmp_link _ _ _ _ q309 q319) q979 :) :); have q982 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q981) :); have q983 := (Tropic.Mag.weak _ _ _ q185 _ _
     (Tropic.spot_intro q167 q285 4 q7 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 5 q28 43 rfl rfl) q982 q320 (Tropic.Mag.rootMark q167 q185) :); have q984 := (Tropic.Mag.strong _ _ q185 _ _ _
     (Tropic.spot_intro q167 q285 18 a 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 3 q6 43 rfl rfl) q964 q965 :); have q985 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q167 q285 q185 _ (@Tropic.Mag.weak q167 q285 q185 q185 q25 _
     (Tropic.spot_intro q167 q285 9 q25 43 rfl rfl) q275 _ (Tropic.spot_intro q167 q285 8 q275 43 rfl rfl) q306 (Tropic.Step.cmp_link _ _ _ _ q295 q297) (Tropic.Mag.rootMark q167 q185)) _ (@Tropic.Mag.times q167 q285 q185 _
     (@Tropic.Mag.weak q167 q285 q185 q185 q270 _ (Tropic.spot_intro q167 q285 7 q270 43 rfl rfl) a _ (Tropic.spot_intro q167 q285 18 a 43 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q860) q319 (Tropic.Mag.rootMark q167 q185)) 2)) _
     (Tropic.Mag.plus _ _ _ _ q983 _ q984) :); have q986 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q167 q285 18 a 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 3 q6 43 rfl rfl) q964 q965 _ (Tropic.Mag.plus _ _ _ _ q968 _ q985)
     (@Tropic.checked q167 q285 _ 43 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q986 :) :); have q988 := (Tropic.X.D.lack q167 q270 true a q476 (Tropic.X.NF.atom q167 a) q987 :); have q995 := (Tropic.X.D.plus _ _ _ _ _ _ q859
     (Tropic.X.D.negate _ _ _ _ _ q988 q989) q994 :); have q998 := (Tropic.X.D.plus q167 true q270 q409 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q561 q992) q992 q847 q995 q997 :); have q1016 := (fun
     (q1000 : Tropic.Cmp q167 q185 q270 a) => have q1005 := (fun (q1002 : Tropic.Promo q167 true q7 q25) => have q1003 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q167 q285 q185 _ (@Tropic.Mag.weak q167 q285 q185 q185 q270 _
     (Tropic.spot_intro q167 q285 7 q270 43 rfl rfl) a _ (Tropic.spot_intro q167 q285 18 a 43 rfl rfl) q1000 q319 (Tropic.Mag.rootMark q167 q185)) 2) _ (@Tropic.Mag.plus q167 q285 q185 _ (@Tropic.Mag.weak q167 q285 q185 q185 q7 _
     (Tropic.spot_intro q167 q285 4 q7 43 rfl rfl) q25 _ (Tropic.spot_intro q167 q285 9 q25 43 rfl rfl) (@Tropic.Step.promo_cmp q167 q7 q25 _ q1002) q320 (Tropic.Mag.rootMark q167 q185)) _ (@Tropic.Mag.strong q167 q285 q185 q185 a _
     (Tropic.spot_intro q167 q285 18 a 43 rfl rfl) q6 _ (Tropic.spot_intro q167 q285 3 q6 43 rfl rfl) q964 (Tropic.Step.cmp_link _ _ _ _ q1000 q319))) :); have q1004 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q167 q285 18 a 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 3 q6 43 rfl rfl) q964 (Tropic.Step.cmp_link _ _ _ _ q1000 q319) _ (Tropic.Mag.plus _ _ _ _ q973 _ q1003) (@Tropic.checked q167 q285 _ 43 rfl
     (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q1004 :) :); have q1006 := (Tropic.X.D.lack q167 q7 true q25 q352 (Tropic.X.NF.atom q167 q25) q1005 :); have q1010 := (fun (q1001 : ¬Tropic.Promo q167 false q7 q28) =>
     have q1007 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q1006 q354) (@Tropic.X.D.lack q167 q7 _ q28 _ q363 q1001) q367 :); have q1008 := (Tropic.Step.sign_zero _ _ q332 (Tropic.X.D.doneNeg _ _ _ _ _ q1007 q358 q360) :);
     (Tropic.Step.prod_nz q167 q6 q6 q7 (Tropic.Op.powTwo q167 q6) (Tropic.Step.cmp_link _ _ _ _ q309 q319) (Tropic.Step.cmp_link _ _ _ _ q309 q319) q1008 :) :); have q1011 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q1010) :); have q1012 := (Tropic.Mag.weak _ _ _ q185 _ _ (Tropic.spot_intro q167 q285 4 q7 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 5 q28 43 rfl rfl) q1011 q320 (Tropic.Mag.rootMark q167 q185) :);
     have q1013 := (Tropic.Mag.strong _ _ q185 _ _ _ (Tropic.spot_intro q167 q285 18 a 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 3 q6 43 rfl rfl) q964 (Tropic.Step.cmp_link _ _ _ _ q1000 q319) :); have q1014 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q167 q285 q185 _ q971 _ (@Tropic.Mag.times q167 q285 q185 _ (@Tropic.Mag.weak q167 q285 q185 q185 q270 _ (Tropic.spot_intro q167 q285 7 q270 43 rfl rfl) a _ (Tropic.spot_intro q167 q285 18 a 43 rfl rfl) q1000 q319
     (Tropic.Mag.rootMark q167 q185)) 2)) _ (Tropic.Mag.plus _ _ _ _ q1012 _ q1013) :); have q1015 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q167 q285 18 a 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 3 q6 43 rfl rfl) q964
     (Tropic.Step.cmp_link _ _ _ _ q1000 q319) _ (Tropic.Mag.plus _ _ _ _ q968 _ q1014) (@Tropic.checked q167 q285 _ 43 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q1015 :) :); have q1047 := (fun
     (q999 : Tropic.Cmp q167 q185 q270 q284) => have q1029 := (Tropic.Op.maxComp q167 a q1018 (Tropic.Step.cmp_link _ _ _ _ q999 q319) :); have q1030 := (Tropic.Step.of_zero _ (Tropic.Op.sub q167 |a| q1018) true q1029 :);
     have q1033 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q284 _ _ _ q1028 q1030) q1032 :); have q1043 := (fun (q1017 : ¬Tropic.Promo q167 false q284 a) => have q1019 := (Tropic.X.D.lack q167 q284 false a q476
     (Tropic.X.NF.atom q167 a) q1017 :); have q1037 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q1019 q1021) q1033 q1036 :); have q1042 := (Tropic.Step.sign_zero _ q284 (Tropic.Op.maxX q167 a q1018)
     (Tropic.X.D.doneNeg _ _ _ _ _ q1037 q1041 q1039) :); (Tropic.Step.cmp_link _ _ _ _ q999 q319 q1042 :) :); have q1044 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q1043) :);
     have q1045 := (Tropic.Step.cmp_link _ q185 _ _ q1044 (Tropic.Step.cmp_link _ _ _ _ q999 q319) :); have q1046 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q167 q285 18 a 43 rfl rfl) _ _
     (Tropic.spot_intro q167 q285 7 q270 43 rfl rfl) q1016 q1045 _ (@Tropic.Mag.plus q167 q285 q185 _ (@Tropic.Mag.weak q167 q285 q185 q185 q270 _ (Tropic.spot_intro q167 q285 7 q270 43 rfl rfl) q284 _
     (@Tropic.spot_intro q167 q285 19 q284 43 rfl rfl) q999 q319 (Tropic.Mag.rootMark q167 q185)) _ (@Tropic.Mag.weak q167 q285 q185 q185 q284 _ (@Tropic.spot_intro q167 q285 19 q284 43 rfl rfl) a _
     (Tropic.spot_intro q167 q285 18 a 43 rfl rfl) q1044 (Tropic.Step.cmp_link _ _ _ _ q999 q319) (Tropic.Mag.rootMark q167 q185))) (@Tropic.checked q167 q285 _ 43 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q1046 :) :);
     have q1049 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q1041 q1047) q1048 :); have q1235 := (fun (q1054 : Tropic.Promo q167 true q270 q5) => have q1066 := (Tropic.Step.cmp_link _ q185 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q1054) q319 :); have q1067 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q167 q285 10 q5 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 0 q171 43 rfl rfl) (@Sigma.mild _ qi5 _ _ _
     (Seating.size h) mv mw) q1066 q325 :); have q1130 := (fun (q1055 : Tropic.Cmp q167 q185 q28 q281) => have q1059 := (fun (q1057 : Tropic.Good q167 false false q274) => Tropic.Step.cmp_link _ _ _ _ q1055 q297
     (Tropic.Step.prod_right _ q6 _ q281 rfl q1057) :); have q1062 := (Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q167 q285 q322 _ (@Tropic.Mag.ofMul q167 q285 q6 _ (Tropic.spot_intro q167 q285 3 q6 43 rfl rfl) q274 _
     (Tropic.spot_intro q167 q285 6 q274 43 rfl rfl) q281 _ (Tropic.spot_intro q167 q285 15 q281 43 rfl rfl) (@Eq.refl (NSA.Obj.El q2) q281) (@Tropic.Step.cmp_link q167 q185 q28 q281 q1055 q297))) 2 :);
     have q1063 := (Tropic.Mag.plus _ _ _ _ q1062 _ (@Tropic.Mag.times q167 q285 q322 _ (@Tropic.Mag.weak q167 q285 q322 q185 q28 _ (Tropic.spot_intro q167 q285 5 q28 43 rfl rfl) q281 _
     (Tropic.spot_intro q167 q285 15 q281 43 rfl rfl) q1055 q297 q341) 2) :); have q1070 := (Tropic.Mag.plus _ _ _ _ q1062 _ (@Tropic.Mag.plus q167 q285 q322 _ q342 _ (@Tropic.Mag.times q167 q285 q322 _
     (@Tropic.Mag.weak q167 q285 q322 q185 q270 _ (Tropic.spot_intro q167 q285 7 q270 43 rfl rfl) q5 _ (Tropic.spot_intro q167 q285 10 q5 43 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q1054) q319 q341) 2)) :); have q1087 := (fun
     (q1056 : Tropic.Cmp q167 q185 q274 q269) => have q1060 := (Tropic.Mag.strong _ _ q322 _ _ _ (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 0 q171 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
     (@Sigma.stable I qi5 v w _ _ _ (Seating.size h) mv mw (@point_near I v mv) (@point_near I w mw))) (Tropic.Step.cmp_link _ _ _ _ q1056 q1059) :); have q1061 := (Tropic.Mag.plus _ _ _ _ q324 _ (Tropic.Mag.plus _ _ _ _ q326 _ q1060) :);
     have q1068 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q1067 2) _ q1060 :); have q1069 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q167 q285 q322 _ (@Tropic.Mag.ofMul q167 q285 q270 _
     (Tropic.spot_intro q167 q285 7 q270 43 rfl rfl) q270 _ (Tropic.spot_intro q167 q285 7 q270 43 rfl rfl) q275 _ (Tropic.spot_intro q167 q285 8 q275 43 rfl rfl) (Tropic.Op.powTwo q167 q270) (@Tropic.Step.cmp_link q167 q185 q25 q275 q306
     (Tropic.Step.cmp_link _ _ _ _ q295 q297)))) _ q1068 :); have q1075 := (fun (q1065 : Tropic.Promo q167 true q7 q25) => have q1071 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q167 q285 q322 _
     (@Tropic.Mag.weak q167 q285 q322 q185 q28 _ (Tropic.spot_intro q167 q285 5 q28 43 rfl rfl) q281 _ (Tropic.spot_intro q167 q285 15 q281 43 rfl rfl) q1055 q297 q341) 2) _ (@Tropic.Mag.plus q167 q285 q322 _
     (@Tropic.Mag.weak q167 q285 q322 q185 q7 _ (Tropic.spot_intro q167 q285 4 q7 43 rfl rfl) q25 _ (Tropic.spot_intro q167 q285 9 q25 43 rfl rfl) (@Tropic.Step.promo_cmp q167 q7 q25 _ q1065) q320 q341) _ (@Tropic.Mag.times q167 q285 q322 _
     (@Tropic.Mag.weak q167 q285 q322 q185 q274 _ (Tropic.spot_intro q167 q285 6 q274 43 rfl rfl) q269 _ (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl) q1056 q1059 q341) 2)) :); have q1072 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q336 _ q1069) _ (Tropic.Mag.plus _ _ _ _ q1070 _ q1071) :); have q1073 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 0 q171 43 rfl rfl)
     (@Iff.mp _ _ (@Iff.refl _) (@Sigma.stable I qi5 v w _ _ _ (Seating.size h) mv mw (@point_near I v mv) (@point_near I w mw))) (Tropic.Step.cmp_link _ _ _ _ q1056 q1059) _ q1072 (@Tropic.checked q167 q285 _ 43 rfl
     (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q289 q1073) :) :); have q1076 := (Tropic.X.D.lack q167 q7 true q25 q352 (Tropic.X.NF.atom q167 q25) q1075 :); have q1080 := (fun
     (q1064 : ¬Tropic.Promo q167 false q7 q28) => have q1077 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q1076 q354) (@Tropic.X.D.lack q167 q7 _ q28 _ q363 q1064) q367 :); have q1078 := (Tropic.Step.sign_zero _ _ q332
     (Tropic.X.D.doneNeg _ _ _ _ _ q1077 q358 q360) :); (Tropic.Step.prod_nz q167 q6 q6 q7 (Tropic.Op.powTwo q167 q6) (Tropic.Step.cmp_link _ _ _ _ q309 q319) (Tropic.Step.cmp_link _ _ _ _ q309 q319) q1078 :) :);
     have q1081 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q1080) :); have q1082 := (Tropic.Mag.weak _ _ _ q185 _ _ (Tropic.spot_intro q167 q285 4 q7 43 rfl rfl) _ _
     (Tropic.spot_intro q167 q285 5 q28 43 rfl rfl) q1081 q320 q341 :); have q1083 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q167 q285 q322 _ (@Tropic.Mag.weak q167 q285 q322 q185 q274 _
     (Tropic.spot_intro q167 q285 6 q274 43 rfl rfl) q269 _ (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl) q1056 q1059 q341) 2) _ q1082 :); have q1084 := (Tropic.Mag.plus _ _ _ _ q1061 _ (Tropic.Mag.plus _ _ _ _ q1063 _ q1083) :);
     have q1085 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 0 q171 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Sigma.stable I qi5 v w _ _ _ (Seating.size h) mv mw
     (@point_near I v mv) (@point_near I w mw))) (Tropic.Step.cmp_link _ _ _ _ q1056 q1059) _ q1084 (@Tropic.checked q167 q285 _ 43 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q289 q1085) :) :);
     have q1113 := (fun (q1090 : Tropic.Promo q167 true q274 q269) => have q1091 := (Tropic.Step.cmp_link _ q185 _ _ (Tropic.Step.promo_cmp _ _ _ _ q1090) q1059 :); have q1092 := (Tropic.Mag.strong _ _ q322 _ _ _
     (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 0 q171 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Sigma.stable I qi5 v w _ _ _ (Seating.size h) mv mw (@point_near I v mv) (@point_near I w mw))) q1091 :);
     have q1093 := (Tropic.Mag.plus _ _ _ _ q324 _ (Tropic.Mag.plus _ _ _ _ q326 _ q1092) :); have q1096 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q167 q285 q322 _ (@Tropic.Mag.ofMul q167 q285 q270 _
     (Tropic.spot_intro q167 q285 7 q270 43 rfl rfl) q270 _ (Tropic.spot_intro q167 q285 7 q270 43 rfl rfl) q275 _ (Tropic.spot_intro q167 q285 8 q275 43 rfl rfl) (Tropic.Op.powTwo q167 q270) (@Tropic.Step.cmp_link q167 q185 q25 q275 q306
     (Tropic.Step.cmp_link _ _ _ _ q295 q297)))) _ (@Tropic.Mag.plus q167 q285 q322 _ (Tropic.Mag.times _ _ _ _ q1067 2) _ q1092) :); have q1101 := (fun (q1095 : Tropic.Promo q167 true q7 q25) => have q1097 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.times q167 q285 q322 _ (@Tropic.Mag.weak q167 q285 q322 q185 q28 _ (Tropic.spot_intro q167 q285 5 q28 43 rfl rfl) q281 _ (Tropic.spot_intro q167 q285 15 q281 43 rfl rfl) q1055 q297 q341) 2) _
     (@Tropic.Mag.plus q167 q285 q322 _ (@Tropic.Mag.weak q167 q285 q322 q185 q7 _ (Tropic.spot_intro q167 q285 4 q7 43 rfl rfl) q25 _ (Tropic.spot_intro q167 q285 9 q25 43 rfl rfl) (@Tropic.Step.promo_cmp q167 q7 q25 _ q1095) q320 q341) _
     (@Tropic.Mag.times q167 q285 q322 _ (@Tropic.Mag.weak q167 q285 q322 q185 q274 _ (Tropic.spot_intro q167 q285 6 q274 43 rfl rfl) q269 _ (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q1090) q1059 q341) 2)) :); have q1098 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q336 _ q1096) _ (Tropic.Mag.plus _ _ _ _ q1070 _ q1097) :); have q1099 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 0 q171 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Sigma.stable I qi5 v w _ _ _ (Seating.size h) mv mw (@point_near I v mv)
     (@point_near I w mw))) q1091 _ q1098 (@Tropic.checked q167 q285 _ 43 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q289 q1099) :) :); have q1102 := (Tropic.X.D.lack q167 q7 true q25 q352
     (Tropic.X.NF.atom q167 q25) q1101 :); have q1106 := (fun (q1094 : ¬Tropic.Promo q167 false q7 q28) => have q1103 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q1102 q354)
     (@Tropic.X.D.lack q167 q7 _ q28 _ q363 q1094) q367 :); have q1104 := (Tropic.Step.sign_zero _ _ q332 (Tropic.X.D.doneNeg _ _ _ _ _ q1103 q358 q360) :); (Tropic.Step.prod_nz q167 q6 q6 q7 (Tropic.Op.powTwo q167 q6)
     (Tropic.Step.cmp_link _ _ _ _ q309 q319) (Tropic.Step.cmp_link _ _ _ _ q309 q319) q1104 :) :); have q1107 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q1106) :); have q1108 := (Tropic.Mag.weak _ _ _ q185 _ _
     (Tropic.spot_intro q167 q285 4 q7 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 5 q28 43 rfl rfl) q1107 q320 q341 :); have q1109 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q167 q285 q322 _
     (@Tropic.Mag.weak q167 q285 q322 q185 q274 _ (Tropic.spot_intro q167 q285 6 q274 43 rfl rfl) q269 _ (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q1090) q1059 q341) 2) _ q1108 :);
     have q1110 := (Tropic.Mag.plus _ _ _ _ q1093 _ (Tropic.Mag.plus _ _ _ _ q1063 _ q1109) :); have q1111 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl) _ _
     (Tropic.spot_intro q167 q285 0 q171 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Sigma.stable I qi5 v w _ _ _ (Seating.size h) mv mw (@point_near I v mv) (@point_near I w mw))) q1091 _ q1110 (@Tropic.checked q167 q285 _ 43 rfl
     (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q289 q1111) :) :); have q1114 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q412 q1113) q423 :); have q1120 := (fun
     (q1089 : ¬Tropic.Cmp q167 q185 q274 q280) => have q1115 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q457 q1089) q468 :); have q1116 := (Tropic.X.D.plus _ _ _ _ _ _ q1115
     (Tropic.X.D.plus _ _ _ _ _ _ q494 q514 q519) q525 :); have q1117 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q1114 q441 q448) q1116 q536 :); have q1118 := (Tropic.Step.prod_sign q167 q270 q274 q283 (@Eq.refl
     (NSA.Obj.El q2) q283) false true (And.left (htail_bounds q268 a)) (Tropic.X.D.doneNeg _ _ _ _ _ q1117 q542 q544) :); (Tropic.Step.prod_nz q167 q270 q274 q283 (@Eq.refl (NSA.Obj.El q2) q283) q319 q1059
     (Tropic.Step.sign_zero _ _ q381 q1118) :) :); have q1121 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1120) q1059 :); have q1122 := (Tropic.Step.of_zero _ q557 true (Tropic.Op.maxComp q167 q269 q549 q1121) :);
     have q1123 := (Tropic.X.D.good q167 true q280 true q557 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q453 q409) q413) q555 q1122 :); have q1127 := (fun
     (q1088 : ¬Tropic.Promo q167 false q280 q269) => have q1124 := (Tropic.X.D.plus _ _ _ _ _ _ (@Tropic.X.D.scale q167 _ q280 _ 2 0 q414 _ (@Tropic.X.D.lack q167 q280 _ q269 q414 q412 q1088) q568)
     (Tropic.X.D.negate _ _ _ _ _ q1123 q563) q575 :); have q1125 := (Tropic.Step.sign_zero _ q280 (Tropic.Op.maxX q167 q269 q549) (Tropic.X.D.doneNeg _ _ _ _ _ q1124 q457 q578) :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q1120) q1059 q1125 :) :); have q1128 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q1127) :); have q1129 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl) _ _
     (Tropic.spot_intro q167 q285 6 q274 43 rfl rfl) q1087 (Tropic.Step.cmp_link _ q185 _ _ q1128 q1121) _ (@Tropic.Mag.plus q167 q285 q185 _ (@Tropic.Mag.weak q167 q285 q185 q185 q280 _
     (Tropic.spot_intro q167 q285 14 q280 43 rfl rfl) q269 _ (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl) q1128 q1121 (Tropic.Mag.rootMark q167 q185)) _ (@Tropic.Mag.weak q167 q285 q185 q185 q274 _
     (Tropic.spot_intro q167 q285 6 q274 43 rfl rfl) q280 _ (Tropic.spot_intro q167 q285 14 q280 43 rfl rfl) (Classical.byContradiction q1120) q1059 (Tropic.Mag.rootMark q167 q185))) q586 :); (Tropic.Mag.finish _ _ q1129 :) :);
     have q1211 := (fun (q1133 : Tropic.Cmp q167 q185 q28 q277) => have q1137 := (fun (q1135 : Tropic.Good q167 false false q276) => Tropic.Step.cmp_link _ _ _ _ q1133 q297 (Tropic.Step.prod_right _ q6 _ q277 rfl q1135) :);
     have q1145 := (Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q167 q285 q322 _ (@Tropic.Mag.ofMul q167 q285 q6 _ (Tropic.spot_intro q167 q285 3 q6 43 rfl rfl) q276 _ (Tropic.spot_intro q167 q285 11 q276 43 rfl rfl) q277 _
     (Tropic.spot_intro q167 q285 12 q277 43 rfl rfl) rfl (@Tropic.Step.cmp_link q167 q185 q28 q277 q1133 q297))) 2 :); have q1146 := (Tropic.Mag.plus _ _ _ _ q1145 _ (@Tropic.Mag.plus q167 q285 q322 _ q342 _
     (@Tropic.Mag.times q167 q285 q322 _ (@Tropic.Mag.weak q167 q285 q322 q185 q270 _ (Tropic.spot_intro q167 q285 7 q270 43 rfl rfl) q5 _ (Tropic.spot_intro q167 q285 10 q5 43 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q1054) q319 q341) 2)) :); have q1154 := (Tropic.Step.prod_right _ q6 q274 q281 rfl (Tropic.Op.maxComp q167 q271 q273 q1137) :); have q1155 := (Tropic.X.D.good _ _ q7 _ _ _ q676
     (Tropic.Step.of_zero _ _ true q1154) :); have q1156 := (Tropic.Step.prod_right _ q270 q274 q283 rfl (Tropic.Op.maxComp q167 q271 q273 q1137) :); have q1157 := (Tropic.X.D.good _ _ q7 _ _ _ q718 (Tropic.Step.of_zero _ _ true q1156) :);
     have q1158 := (Tropic.X.D.plus _ _ _ _ _ _ q711 (Tropic.X.D.scale _ _ _ _ _ _ _ _ q1157 q726) q732 :); have q1159 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q1155 q685) q1158 q740 :); have q1168 := (fun
     (q1138 : Tropic.Promo q167 true q276 q269) => have q1141 := (Tropic.Step.cmp_link _ q185 _ _ (Tropic.Step.promo_cmp _ _ _ _ q1138) q1137 :); have q1142 := (Tropic.Mag.strong _ _ q322 _ _ _
     (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 0 q171 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Sigma.stable I qi5 v w _ _ _ (Seating.size h) mv mw (@point_near I v mv) (@point_near I w mw))) q1141 :);
     have q1143 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q1067 2) _ q1142 :); have q1144 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q167 q285 q322 _ (@Tropic.Mag.ofMul q167 q285 q270 _
     (Tropic.spot_intro q167 q285 7 q270 43 rfl rfl) q270 _ (Tropic.spot_intro q167 q285 7 q270 43 rfl rfl) q275 _ (Tropic.spot_intro q167 q285 8 q275 43 rfl rfl) (Tropic.Op.powTwo q167 q270) (@Tropic.Step.cmp_link q167 q185 q25 q275 q306
     (Tropic.Step.cmp_link _ _ _ _ q295 q297)))) _ q1143 :); have q1151 := (fun (q1140 : Tropic.Promo q167 true q7 q25) => have q1147 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q167 q285 q322 _
     (@Tropic.Mag.weak q167 q285 q322 q185 q28 _ (Tropic.spot_intro q167 q285 5 q28 43 rfl rfl) q277 _ (Tropic.spot_intro q167 q285 12 q277 43 rfl rfl) q1133 q297 q341) 2) _ (@Tropic.Mag.plus q167 q285 q322 _
     (@Tropic.Mag.times q167 q285 q322 _ (@Tropic.Mag.weak q167 q285 q322 q185 q276 _ (Tropic.spot_intro q167 q285 11 q276 43 rfl rfl) q269 _ (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q1138) q1137 q341) 2) _ (@Tropic.Mag.weak q167 q285 q322 q185 q7 _ (Tropic.spot_intro q167 q285 4 q7 43 rfl rfl) q25 _ (Tropic.spot_intro q167 q285 9 q25 43 rfl rfl)
     (@Tropic.Step.promo_cmp q167 q7 q25 _ q1140) q320 q341)) :); have q1148 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q336 _ q1144) _ (Tropic.Mag.plus _ _ _ _ q1146 _ q1147) :); have q1149 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 0 q171 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Sigma.stable I qi5 v w _ _ _ (Seating.size h) mv mw (@point_near I v mv)
     (@point_near I w mw))) q1141 _ q1148 (@Tropic.checked q167 q285 _ 43 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q289 q1149) :) :); have q1152 := (Tropic.X.D.lack q167 q7 true q25 q352
     (Tropic.X.NF.atom q167 q25) q1151 :); have q1162 := (fun (q1139 : ¬Tropic.Promo q167 false q7 q278) => have q1153 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q1152 q354) (@Tropic.X.D.plus q167 _ q7 q599 _ _
     (@Tropic.X.D.lack q167 q7 _ q278 q599 q597 q1139) q654 q662) q667 :); have q1160 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q1153 q1159 q748) q358 q360 :); (Tropic.Step.prod_nz q167 q6 q6 q7
     (Tropic.Op.powTwo q167 q6) (Tropic.Step.cmp_link _ _ _ _ q309 q319) (Tropic.Step.cmp_link _ _ _ _ q309 q319) (Tropic.Step.sign_zero _ _ q332 q1160) :) :); have q1163 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q1162) :); have q1164 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q167 q285 q322 _ q1145 _ (@Tropic.Mag.times q167 q285 q322 _ (@Tropic.Mag.weak q167 q285 q322 q185 q28 _
     (Tropic.spot_intro q167 q285 5 q28 43 rfl rfl) q277 _ (Tropic.spot_intro q167 q285 12 q277 43 rfl rfl) q1133 q297 q341) 2)) _ (@Tropic.Mag.plus q167 q285 q322 _ (@Tropic.Mag.times q167 q285 q322 _
     (@Tropic.Mag.weak q167 q285 q322 q185 q276 _ (Tropic.spot_intro q167 q285 11 q276 43 rfl rfl) q269 _ (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q1138) q1137 q341) 2) _
     (@Tropic.Mag.weak q167 q285 q322 q185 q7 _ (Tropic.spot_intro q167 q285 4 q7 43 rfl rfl) q278 _ (Tropic.spot_intro q167 q285 13 q278 43 rfl rfl) q1163 q320 q341)) :); have q1165 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q167 q285 q322 _ q324 _ (@Tropic.Mag.plus q167 q285 q322 _ (@Tropic.Mag.times q167 q285 q322 _ q326 2) _ (@Tropic.Mag.times q167 q285 q322 _ q1142 2))) _ q1164 :); have q1166 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q167 q285 13 q278 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 0 q171 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@clt G qi1 κ C Ω qi2 qi3 qi4 V pos d f _ _ _ q268 a l free (@Seating.walk I qi5 e h f v w mv mw) ma _))
     (Tropic.Step.cmp_link _ q185 _ _ q1163 q320) _ q1165 (@Tropic.checked q167 q285 _ 43 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q289 q1166) :) :); have q1169 := (Tropic.X.D.scale _ _ _ _ _ _ _ _
     (Tropic.X.D.lack _ _ _ _ _ q412 q1168) q423 :); have q1192 := (fun (q1171 : Tropic.Cmp q167 q185 q276 q269) => have q1174 := (Tropic.Mag.strong _ _ q322 _ _ _ (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl) _ _
     (Tropic.spot_intro q167 q285 0 q171 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Sigma.stable I qi5 v w _ _ _ (Seating.size h) mv mw (@point_near I v mv) (@point_near I w mw))) (Tropic.Step.cmp_link _ _ _ _ q1171 q1137) :);
     have q1175 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q1067 2) _ q1174 :); have q1176 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q167 q285 q322 _ (@Tropic.Mag.ofMul q167 q285 q270 _
     (Tropic.spot_intro q167 q285 7 q270 43 rfl rfl) q270 _ (Tropic.spot_intro q167 q285 7 q270 43 rfl rfl) q275 _ (Tropic.spot_intro q167 q285 8 q275 43 rfl rfl) (Tropic.Op.powTwo q167 q270) (@Tropic.Step.cmp_link q167 q185 q25 q275 q306
     (Tropic.Step.cmp_link _ _ _ _ q295 q297)))) _ q1175 :); have q1181 := (fun (q1173 : Tropic.Promo q167 true q7 q25) => have q1177 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q167 q285 q322 _
     (@Tropic.Mag.weak q167 q285 q322 q185 q28 _ (Tropic.spot_intro q167 q285 5 q28 43 rfl rfl) q277 _ (Tropic.spot_intro q167 q285 12 q277 43 rfl rfl) q1133 q297 q341) 2) _ (@Tropic.Mag.plus q167 q285 q322 _
     (@Tropic.Mag.times q167 q285 q322 _ (@Tropic.Mag.weak q167 q285 q322 q185 q276 _ (Tropic.spot_intro q167 q285 11 q276 43 rfl rfl) q269 _ (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl) q1171 q1137 q341) 2) _
     (@Tropic.Mag.weak q167 q285 q322 q185 q7 _ (Tropic.spot_intro q167 q285 4 q7 43 rfl rfl) q25 _ (Tropic.spot_intro q167 q285 9 q25 43 rfl rfl) (@Tropic.Step.promo_cmp q167 q7 q25 _ q1173) q320 q341)) :);
     have q1178 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q336 _ q1176) _ (Tropic.Mag.plus _ _ _ _ q1146 _ q1177) :); have q1179 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl) _ _
     (Tropic.spot_intro q167 q285 0 q171 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Sigma.stable I qi5 v w _ _ _ (Seating.size h) mv mw (@point_near I v mv) (@point_near I w mw))) (Tropic.Step.cmp_link _ _ _ _ q1171 q1137) _ q1178
     (@Tropic.checked q167 q285 _ 43 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q289 q1179) :) :); have q1182 := (Tropic.X.D.lack q167 q7 true q25 q352 (Tropic.X.NF.atom q167 q25) q1181 :);
     have q1186 := (fun (q1172 : ¬Tropic.Promo q167 false q7 q278) => have q1183 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q1182 q354) (@Tropic.X.D.plus q167 _ q7 q599 _ _
     (@Tropic.X.D.lack q167 q7 _ q278 q599 q597 q1172) q654 q662) q667 :); have q1184 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q1183 q1159 q748) q358 q360 :); (Tropic.Step.prod_nz q167 q6 q6 q7
     (Tropic.Op.powTwo q167 q6) (Tropic.Step.cmp_link _ _ _ _ q309 q319) (Tropic.Step.cmp_link _ _ _ _ q309 q319) (Tropic.Step.sign_zero _ _ q332 q1184) :) :); have q1187 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q1186) :); have q1188 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q167 q285 q322 _ q1145 _ (@Tropic.Mag.times q167 q285 q322 _ (@Tropic.Mag.weak q167 q285 q322 q185 q28 _
     (Tropic.spot_intro q167 q285 5 q28 43 rfl rfl) q277 _ (Tropic.spot_intro q167 q285 12 q277 43 rfl rfl) q1133 q297 q341) 2)) _ (@Tropic.Mag.plus q167 q285 q322 _ (@Tropic.Mag.times q167 q285 q322 _
     (@Tropic.Mag.weak q167 q285 q322 q185 q276 _ (Tropic.spot_intro q167 q285 11 q276 43 rfl rfl) q269 _ (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl) q1171 q1137 q341) 2) _ (@Tropic.Mag.weak q167 q285 q322 q185 q7 _
     (Tropic.spot_intro q167 q285 4 q7 43 rfl rfl) q278 _ (Tropic.spot_intro q167 q285 13 q278 43 rfl rfl) q1187 q320 q341)) :); have q1189 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q167 q285 q322 _ q324 _
     (@Tropic.Mag.plus q167 q285 q322 _ (@Tropic.Mag.times q167 q285 q322 _ q326 2) _ (@Tropic.Mag.times q167 q285 q322 _ q1174 2))) _ q1188 :); have q1190 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q167 q285 13 q278 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 0 q171 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@clt G qi1 κ C Ω qi2 qi3 qi4 V pos d f _ _ _ q268 a l free (@Seating.walk I qi5 e h f v w mv mw) ma _))
     (Tropic.Step.cmp_link _ q185 _ _ q1187 q320) _ q1189 (@Tropic.checked q167 q285 _ 43 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q289 q1190) :) :); have q1202 := (fun
     (q1170 : Tropic.Cmp q167 q185 q276 q280) => have q1194 := (Tropic.Op.maxComp q167 q269 q549 (Tropic.Step.cmp_link _ _ _ _ q1170 q1137) :); have q1195 := (Tropic.X.D.good q167 true q280 true q557 (@Cash.Proof.node (NSA.Obj.El q2)
     (Tropic.X.NF.setup q167) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q453 q409) q413) q555 (Tropic.Step.of_zero _ q557 true q1194) :); have q1198 := (fun (q1193 : ¬Tropic.Promo q167 false q280 q269) =>
     have q1196 := (Tropic.X.D.plus _ _ _ _ _ _ (@Tropic.X.D.scale q167 _ q280 _ 2 0 q414 _ (@Tropic.X.D.lack q167 q280 _ q269 q414 q412 q1193) q568) (Tropic.X.D.negate _ _ _ _ _ q1195 q563) q575 :);
     have q1197 := (Tropic.Step.sign_zero _ q280 (Tropic.Op.maxX q167 q269 q549) (Tropic.X.D.doneNeg _ _ _ _ _ q1196 q457 q578) :); (Tropic.Step.cmp_link _ _ _ _ q1170 q1137 q1197 :) :); have q1199 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q1198) :); have q1200 := (Tropic.Step.cmp_link _ q185 _ _ q1199 (Tropic.Step.cmp_link _ _ _ _ q1170 q1137) :); have q1201 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 11 q276 43 rfl rfl) q1192 q1200 _ (@Tropic.Mag.plus q167 q285 q185 _ (@Tropic.Mag.weak q167 q285 q185 q185 q276 _
     (Tropic.spot_intro q167 q285 11 q276 43 rfl rfl) q280 _ (Tropic.spot_intro q167 q285 14 q280 43 rfl rfl) q1170 q1137 (Tropic.Mag.rootMark q167 q185)) _ (@Tropic.Mag.weak q167 q285 q185 q185 q280 _
     (Tropic.spot_intro q167 q285 14 q280 43 rfl rfl) q269 _ (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl) q1199 (Tropic.Step.cmp_link _ _ _ _ q1170 q1137) (Tropic.Mag.rootMark q167 q185))) (@Tropic.checked q167 q285 _ 43 rfl
     (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q1201 :) :); have q1203 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q457 q1202) q468 :); have q1209 := (fun (q1134 : ¬Tropic.Cmp q167 q185 q276 q473) =>
     have q1204 := (Tropic.X.D.scale q167 true q276 true 2 0 q481 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (⟨0, 2, 0⟩) q480) (Tropic.X.D.small _ true _ true _ _ q485 q1134) q493 :);
     have q1205 := (Tropic.X.D.plus _ _ _ _ _ _ q1203 (Tropic.X.D.plus _ _ _ _ _ _ q1204 q803 q519) q525 :); have q1206 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q1169 q761 q767) q1205 q810 :);
     have q1207 := (Tropic.Step.prod_sign q167 q270 q276 q282 (@Eq.refl (NSA.Obj.El q2) q282) false true (And.left (htail_bounds q268 a)) (Tropic.X.D.doneNeg _ _ _ _ _ q1206 q440 q812) :); (Tropic.Step.prod_nz q167 q270 q276 q282 (@Eq.refl
     (NSA.Obj.El q2) q282) q319 q1137 (Tropic.Step.sign_zero _ _ q621 q1207) :) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1209) q1137 (Classical.byContradiction q490) :) :);
     have q1212 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q615 q1211) q653 :); have q1221 := (fun (q1213 : Tropic.Cmp q167 q185 q28 q282) => have q1216 := (fun (q1214 : Tropic.Good q167 false false q276) =>
     Tropic.Step.cmp_link _ _ _ _ q1213 q297 (Tropic.Step.prod_right _ q270 _ q282 rfl q1214) :); have q1217 := (Tropic.Step.prod_nz _ q6 _ q277 rfl (Tropic.Step.cmp_link _ _ _ _ q309 q319) q1216 :); have q1218 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q167 q285 q185 _ (@Tropic.Mag.negUnit q167 q285 _ (@Tropic.Mag.ofMul q167 q285 q6 _ (Tropic.spot_intro q167 q285 3 q6 43 rfl rfl) q276 _ (Tropic.spot_intro q167 q285 11 q276 43 rfl rfl) q277 _
     (Tropic.spot_intro q167 q285 12 q277 43 rfl rfl) rfl q1217))) _ (@Tropic.Mag.ofUnit q167 q285 q185 _ (@Tropic.Mag.ofMul q167 q285 q270 _ (Tropic.spot_intro q167 q285 7 q270 43 rfl rfl) q276 _
     (Tropic.spot_intro q167 q285 11 q276 43 rfl rfl) q282 _ (@Tropic.spot_intro q167 q285 16 q282 43 (@Eq.refl (NSA.Obj.El q2) q282) rfl) (@Eq.refl (NSA.Obj.El q2) q282) (@Tropic.Step.cmp_link q167 q185 q28 q282 q1213 q297))) :);
     have q1219 := (Tropic.Mag.plus _ _ _ _ q1218 _ (@Tropic.Mag.plus q167 q285 q185 _ (@Tropic.Mag.weak q167 q285 q185 q185 q270 _ (Tropic.spot_intro q167 q285 7 q270 43 rfl rfl) q6 _ (Tropic.spot_intro q167 q285 3 q6 43 rfl rfl) q309 q319
     (Tropic.Mag.rootMark q167 q185)) _ (@Tropic.Mag.weak q167 q285 q185 q185 q28 _ (Tropic.spot_intro q167 q285 5 q28 43 rfl rfl) q282 _ (@Tropic.spot_intro q167 q285 16 q282 43 (@Eq.refl (NSA.Obj.El q2) q282) rfl) q1213 q297
     (Tropic.Mag.rootMark q167 q185))) :); have q1220 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q167 q285 12 q277 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 5 q28 43 rfl rfl) q1211 q1217 _ q1219
     (@Tropic.checked q167 q285 _ 43 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q1220 :) :); have q1222 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q698 q1221) q710 :);
     have q1224 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q676 q1130) q685 :); have q1228 := (fun (q1132 : ¬Tropic.Cmp q167 q185 q28 q283) => have q1223 := (Tropic.X.D.scale _ _ _ _ _ _ _ _
     (Tropic.X.D.small _ false _ true _ _ q718 q1132) q726 :); have q1225 := (Tropic.X.D.plus _ _ _ _ _ _ q1224 (Tropic.X.D.plus _ _ _ _ _ _ q1222 q1223 q732) q740 :); have q1226 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.plus _ _ _ _ _ _ q600 q1212 q662) q1225 q836 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q294) q267 (Tropic.X.D.donePos _ _ _ _ q1226 q363) :) :); have q1230 := (fun
     (q1131 : Tropic.Good q167 false false q274) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1228) q297 (Tropic.Step.prod_right _ q270 _ q283 rfl q1131) :); have q1231 := (Tropic.Step.prod_nz _ q6 _ q281 rfl
     (Tropic.Step.cmp_link _ _ _ _ q309 q319) q1230 :); have q1232 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q167 q285 q185 _ (@Tropic.Mag.negUnit q167 q285 _ (@Tropic.Mag.ofMul q167 q285 q6 _
     (Tropic.spot_intro q167 q285 3 q6 43 rfl rfl) q274 _ (Tropic.spot_intro q167 q285 6 q274 43 rfl rfl) q281 _ (Tropic.spot_intro q167 q285 15 q281 43 rfl rfl) (@Eq.refl (NSA.Obj.El q2) q281) q1231))) _
     (@Tropic.Mag.ofUnit q167 q285 q185 _ (@Tropic.Mag.ofMul q167 q285 q270 _ (Tropic.spot_intro q167 q285 7 q270 43 rfl rfl) q274 _ (Tropic.spot_intro q167 q285 6 q274 43 rfl rfl) q283 _ (@Tropic.spot_intro q167 q285 17 q283 43 (@Eq.refl
     (NSA.Obj.El q2) q283) rfl) (@Eq.refl (NSA.Obj.El q2) q283) (@Tropic.Step.cmp_link q167 q185 q28 q283 (Classical.byContradiction q1228) q297))) :); have q1233 := (Tropic.Mag.plus _ _ _ _ q1232 _ (@Tropic.Mag.plus q167 q285 q185 _
     (@Tropic.Mag.weak q167 q285 q185 q185 q270 _ (Tropic.spot_intro q167 q285 7 q270 43 rfl rfl) q6 _ (Tropic.spot_intro q167 q285 3 q6 43 rfl rfl) q309 q319 (Tropic.Mag.rootMark q167 q185)) _ (@Tropic.Mag.weak q167 q285 q185 q185 q28 _
     (Tropic.spot_intro q167 q285 5 q28 43 rfl rfl) q283 _ (@Tropic.spot_intro q167 q285 17 q283 43 (@Eq.refl (NSA.Obj.El q2) q283) rfl) (Classical.byContradiction q1228) q297 (Tropic.Mag.rootMark q167 q185))) :);
     have q1234 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q167 q285 15 q281 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 5 q28 43 rfl rfl) q1130 q1231 _ q1233 (@Tropic.checked q167 q285 _ 43 rfl (@Eq.refl Bool true)) :);
     (Tropic.Mag.finish _ _ q1234 :) :); have q1236 := (Tropic.X.D.lack q167 q270 true q5 q409 (Tropic.X.NF.atom q167 q5) q1235 :); have q1249 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q412 q1244)
     (Tropic.X.D.negate _ _ _ _ _ q988 q989) q1248 :); have q1252 := (Tropic.X.D.plus q167 true q270 q561 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q409 q1246) q1246 (Tropic.X.D.negate _ _ _ _ _ q1236 q552) q1249 q1251 :);
     have q1295 := (fun (q1053 : ¬Tropic.Cmp q167 q185 q270 (Tropic.Op.sub q167 q1051 q268)) => have q1260 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q1257 q1053) q1259 :);
     have q1286 := (Tropic.X.D.plus _ _ _ _ _ _ q1049 (Tropic.X.D.plus _ _ _ _ _ _ q1260 q1272 q1278) q1285 :); have q1290 := (Tropic.X.D.plus q167 true q270 q1246 (@Cash.Proof.node (NSA.Obj.El q2)
     (Tropic.X.NF.setup q167) q476 q1282) q434 q1252 q1286 q1289 :); have q1291 := (Tropic.X.D.doneNeg _ _ _ _ _ q1290 (Tropic.X.NF.atom q167 q270) q424 :); have q1292 := (Tropic.Step.sign_zero q167 q270 (And.left
     (htail_bounds q268 a)) q1291 :); have q1293 := (Tropic.Step.prod_left q167 q270 q270 q275 (Tropic.Op.powTwo q167 q270) q1292 :); (Tropic.Step.cmp_link _ _ _ _ q306 (Tropic.Step.cmp_link _ _ _ _ q295 q297) q1293 :) :);
     have q1296 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1295) q319 :); have q1298 := (fun (q1050 : Tropic.Cmp q167 q185 q270 (Tropic.Op.sub q167 q1051 q1052)) => Tropic.Step.cmp_link _ _ _ _ q1050 q319
     (Tropic.Op.maxComp q167 q268 q1052 q1296) :); have q1303 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q1301 q1298) q1302 :); have q1316 := (Tropic.X.D.plus _ _ _ _ _ _ q1049
     (Tropic.X.D.plus _ _ _ _ _ _ q1303 q1272 q1309) q1315 :); have q1319 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q998 q1316 q1318) (Tropic.X.NF.atom q167 q270) q424 :); have q1320 := (Tropic.Step.sign_zero q167 q270
     (@And.left _ _ (@htail_bounds q268 a)) q1319 :); have q1321 := (Tropic.Step.prod_left q167 q270 q270 q275 (Tropic.Op.powTwo q167 q270) q1320 :); (Tropic.Step.cmp_link _ _ _ _ q306 (Tropic.Step.cmp_link _ _ _ _ q295 q297) q1321 :) :);
     have q1324 := (Tropic.X.D.small q167 true q270 true q6 q426 (Tropic.X.NF.atom q167 q6) q1323 :); have q1338 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q1324 q538)
     (Tropic.X.D.plus _ _ _ _ _ _ q859 q1325 q1331) q1337 :); have q1364 := (fun (q308 : ¬Tropic.Cmp q167 q185 q270 q280) => have q1350 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q457 q308) q1349 :);
     have q1356 := (Tropic.X.D.plus _ _ _ _ _ _ q1350 (Tropic.X.D.plus _ _ _ _ _ _ q1343 q1342 q1347) q1355 :); have q1360 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q1338 q1356 q1359)
     (Tropic.X.NF.atom q167 q270) q424 :); have q1361 := (Tropic.Step.sign_zero q167 q270 (@And.left _ _ (@htail_bounds q268 a)) q1360 :); have q1362 := (Tropic.Step.prod_left q167 q270 q270 q275 (Tropic.Op.powTwo q167 q270) q1361 :);
     (Tropic.Step.cmp_link _ _ _ _ q306 (Tropic.Step.cmp_link _ _ _ _ q295 q297) q1362 :) :); have q1365 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1364) q319 :); have q1366 := (Tropic.Step.of_zero _ q557 true
     (Tropic.Op.maxComp q167 q269 q549 q1365) :); have q1367 := (Tropic.X.D.good q167 true q280 true q557 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) (@Cash.Proof.node (NSA.Obj.El q2)
     (Tropic.X.NF.setup q167) q453 q409) q413) q555 q1366 :); have q1371 := (fun (q307 : ¬Tropic.Promo q167 false q280 q269) => have q1368 := (Tropic.X.D.plus _ _ _ _ _ _ (@Tropic.X.D.scale q167 _ q280 _ 2 0 q414 _
     (@Tropic.X.D.lack q167 q280 _ q269 q414 q412 q307) q568) (Tropic.X.D.negate _ _ _ _ _ q1367 q563) q575 :); have q1369 := (Tropic.Step.sign_zero _ q280 (Tropic.Op.maxX q167 q269 q549) (Tropic.X.D.doneNeg _ _ _ _ _ q1368 q457 q578) :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1364) q319 q1369 :) :); have q1372 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q1371) :); have q1373 := (Tropic.Mag.strong _ _ q322 _ _ _
     (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 0 q171 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Sigma.stable I qi5 v w _ _ _ (Seating.size h) mv mw (@point_near I v mv) (@point_near I w mw)))
     (Tropic.Step.cmp_link _ q185 _ _ q1372 q1365) :); have q1374 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q167 q285 q322 _ (@Tropic.Mag.ofMul q167 q285 q270 _ (Tropic.spot_intro q167 q285 7 q270 43 rfl rfl) q270 _
     (Tropic.spot_intro q167 q285 7 q270 43 rfl rfl) q275 _ (Tropic.spot_intro q167 q285 8 q275 43 rfl rfl) (Tropic.Op.powTwo q167 q270) (@Tropic.Step.cmp_link q167 q185 q25 q275 q306 (Tropic.Step.cmp_link _ _ _ _ q295 q297)))) _ q1373 :);
     have q1375 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q167 q285 q322 _ q335 _ q326) _ q1374 :); have q1409 := (fun (q1376 : ¬Tropic.Cmp q167 q185 q270 q276) => have q1389 := (Tropic.X.D.scale _ _ _ _ _ _ _ _
     (Tropic.X.D.small _ true _ true _ _ q440 q1376) q1388 :); have q1403 := (Tropic.X.D.plus q167 true q270 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q1385 q1386) (@Cash.Proof.node (NSA.Obj.El q2)
     (Tropic.X.NF.setup q167) q1394 q1386) q540 q1389 (Tropic.X.D.scale _ _ _ _ _ _ _ _ q1325 q1396) q1402 :); have q1404 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q1324 q538) q1403 q1332 :);
     have q1405 := (Tropic.X.D.doneNeg _ _ _ _ _ q1404 (Tropic.X.NF.atom q167 q270) q424 :); have q1406 := (Tropic.Step.sign_zero q167 q270 (And.left (htail_bounds q268 a)) q1405 :); have q1407 := (Tropic.Step.prod_left q167 q270 q270 q275
     (Tropic.Op.powTwo q167 q270) q1406 :); (Tropic.Step.cmp_link _ _ _ _ q306 (Tropic.Step.cmp_link _ _ _ _ q295 q297) q1407 :) :); have q1410 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q167 q285 7 q270 43 rfl rfl) _ _
     (Tropic.spot_intro q167 q285 11 q276 43 rfl rfl) (Classical.byContradiction q1409) q319 q341 :); have q1413 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1409) q319 :); have q1415 := (Tropic.Step.promo_sign _ _ _ _
     (Classical.byContradiction q1371) :); have q1417 := (fun (q1414 : Tropic.Promo q167 true q276 q269) => Tropic.Step.promo_sign _ _ _ _ q1414 (Tropic.Step.sign_cover _ _ q1415) :); have q1418 := (Tropic.X.D.scale _ _ _ _ _ _ _ _
     (Tropic.X.D.lack _ _ _ _ _ q412 q1417) q423 :); have q1421 := (fun (q1419 : Tropic.Cmp q167 q185 q276 q473) => Tropic.Step.cmp_link _ _ _ _ q1419 q1413 (Classical.byContradiction q490) :);
     have q1422 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q485 q1421) q493 :); have q1428 := (fun (q1412 : ¬Tropic.Cmp q167 q185 q276 q280) => have q1423 := (Tropic.X.D.scale _ _ _ _ _ _ _ _
     (Tropic.X.D.small _ true _ true _ _ q457 q1412) q468 :); have q1424 := (Tropic.X.D.plus _ _ _ _ _ _ q1423 (Tropic.X.D.plus _ _ _ _ _ _ q1422 q803 q519) q525 :); have q1425 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.plus _ _ _ _ _ _ q1418 q761 q767) q1424 q810 :); have q1426 := (Tropic.Step.prod_sign q167 q270 q276 q282 (@Eq.refl (NSA.Obj.El q2) q282) false true (And.left (htail_bounds q268 a))
     (Tropic.X.D.doneNeg _ _ _ _ _ q1425 q440 q812) :); (Tropic.Step.prod_nz q167 q270 q276 q282 (@Eq.refl (NSA.Obj.El q2) q282) q319 q1413 (Tropic.Step.sign_zero _ _ q621 q1426) :) :);
     have q1429 := (Tropic.Mag.weak q167 q285 q185 q185 q276 (Tropic.Pack.spot (Nat.pow 43 11)) (Tropic.spot_intro q167 q285 11 q276 43 rfl rfl) q280 (Tropic.Pack.spot (Nat.pow 43 14)) (Tropic.spot_intro q167 q285 14 q280 43 rfl rfl)
     (Classical.byContradiction q1428) q1413 (Tropic.Mag.rootMark q167 q185) :); have q1430 := (Tropic.Mag.weak _ _ _ q185 _ _ (Tropic.spot_intro q167 q285 14 q280 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl) q1372 q1365
     (Tropic.Mag.rootMark q167 q185) :); have q1432 := (fun (q1411 : ¬Tropic.Cmp q167 q185 q276 q269) => have q1431 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl) _ _
     (Tropic.spot_intro q167 q285 11 q276 43 rfl rfl) q1411 (Tropic.Step.cmp_link _ q185 _ _ q1372 q1365) _ (Tropic.Mag.plus _ _ _ _ q1429 _ q1430) (@Tropic.checked q167 q285 _ 43 rfl (@Eq.refl Bool true)) :);
     (Tropic.Mag.finish _ _ q1431 :) :); have q1433 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q167 q285 11 q276 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl) (Classical.byContradiction q1432) q1413 q341 :);
     have q1434 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q1410 2) _ (Tropic.Mag.times _ _ _ _ q1433 2) :); have q1435 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q167 q285 q322 _ q852 _ q342) _ q1434 :);
     have q1436 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 0 q171 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Sigma.stable I qi5 v w _ _ _ (@Seating.size I e h) mv mw
     (@point_near I v mv) (@point_near I w mw))) (Tropic.Step.cmp_link _ q185 _ _ q1372 q1365) _ (Tropic.Mag.plus _ _ _ _ q1375 _ q1435) (@Tropic.checked q167 q285 _ 43 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q289 q1436) :) :); have q1439 := (Tropic.X.D.small q167 false q25 true q275 q304 q305 q1438 :); have q1447 := (fun (q296 : ¬Tropic.Cmp q167 q185 q25 q278) => have q1442 := (Tropic.X.D.negate _ _ _ _ _
     (Tropic.X.D.small _ false _ true _ _ q597 q296) q1441 :); have q1445 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q1439 q1440) q1442 q1444 :); have q1446 := (Tropic.X.D.doneNeg _ _ _ _ _ q1445
     (Tropic.X.NF.atom q167 q25) q364 :); (Tropic.Step.cmp_link _ _ _ _ q295 q297 q1446 :) :); have q1448 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1447) (Tropic.Step.cmp_link _ _ _ _ q295 q297) :);
     have q1449 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q167 q285 13 q278 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 0 q171 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@clt G qi1 κ C Ω qi2 qi3 qi4 V pos d f _ _ _ q268 a l free
     (@Seating.walk I qi5 e h f v w mv mw) ma _)) q1448 _ (@Tropic.Mag.plus q167 q285 q322 _ q326 _ (@Tropic.Mag.plus q167 q285 q322 _ q852 _ (@Tropic.Mag.weak q167 q285 q322 q185 q25 _ (Tropic.spot_intro q167 q285 9 q25 43 rfl rfl) q278 _
     (Tropic.spot_intro q167 q285 13 q278 43 rfl rfl) (Classical.byContradiction q1447) (Tropic.Step.cmp_link _ _ _ _ q295 q297) q341))) (@Tropic.checked q167 q285 _ 43 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q289 q1449) :) :); have q1452 := (Tropic.X.D.small q167 false q28 false q25 q352 (Tropic.X.NF.atom q167 q25) q1451 :); have q1458 := (fun (q292 : ¬Tropic.Cmp q167 q185 q28 q7) =>
     have q1453 := (Tropic.X.D.small q167 false q28 true q7 q670 q358 q292 :); have q1455 := (Tropic.X.D.negate q167 false q28 q670 q365 q1453 q1454 :); have q1456 := (Tropic.X.D.plus q167 false q28 q352 q365 (@Cash.Proof.node
     (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q352 q365) q1452 q1455 q835 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q294) q267 (Tropic.X.D.donePos _ _ _ _ q1456 q363) :) :); have q1464 := (fun
     (q1461 : Tropic.Good q167 false false q6) => have q1462 := (Tropic.Step.prod_left q167 q6 q6 q7 (Tropic.Op.powTwo q167 q6) q1461 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1458) q297 q1462 :) :);
     have q1470 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q167 q285 5 q28 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 4 q7 43 rfl rfl) (Classical.byContradiction q1458) q297 (Tropic.Mag.rootMark q167 q185) :);
     have q1484 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q167 q285 5 q28 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 4 q7 43 rfl rfl) (Classical.byContradiction q1458) q297 q341 :); have q1488 := (fun
     (q1459 : Tropic.Cmp q167 q185 q6 q270) => have q1467 := (Tropic.Step.prod_nz q167 q270 q270 q275 (Tropic.Op.powTwo q167 q270) (Tropic.Step.cmp_link _ _ _ _ q1459 q1464) (Tropic.Step.cmp_link _ _ _ _ q1459 q1464) :);
     have q1469 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q167 q285 q185 _ (@Tropic.Mag.ofMul q167 q285 q6 _ (Tropic.spot_intro q167 q285 3 q6 43 rfl rfl) q6 _ (Tropic.spot_intro q167 q285 3 q6 43 rfl rfl) q7 _
     (Tropic.spot_intro q167 q285 4 q7 43 rfl rfl) (Tropic.Op.powTwo q167 q6) (@Tropic.Step.cmp_link q167 q185 q28 q7 (Classical.byContradiction q1458) q297))) _ (@Tropic.Mag.ofUnit q167 q285 q185 _ (@Tropic.Mag.negUnit q167 q285 _
     (@Tropic.Mag.ofMul q167 q285 q270 _ (Tropic.spot_intro q167 q285 7 q270 43 rfl rfl) q270 _ (Tropic.spot_intro q167 q285 7 q270 43 rfl rfl) q275 _ (Tropic.spot_intro q167 q285 8 q275 43 rfl rfl) (Tropic.Op.powTwo q167 q270) q1467))) :);
     have q1473 := (fun (q1466 : Tropic.Promo q167 true q275 q25) => have q1468 := (Tropic.Step.cmp_link _ q185 _ _ (Tropic.Step.promo_cmp _ _ _ _ q1466) q1467 :); have q1471 := (Tropic.Mag.plus _ _ _ _ q1470 _
     (@Tropic.Mag.plus q167 q285 q185 _ (@Tropic.Mag.times q167 q285 q185 _ (@Tropic.Mag.weak q167 q285 q185 q185 q6 _ (Tropic.spot_intro q167 q285 3 q6 43 rfl rfl) q270 _ (Tropic.spot_intro q167 q285 7 q270 43 rfl rfl) q1459 q1464
     (Tropic.Mag.rootMark q167 q185)) 2) _ (@Tropic.Mag.weak q167 q285 q185 q185 q275 _ (Tropic.spot_intro q167 q285 8 q275 43 rfl rfl) q25 _ (Tropic.spot_intro q167 q285 9 q25 43 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q1466) q1467
     (Tropic.Mag.rootMark q167 q185))) :); have q1472 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q167 q285 9 q25 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 5 q28 43 rfl rfl) q1451 q1468 _
     (Tropic.Mag.plus _ _ _ _ q1469 _ q1471) (@Tropic.checked q167 q285 _ 43 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q1472 :) :); have q1474 := (Tropic.X.D.lack q167 q275 true q25 q352 (Tropic.X.NF.atom q167 q25) q1473 :);
     have q1480 := (fun (q1460 : ¬Tropic.Promo q167 false q275 q278) => have q1477 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q1474 q354) (Tropic.X.D.lack _ _ _ _ _ q597 q1460) q1476 :);
     have q1478 := (Tropic.Step.sign_zero _ _ q1465 (Tropic.X.D.doneNeg _ _ _ _ _ q1477 q305 q595) :); (Tropic.Step.prod_nz q167 q270 q270 q275 (Tropic.Op.powTwo q167 q270) (Tropic.Step.cmp_link _ _ _ _ q1459 q1464)
     (Tropic.Step.cmp_link _ _ _ _ q1459 q1464) q1478 :) :); have q1481 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q1480) :); have q1482 := (Tropic.Mag.plus _ _ _ _ q326 _ (@Tropic.Mag.ofUnit q167 q285 q322 _
     (@Tropic.Mag.negUnit q167 q285 _ (@Tropic.Mag.ofMul q167 q285 q270 _ (Tropic.spot_intro q167 q285 7 q270 43 rfl rfl) q270 _ (Tropic.spot_intro q167 q285 7 q270 43 rfl rfl) q275 _ (Tropic.spot_intro q167 q285 8 q275 43 rfl rfl)
     (Tropic.Op.powTwo q167 q270) q1467))) :); have q1483 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q167 q285 q322 _ (@Tropic.Mag.ofMul q167 q285 q6 _ (Tropic.spot_intro q167 q285 3 q6 43 rfl rfl) q6 _
     (Tropic.spot_intro q167 q285 3 q6 43 rfl rfl) q7 _ (Tropic.spot_intro q167 q285 4 q7 43 rfl rfl) (Tropic.Op.powTwo q167 q6) (@Tropic.Step.cmp_link q167 q185 q28 q7 (Classical.byContradiction q1458) q297))) _ q1482 :);
     have q1485 := (Tropic.Mag.plus _ _ _ _ q1484 _ (@Tropic.Mag.plus q167 q285 q322 _ (@Tropic.Mag.times q167 q285 q322 _ (@Tropic.Mag.weak q167 q285 q322 q185 q6 _ (Tropic.spot_intro q167 q285 3 q6 43 rfl rfl) q270 _
     (Tropic.spot_intro q167 q285 7 q270 43 rfl rfl) q1459 q1464 q341) 2) _ (@Tropic.Mag.weak q167 q285 q322 q185 q275 _ (Tropic.spot_intro q167 q285 8 q275 43 rfl rfl) q278 _
     (Tropic.spot_intro q167 q285 13 q278 43 rfl rfl) q1481 q1467 q341)) :); have q1486 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q167 q285 13 q278 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 0 q171 43 rfl rfl) (@Iff.mp _ _
     (@Iff.refl _) (@clt G qi1 κ C Ω qi2 qi3 qi4 V pos d f _ _ _ q268 a l free (@Seating.walk I qi5 e h f v w mv mw) ma _)) (Tropic.Step.cmp_link _ q185 _ _ q1481 q1467) _ (Tropic.Mag.plus _ _ _ _ q1483 _ q1485)
     (@Tropic.checked q167 q285 _ 43 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q289 q1486) :) :); have q1489 := (Tropic.X.D.small q167 true q6 true q270 q302 (Tropic.X.NF.atom q167 q270) q1488 :);
     have q1492 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q167 q285 q322 _ (@Tropic.Mag.ofMul q167 q285 q6 _ (Tropic.spot_intro q167 q285 3 q6 43 rfl rfl) q6 _ (Tropic.spot_intro q167 q285 3 q6 43 rfl rfl) q7 _
     (Tropic.spot_intro q167 q285 4 q7 43 rfl rfl) (Tropic.Op.powTwo q167 q6) (@Tropic.Step.cmp_link q167 q185 q28 q7 (Classical.byContradiction q1458) q297))) _ q326 :); have q1498 := (fun (q1490 : Tropic.Promo q167 true q6 q269) =>
     have q1491 := (Tropic.Step.cmp_link _ q185 _ _ (Tropic.Step.promo_cmp _ _ _ _ q1490) q1464 :); have q1493 := (Tropic.Mag.strong _ _ q322 _ _ _ (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl) _ _
     (Tropic.spot_intro q167 q285 0 q171 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Sigma.stable I qi5 v w _ _ _ (Seating.size h) mv mw (@point_near I v mv) (@point_near I w mw))) q1491 :); have q1494 := (Tropic.Mag.plus _ _ _ _ q1493 _
     (@Tropic.Mag.plus q167 q285 q322 _ q1484 _ (@Tropic.Mag.times q167 q285 q322 _ (@Tropic.Mag.weak q167 q285 q322 q185 q6 _ (Tropic.spot_intro q167 q285 3 q6 43 rfl rfl) q269 _ (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q1490) q1464 q341) 2)) :); have q1495 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q335 _ q1492) _ q1494 :); have q1496 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 0 q171 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Sigma.stable I qi5 v w _ _ _ (Seating.size h) mv mw (@point_near I v mv)
     (@point_near I w mw))) q1491 _ q1495 (@Tropic.checked q167 q285 _ 43 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q289 q1496) :) :); have q1499 := (Tropic.X.D.negate _ _ _ _ _
     (Tropic.X.D.lack _ _ _ _ _ q412 q1498) q858 :); have q1516 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q1489 q431) (Tropic.X.D.plus _ _ _ _ _ _ q1499 q1500 q1506) q1515 :); have q1526 := (fun
     (q291 : ¬Tropic.Cmp q167 q185 q6 q280) => have q1517 := (Tropic.X.D.plus _ _ _ _ _ _ (@Tropic.X.D.negate q167 _ q6 _ _ (@Tropic.X.D.small q167 _ q6 _ q280 _ q457 q291) q1349) (@Tropic.X.D.plus q167 _ q6 _ _ _
     (@Tropic.X.D.negate q167 _ q6 q481 _ (@Tropic.X.D.good q167 _ q6 _ q473 q481 q485 q491) q486) (@Tropic.X.D.negate q167 _ q6 _ _ (@Tropic.X.D.good q167 _ q6 _ _ _ q502 q503) q1341) q1347) q1355 :);
     have q1522 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q1516 q1517 q1521) (Tropic.X.NF.atom q167 q6) q430 :); have q1523 := (Tropic.Step.sign_zero q167 q6 (@And.left _ _ (@htail_bounds q5 a)) q1522 :);
     have q1524 := (Tropic.Step.prod_left q167 q6 q6 q7 (Tropic.Op.powTwo q167 q6) q1523 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1458) q297 q1524 :) :); have q1527 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q1526) q1464 :); have q1528 := (Tropic.Step.of_zero _ q557 true (Tropic.Op.maxComp q167 q269 q549 q1527) :); have q1529 := (Tropic.X.D.good q167 true q280 true q557 (@Cash.Proof.node (NSA.Obj.El q2)
     (Tropic.X.NF.setup q167) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q453 q409) q413) q555 q1528 :); have q1533 := (fun (q290 : ¬Tropic.Promo q167 false q280 q269) => have q1530 := (Tropic.X.D.plus _ _ _ _ _ _
     (@Tropic.X.D.scale q167 _ q280 _ 2 0 q414 _ (@Tropic.X.D.lack q167 q280 _ q269 q414 q412 q290) q568) (Tropic.X.D.negate _ _ _ _ _ q1529 q563) q575 :); have q1531 := (Tropic.Step.sign_zero _ q280 (Tropic.Op.maxX q167 q269 q549)
     (Tropic.X.D.doneNeg _ _ _ _ _ q1530 q457 q578) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1526) q1464 q1531 :) :); have q1534 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q1533) :);
     have q1535 := (Tropic.Mag.strong _ _ q322 _ _ _ (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 0 q171 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Sigma.stable I qi5 v w _ _ _ (Seating.size h) mv mw
     (@point_near I v mv) (@point_near I w mw))) (Tropic.Step.cmp_link _ q185 _ _ q1534 q1527) :); have q1537 := (Tropic.Mag.weak _ _ _ q185 _ _ (Tropic.spot_intro q167 q285 14 q280 43 rfl rfl) _ _
     (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl) q1534 q1527 (Tropic.Mag.rootMark q167 q185) :); have q1567 := (fun (q1539 : ¬Tropic.Cmp q167 q185 q6 q274) => have q1554 := (Tropic.X.D.scale _ _ _ _ _ _ _ _
     (Tropic.X.D.small _ true _ true _ _ q542 q1539) q1553 :); have q1561 := (Tropic.X.D.plus q167 true q6 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q167) q1394 q1546) (@Cash.Proof.node (NSA.Obj.El q2)
     (Tropic.X.NF.setup q167) q1385 q1546) q442 (Tropic.X.D.scale _ _ _ _ _ _ _ _ q1500 q1548) q1554 q1560 :); have q1562 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q1489 q431) q1561 q1508 :);
     have q1563 := (Tropic.X.D.doneNeg _ _ _ _ _ q1562 (Tropic.X.NF.atom q167 q6) q430 :); have q1564 := (Tropic.Step.sign_zero q167 q6 (@And.left _ _ (@htail_bounds q5 a)) q1563 :); have q1565 := (Tropic.Step.prod_left q167 q6 q6 q7
     (Tropic.Op.powTwo q167 q6) q1564 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1458) q297 q1565 :) :); have q1568 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1567) q1464 :);
     have q1571 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q1533) :); have q1573 := (fun (q1570 : Tropic.Promo q167 true q274 q269) => Tropic.Step.promo_sign _ _ _ _ q1570 (Tropic.Step.sign_cover _ _ q1571) :);
     have q1574 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q412 q1573) q423 :); have q1580 := (fun (q1538 : ¬Tropic.Cmp q167 q185 q274 q280) => have q1575 := (Tropic.X.D.scale _ _ _ _ _ _ _ _
     (Tropic.X.D.small _ true _ true _ _ q457 q1538) q468 :); have q1576 := (Tropic.X.D.plus _ _ _ _ _ _ q1575 (Tropic.X.D.plus _ _ _ _ _ _ q494 q514 q519) q525 :); have q1577 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.plus _ _ _ _ _ _ q1574 q441 q448) q1576 q536 :); have q1578 := (Tropic.Step.prod_sign q167 q6 q274 q281 (@Eq.refl (NSA.Obj.El q2) q281) false true (And.left (htail_bounds q5 a))
     (Tropic.X.D.doneNeg _ _ _ _ _ q1577 q542 q544) :); (Tropic.Step.prod_nz q167 q6 q274 q281 (@Eq.refl (NSA.Obj.El q2) q281) q1464 q1568 (Tropic.Step.sign_zero _ _ q1569 q1578) :) :); have q1581 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q167 q285 6 q274 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 14 q280 43 rfl rfl) (Classical.byContradiction q1580) q1568 (Tropic.Mag.rootMark q167 q185) :); have q1583 := (fun
     (q1536 : ¬Tropic.Cmp q167 q185 q274 q269) => have q1582 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 6 q274 43 rfl rfl) q1536
     (Tropic.Step.cmp_link _ q185 _ _ q1534 q1527) _ (Tropic.Mag.plus _ _ _ _ q1537 _ q1581) q586 :); (Tropic.Mag.finish _ _ q1582 :) :); have q1584 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q167 q285 6 q274 43 rfl rfl) _ _
     (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl) (Classical.byContradiction q1583) q1568 q341 :); have q1585 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q1584 2) _ (@Tropic.Mag.times q167 q285 q322 _
     (@Tropic.Mag.weak q167 q285 q322 q185 q6 _ (Tropic.spot_intro q167 q285 3 q6 43 rfl rfl) q274 _ (Tropic.spot_intro q167 q285 6 q274 43 rfl rfl) (Classical.byContradiction q1567) q1464 q341) 2) :); have q1586 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q1535 _ q1484) _ q1585 :); have q1587 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q335 _ q1492) _ q1586 :); have q1588 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q167 q285 2 q269 43 rfl rfl) _ _ (Tropic.spot_intro q167 q285 0 q171 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Sigma.stable I qi5 v w _ _ _ (@Seating.size I e h) mv mw (@point_near I v mv) (@point_near I w mw)))
     (Tropic.Step.cmp_link _ q185 _ _ q1534 q1527) _ q1587 (@Tropic.checked q167 q285 _ 43 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q289 q1588) :)
   have q1591 := @Iff.mp _ (¬Tropic.Cmp q10 q3 q16 q28) (@Iff.refl _) (id (Classical.byContradiction q1590))
   have q1601 := @Ray.tail2_nonneg G κ C (room Ω pos) q23 0 (Scale.res G a)
   have q1602 := @Iff.mp _ (Tropic.Good q10 true false q25) (@RTrop.le G 0 q24) q1601
   have q1639 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q234)
   have q1647 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q222 18 q217 27 rfl rfl) _ _ (Tropic.spot_intro q10 q222 14 q215 27 rfl rfl) _ _ (Tropic.spot_intro q10 q222 17 q216 27 rfl rfl) (Tropic.Op.subRow q10 q216 q215)
   have q1648 := Tropic.Lin.rzPlus _ _ _ q1647 _ (@Tropic.Lin.rzNeg q10 q222 _ (@Tropic.Lin.radd q10 q222 q220 _ (@Tropic.spot_intro q10 q222 24 q220 27 rfl rfl) a _ (Tropic.spot_intro q10 q222 19 a 27 rfl rfl) q56 _
     (@Tropic.spot_intro q10 q222 15 q56 27 rfl rfl) (@Tropic.Op.negRow q10 a)))
   have q1649 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q222 _ (@Tropic.Lin.radd q10 q222 q215 _ (@Tropic.spot_intro q10 q222 14 q215 27 rfl rfl) q5 _ (@Tropic.spot_intro q10 q222 12 q5 27 rfl rfl) q56 _
     (@Tropic.spot_intro q10 q222 15 q56 27 rfl rfl) (@Tropic.Op.negRow q10 q5))) _ q1648
   have q1650 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q222 25 q221 27 rfl rfl) _ _ (Tropic.spot_intro q10 q222 24 q220 27 rfl rfl) _ _ (Tropic.spot_intro q10 q222 21 (|a|) 27 rfl rfl) (Tropic.Op.subRow q10 (|a|) q220)
   have q1651 := Tropic.Lin.rzPlus _ _ _ q1650 _ (@Tropic.Lin.rzPlus q10 q222 _ (@Tropic.Lin.radd q10 q222 q216 _ (Tropic.spot_intro q10 q222 17 q216 27 rfl rfl) _ _ (Tropic.spot_intro q10 q222 21 (|a|) 27 rfl rfl) _ _
     (@Tropic.spot_intro q10 q222 22 _ 27 rfl rfl) rfl) _ (@Tropic.Lin.radd q10 q222 q219 _ (@Tropic.spot_intro q10 q222 23 q219 27 rfl rfl) _ _ (@Tropic.spot_intro q10 q222 22 _ 27 rfl rfl) q6 _
     (Tropic.spot_intro q10 q222 10 q6 27 rfl rfl) (@Tropic.Op.subRow q10 q6 _)))
   have q1652 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzPlus _ _ _ q1649 _ q1651)
   have q1653 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) q56)
   have q1654 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro q10 q222 15 q56 27 rfl rfl) q1653
   have q1655 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15))) q1654 2
   have q1736 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q222 14 q215 27 rfl rfl) _ _ (Tropic.spot_intro q10 q222 12 q5 27 rfl rfl) _ _ (Tropic.spot_intro q10 q222 15 q56 27 rfl rfl) (Tropic.Op.negRow q10 q5)
   have q1737 := Tropic.Lin.rzPlus _ _ _ q1736 _ (@Tropic.Lin.rzPlus q10 q222 _ (@Tropic.Lin.radd q10 q222 _ _ (@Tropic.spot_intro q10 q222 16 _ 27 rfl rfl) q5 _ (Tropic.spot_intro q10 q222 12 q5 27 rfl rfl) q216 _
     (Tropic.spot_intro q10 q222 17 q216 27 rfl rfl) (@Tropic.Op.subRow q10 q216 q5)) _ (@Tropic.Lin.rzNeg q10 q222 _ q1647))
   have q1738 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q56)
   have q1739 := Tropic.Lin.ofGood _ _ _ q217 _ _ _ (Tropic.spot_intro q10 q222 15 q56 27 rfl rfl) q1738
   have q1740 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q217 _ q1737) (Tropic.Pack.spot (Nat.pow 27 15)) q1739
   have q1762 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q222 20 q218 27 rfl rfl) _ _ (Tropic.spot_intro q10 q222 19 a 27 rfl rfl) _ _ (Tropic.spot_intro q10 q222 21 (|a|) 27 rfl rfl) (Tropic.Op.subRow q10 (|a|) a)
   have q1763 := Tropic.Lin.rzPlus _ _ _ q1762 _ (@Tropic.Lin.rzPlus q10 q222 _ (@Tropic.Lin.radd q10 q222 q216 _ (Tropic.spot_intro q10 q222 17 q216 27 rfl rfl) _ _ (Tropic.spot_intro q10 q222 21 (|a|) 27 rfl rfl) _ _
     (@Tropic.spot_intro q10 q222 22 _ 27 rfl rfl) rfl) _ (@Tropic.Lin.radd q10 q222 q219 _ (@Tropic.spot_intro q10 q222 23 q219 27 rfl rfl) _ _ (@Tropic.spot_intro q10 q222 22 _ 27 rfl rfl) q6 _
     (Tropic.spot_intro q10 q222 10 q6 27 rfl rfl) (@Tropic.Op.subRow q10 q6 _)))
   have q1764 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q10 q222 _ (@Tropic.Lin.rzNeg q10 q222 _ q1736) _ q1647) _ q1763
   have q1808 := @Iff.mp _ (Tropic.Good q10 true true q219) (Tropic.Op.leSub q10 q6 (q216 + |a|)) (@And.right _ _ (htail_bounds q5 a))
   have q1809 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro q10 q222 23 q219 27 rfl rfl) q1808
   have q1827 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q222 _ (@Tropic.Lin.radd q10 q222 q220 _ (Tropic.spot_intro q10 q222 24 q220 27 rfl rfl) a _ (Tropic.spot_intro q10 q222 19 a 27 rfl rfl) q56 _
     (Tropic.spot_intro q10 q222 15 q56 27 rfl rfl) (@Tropic.Op.negRow q10 a))) _ (@Tropic.Lin.rzPlus q10 q222 _ (@Tropic.Lin.rzNeg q10 q222 _ q1762) _ q1650)
   have q1828 := Tropic.Lin.ofGood _ _ _ q218 _ _ _ (Tropic.spot_intro q10 q222 15 q56 27 rfl rfl) q1653
   have q1829 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q218 _ q1827) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15))) q1828
   have q1853 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q223)
   have q1854 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q10 q222 0 q22 27 rfl rfl)
   have q1875 := fun (q213 : ¬Grow (aim G) q24 1) => have q260 := (fun (q259 : Tropic.Cmp q10 q12 q25 q16) => q213 (@Iff.mpr _ _ (@RTrop.grow G _ q24 _) q259) :); have q1596 := (fun (q265 : Tropic.Promo q10 true q25 q28) =>
     have q1592 := (Tropic.Step.cmp_link _ q11 _ _ (Tropic.Step.promo_cmp _ _ _ _ q265) (Tropic.Step.cmp_z _ _ _ _ q260) :); have q1593 := (Tropic.Mag.strong _ _ q12 _ _ _ (Tropic.spot_intro q10 q222 26 q28 27 rfl rfl) _ _
     (Tropic.spot_intro q10 q222 1 q16 27 rfl rfl) q1591 q1592 :); have q1594 := (Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q10 q222 9 q25 27 rfl rfl) _ _ (Tropic.spot_intro q10 q222 26 q28 27 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q265) (Tropic.Step.cmp_z _ _ _ _ q260) (Tropic.Mag.twoMark q10 q12) :); have q1595 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q222 1 q16 27 rfl rfl) _ _
     (Tropic.spot_intro q10 q222 9 q25 27 rfl rfl) q260 q214 _ (Tropic.Mag.plus _ _ _ _ q1593 _ q1594) (@Tropic.checked q10 q222 _ 27 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q1595 :) :);
     have q1597 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q222 26 q28 27 rfl rfl) q1596 :); have q1604 := (fun (q1600 : Tropic.Good q10 true true q25) => Tropic.Step.cmp_z _ _ _ _ q260
     (Tropic.Step.sign_zero _ _ q1602 q1600) :); have q1606 := (fun (q263 : ¬Tropic.Cmp q10 q11 q25 q7) => have q264 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q222 11 q7 27 rfl rfl) q263 :);
     have q1598 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))) q264 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 26))) q1597 :); have q1599 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero q10 q222 _ q25 _ (@Tropic.Lin.radd q10 q222 q28 _ (@Tropic.spot_intro q10 q222 26 q28 27 rfl rfl) q7 _ (Tropic.spot_intro q10 q222 11 q7 27 rfl rfl) q25 _ (Tropic.spot_intro q10 q222 9 q25 27 rfl rfl)
     (@Tropic.Op.subRow q10 q25 q7))) _ q1598 :); (Tropic.Lin.finish q10 q222 true q25 true (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.spot_intro q10 q222 9 q25 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 27 26)) (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 26))))) q1599 0 (@Tropic.checked q10 q222 _ 27 rfl (@Eq.refl Bool true)) q1604 :) :); have q1608 := (fun (q262 : Tropic.Good q10 false false q6) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1606)
     (Tropic.Step.cmp_z _ _ _ _ q260) (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q10 q6 q7 1 rfl) q262) :); have q1609 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q10 q222 10 q6 27 rfl rfl) _ _
     (Tropic.spot_intro q10 q222 11 q7 27 rfl rfl) _ rfl q1608 :); have q1610 := (Tropic.Mag.ofUnit _ _ q12 _ q1609 :); have q1814 := (fun (q1812 : Tropic.Good q10 true true q6) => Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q1606) (Tropic.Step.cmp_z _ _ _ _ q260) (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q10 q6 q7 1 rfl) (@Tropic.Step.sign_zero q10 q6 (And.left (htail_bounds q5 a)) q1812)) :); have q1843 := (fun
     (q254 : ¬Tropic.Good q10 false false q12) => have q1645 := (fun (q255 : Tropic.Cmp q10 q11 q6 a) => have q1615 := (fun (q258 : Tropic.Cmp q10 q11 q22 q16) => have q1611 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q10 q222 19 a 27 rfl rfl) _ _ (Tropic.spot_intro q10 q222 1 q16 27 rfl rfl) ma (Tropic.Step.cmp_link _ _ _ _ q255 q1608) (@Tropic.Mag.forceMark q10 q222 q12 q3 _ (Tropic.spot_intro q10 q222 0 q22 27 rfl rfl) _
     (@Tropic.Mag.plus q10 q222 q12 _ q261 _ (@Tropic.Mag.weak q10 q222 q12 q11 q22 _ (Tropic.spot_intro q10 q222 0 q22 27 rfl rfl) q16 _ (Tropic.spot_intro q10 q222 1 q16 27 rfl rfl) q258 q62 (Tropic.Mag.twoMark q10 q12)))
     (@Tropic.checked q10 q222 _ 27 rfl (@Eq.refl Bool true))) :); have q1612 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q1611 2) _ (@Tropic.Mag.plus q10 q222 q12 _ (@Tropic.Mag.weak q10 q222 q12 q11 q25 _
     (Tropic.spot_intro q10 q222 9 q25 27 rfl rfl) q7 _ (Tropic.spot_intro q10 q222 11 q7 27 rfl rfl) (Classical.byContradiction q1606) (Tropic.Step.cmp_z _ _ _ _ q260) (Tropic.Mag.twoMark q10 q12)) _ (@Tropic.Mag.times q10 q222 q12 _
     (@Tropic.Mag.weak q10 q222 q12 q11 q6 _ (Tropic.spot_intro q10 q222 10 q6 27 rfl rfl) a _ (Tropic.spot_intro q10 q222 19 a 27 rfl rfl) q255 q1608 (Tropic.Mag.twoMark q10 q12)) 2)) :); have q1613 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q261 _ q1610) _ q1612 :); have q1614 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q222 1 q16 27 rfl rfl) _ _ (Tropic.spot_intro q10 q222 9 q25 27 rfl rfl) q260 q214 _ q1613
     (@Tropic.checked q10 q222 _ 27 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q1614 :) :); have q1616 := (Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q10 q222 0 q22 27 rfl rfl) _ _
     (Tropic.spot_intro q10 q222 3 q3 27 rfl rfl) (Tropic.Step.cost_ub _ _ q1615) q62 (Tropic.Mag.twoMark q10 q236) :); have q1617 := (Tropic.Mag.plus _ _ _ _ q257 _ (Tropic.Mag.plus _ _ _ _ q1616 _ q238) :);
     have q1618 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q10 q222 0 q22 27 rfl rfl) _ q1617 (@Tropic.checked q10 q222 _ 27 rfl (@Eq.refl Bool true)) :); have q1619 := (Tropic.Mag.marked _ _ _ _ _
     (Tropic.spot_intro q10 q222 0 q22 27 rfl rfl) q1618 :); have q1620 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q236 _ q223) _ (Tropic.Mag.plus _ _ _ _ q1619 _ q243) :); have q1623 := (fun (q256 : ¬Tropic.Cmp q10
     (Scale.v G) q3 q16) => have q1621 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q222 1 q16 27 rfl rfl) _ _ (Tropic.spot_intro q10 q222 3 q3 27 rfl rfl) q256 q214 _ q1620 (@Tropic.checked q10 q222 _ 27 rfl
     (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q227 q1621) :) :); have q1624 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q3) (Classical.byContradiction q1623) :); have q1625 := (@Iff.mp _
     (¬Tropic.Cmp q10 (Scale.v G) q16 q14) (@Iff.refl _) q1624 :); have q1634 := (fun (q1627 : Tropic.Cmp q10 q11 q3 q12) => have q1628 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q10 q222 q12 _ (@Tropic.Mag.marked q10 q222 q12 q12 _
     (@Tropic.spot_intro q10 q222 13 _ 27 rfl rfl) (@Tropic.Mag.rootMark q10 q12)) _ (@Tropic.Mag.weak q10 q222 q12 q11 q12 _ (Tropic.spot_intro q10 q222 8 q12 27 rfl rfl) _ _ (@Tropic.spot_intro q10 q222 13 _ 27 rfl rfl)
     (@Tropic.Step.cost_lb q10 q12) q254 (Tropic.Mag.twoMark q10 q12))) _ (@Tropic.Mag.plus q10 q222 q12 _ (@Tropic.Mag.weak q10 q222 q12 q11 q22 _ (Tropic.spot_intro q10 q222 0 q22 27 rfl rfl) q3 _
     (Tropic.spot_intro q10 q222 3 q3 27 rfl rfl) (Tropic.Step.cost_ub _ _ q1615) q62 (Tropic.Mag.twoMark q10 q12)) _ (@Tropic.Mag.weak q10 q222 q12 q11 q3 _ (Tropic.spot_intro q10 q222 3 q3 27 rfl rfl) q12 _
     (Tropic.spot_intro q10 q222 8 q12 27 rfl rfl) q1627 (Tropic.Step.cmp_link _ q11 _ _ q235 q214) (Tropic.Mag.twoMark q10 q12))) :); have q1629 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q10 q222 0 q22 27 rfl rfl) _ q1628
     (@Tropic.checked q10 q222 _ 27 rfl (@Eq.refl Bool true)) :); have q1630 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q222 19 a 27 rfl rfl) _ _ (Tropic.spot_intro q10 q222 1 q16 27 rfl rfl) ma
     (Tropic.Step.cmp_link _ _ _ _ q255 q1608) q1629 :); have q1631 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q1630 2) _ (@Tropic.Mag.plus q10 q222 q12 _ (@Tropic.Mag.weak q10 q222 q12 q11 q25 _
     (Tropic.spot_intro q10 q222 9 q25 27 rfl rfl) q7 _ (Tropic.spot_intro q10 q222 11 q7 27 rfl rfl) (Classical.byContradiction q1606) (Tropic.Step.cmp_z _ _ _ _ q260) (Tropic.Mag.twoMark q10 q12)) _ (@Tropic.Mag.times q10 q222 q12 _
     (@Tropic.Mag.weak q10 q222 q12 q11 q6 _ (Tropic.spot_intro q10 q222 10 q6 27 rfl rfl) a _ (Tropic.spot_intro q10 q222 19 a 27 rfl rfl) q255 q1608 (Tropic.Mag.twoMark q10 q12)) 2)) :); have q1632 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q261 _ q1610) _ q1631 :); have q1633 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q222 1 q16 27 rfl rfl) _ _ (Tropic.spot_intro q10 q222 9 q25 27 rfl rfl) q260 q214 _ q1632
     (@Tropic.checked q10 q222 _ 27 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q1633 :) :); have q1635 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q222 8 q12 27 rfl rfl) q1634 :); have q1641 := (fun
     (q1626 : ¬Tropic.Promo q10 true q3 q14) => have q1636 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q222 7 q14 27 rfl rfl) q1626 :); have q1637 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 8))) q1635 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) q1636 :); have q1638 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q222 _ q3 _ q251) _ q1637 :); (Tropic.Lin.finish q10 q222 true q3 true
     (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.spot_intro q10 q222 3 q3 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))))) q1638 0 (@Tropic.checked q10 q222 _ 27 rfl
     (@Eq.refl Bool true)) q1639 :) :); have q1642 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q1641) :); have q1643 := (Tropic.Step.cmp_link _ q11 _ _ q1642 (Tropic.Step.cmp_link _ q11 _ _ q235 q214) :);
     have q1644 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q222 7 q14 27 rfl rfl) _ _ (Tropic.spot_intro q10 q222 1 q16 27 rfl rfl) q1625 q1643 _ (@Tropic.Mag.plus q10 q222 _ _ (@Tropic.Mag.plus q10 q222 _ _
     (@Tropic.Mag.ofUnit q10 q222 _ _ (Tropic.Mag.negUnit _ _ _ q223)) _ (@Tropic.Mag.scaleLB q10 q222 _ q3 _ (Tropic.spot_intro q10 q222 0 q22 27 rfl rfl))) _ (@Tropic.Mag.plus q10 q222 _ _ (@Tropic.Mag.weak q10 q222 _ q11 q22 _
     (Tropic.spot_intro q10 q222 0 q22 27 rfl rfl) q3 _ (Tropic.spot_intro q10 q222 3 q3 27 rfl rfl) (Tropic.Step.cost_ub _ _ q1615) q62 (Tropic.Mag.twoMark q10 (Scale.v G))) _ (@Tropic.Mag.weak q10 q222 _ q11 q3 _
     (Tropic.spot_intro q10 q222 3 q3 27 rfl rfl) q14 _ (Tropic.spot_intro q10 q222 7 q14 27 rfl rfl) q1642 (Tropic.Step.cmp_link _ q11 _ _ q235 q214) (Tropic.Mag.twoMark q10 (Scale.v G))))) (@Tropic.checked q10 q222 _ 27 rfl
     (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q1644 :) :); have q1693 := (fun (q1656 : Tropic.Promo q10 false q6 q5) => have q1659 := (Tropic.Step.cmp_link _ q11 _ _ (Tropic.Step.promo_cmp _ _ _ _ q1656) q1608 :); have q1664 := (fun
     (q1658 : Tropic.Cmp q10 q11 q22 q16) => have q1660 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q222 12 q5 27 rfl rfl) _ _ (Tropic.spot_intro q10 q222 1 q16 27 rfl rfl) (@Sigma.mild _ qi5 _ _ _ (Seating.size h) mv mw) q1659
     (@Tropic.Mag.forceMark q10 q222 q12 q3 _ (Tropic.spot_intro q10 q222 0 q22 27 rfl rfl) _ (@Tropic.Mag.plus q10 q222 q12 _ q261 _ (@Tropic.Mag.weak q10 q222 q12 q11 q22 _ (Tropic.spot_intro q10 q222 0 q22 27 rfl rfl) q16 _
     (Tropic.spot_intro q10 q222 1 q16 27 rfl rfl) q1658 q62 (Tropic.Mag.twoMark q10 q12))) (@Tropic.checked q10 q222 _ 27 rfl (@Eq.refl Bool true))) :); have q1661 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q1660 2) _
     (@Tropic.Mag.plus q10 q222 q12 _ (@Tropic.Mag.weak q10 q222 q12 q11 q25 _ (Tropic.spot_intro q10 q222 9 q25 27 rfl rfl) q7 _ (Tropic.spot_intro q10 q222 11 q7 27 rfl rfl) (Classical.byContradiction q1606)
     (Tropic.Step.cmp_z _ _ _ _ q260) (Tropic.Mag.twoMark q10 q12)) _ (@Tropic.Mag.times q10 q222 q12 _ (@Tropic.Mag.weak q10 q222 q12 q11 q6 _ (Tropic.spot_intro q10 q222 10 q6 27 rfl rfl) q5 _ (Tropic.spot_intro q10 q222 12 q5 27 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q1656) q1608 (Tropic.Mag.twoMark q10 q12)) 2)) :); have q1662 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q261 _ q1610) _ q1661 :); have q1663 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q10 q222 1 q16 27 rfl rfl) _ _ (Tropic.spot_intro q10 q222 9 q25 27 rfl rfl) q260 q214 _ q1662 (@Tropic.checked q10 q222 _ 27 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q1663 :) :);
     have q1665 := (Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q10 q222 0 q22 27 rfl rfl) _ _ (Tropic.spot_intro q10 q222 3 q3 27 rfl rfl) (Tropic.Step.cost_ub _ _ q1664) q62 (Tropic.Mag.twoMark q10 q236) :);
     have q1666 := (Tropic.Mag.plus _ _ _ _ q257 _ (Tropic.Mag.plus _ _ _ _ q1665 _ q238) :); have q1667 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q10 q222 0 q22 27 rfl rfl) _ q1666 (@Tropic.checked q10 q222 _ 27 rfl
     (@Eq.refl Bool true)) :); have q1668 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q10 q222 0 q22 27 rfl rfl) q1667 :); have q1669 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q236 _ q223) _
     (Tropic.Mag.plus _ _ _ _ q1668 _ q243) :); have q1672 := (fun (q1657 : ¬Tropic.Cmp q10 (Scale.v G) q3 q16) => have q1670 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q222 1 q16 27 rfl rfl) _ _
     (Tropic.spot_intro q10 q222 3 q3 27 rfl rfl) q1657 q214 _ q1669 (@Tropic.checked q10 q222 _ 27 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q227 q1670) :) :); have q1673 := (Tropic.Op.impApp _ _
     (@Scale.res_approx G q3) (Classical.byContradiction q1672) :); have q1674 := (@Iff.mp _ (¬Tropic.Cmp q10 (Scale.v G) q16 q14) (@Iff.refl _) q1673 :); have q1683 := (fun (q1676 : Tropic.Cmp q10 q11 q3 q12) =>
     have q1677 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q10 q222 q12 _ (@Tropic.Mag.marked q10 q222 q12 q12 _ (@Tropic.spot_intro q10 q222 13 _ 27 rfl rfl) (@Tropic.Mag.rootMark q10 q12)) _ (@Tropic.Mag.weak q10 q222 q12 q11 q12 _
     (Tropic.spot_intro q10 q222 8 q12 27 rfl rfl) _ _ (@Tropic.spot_intro q10 q222 13 _ 27 rfl rfl) (@Tropic.Step.cost_lb q10 q12) q254 (Tropic.Mag.twoMark q10 q12))) _ (@Tropic.Mag.plus q10 q222 q12 _
     (@Tropic.Mag.weak q10 q222 q12 q11 q22 _ (Tropic.spot_intro q10 q222 0 q22 27 rfl rfl) q3 _ (Tropic.spot_intro q10 q222 3 q3 27 rfl rfl) (Tropic.Step.cost_ub _ _ q1664) q62 (Tropic.Mag.twoMark q10 q12)) _
     (@Tropic.Mag.weak q10 q222 q12 q11 q3 _ (Tropic.spot_intro q10 q222 3 q3 27 rfl rfl) q12 _ (Tropic.spot_intro q10 q222 8 q12 27 rfl rfl) q1676 (Tropic.Step.cmp_link _ q11 _ _ q235 q214) (Tropic.Mag.twoMark q10 q12))) :);
     have q1678 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q10 q222 0 q22 27 rfl rfl) _ q1677 (@Tropic.checked q10 q222 _ 27 rfl (@Eq.refl Bool true)) :); have q1679 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q10 q222 12 q5 27 rfl rfl) _ _ (Tropic.spot_intro q10 q222 1 q16 27 rfl rfl) (@Sigma.mild _ qi5 _ _ _ (Seating.size h) mv mw) q1659 q1678 :); have q1680 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.times _ _ _ _ q1679 2) _ (@Tropic.Mag.plus q10 q222 q12 _ (@Tropic.Mag.weak q10 q222 q12 q11 q25 _ (Tropic.spot_intro q10 q222 9 q25 27 rfl rfl) q7 _ (Tropic.spot_intro q10 q222 11 q7 27 rfl rfl)
     (Classical.byContradiction q1606) (Tropic.Step.cmp_z _ _ _ _ q260) (Tropic.Mag.twoMark q10 q12)) _ (@Tropic.Mag.times q10 q222 q12 _ (@Tropic.Mag.weak q10 q222 q12 q11 q6 _ (Tropic.spot_intro q10 q222 10 q6 27 rfl rfl) q5 _
     (Tropic.spot_intro q10 q222 12 q5 27 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q1656) q1608 (Tropic.Mag.twoMark q10 q12)) 2)) :); have q1681 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q261 _ q1610) _ q1680 :);
     have q1682 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q222 1 q16 27 rfl rfl) _ _ (Tropic.spot_intro q10 q222 9 q25 27 rfl rfl) q260 q214 _ q1681 (@Tropic.checked q10 q222 _ 27 rfl (@Eq.refl Bool true)) :);
     (Tropic.Mag.finish _ _ q1682 :) :); have q1684 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q222 8 q12 27 rfl rfl) q1683 :); have q1689 := (fun (q1675 : ¬Tropic.Promo q10 true q3 q14) =>
     have q1685 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q222 7 q14 27 rfl rfl) q1675 :); have q1686 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))) q1684 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 7))) q1685 :); have q1687 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q222 _ q3 _ q251) _ q1686 :); (Tropic.Lin.finish q10 q222 true q3 true (Tropic.Pack.spot (Nat.pow 27 3))
     (Tropic.spot_intro q10 q222 3 q3 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))))) q1687 0 (@Tropic.checked q10 q222 _ 27 rfl (@Eq.refl Bool true)) q1639 :) :);
     have q1690 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q1689) :); have q1691 := (Tropic.Step.cmp_link _ q11 _ _ q1690 (Tropic.Step.cmp_link _ q11 _ _ q235 q214) :); have q1692 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q10 q222 7 q14 27 rfl rfl) _ _ (Tropic.spot_intro q10 q222 1 q16 27 rfl rfl) q1674 q1691 _ (@Tropic.Mag.plus q10 q222 _ _ (@Tropic.Mag.plus q10 q222 _ _ (@Tropic.Mag.ofUnit q10 q222 _ _
     (Tropic.Mag.negUnit _ _ _ q223)) _ (@Tropic.Mag.scaleLB q10 q222 _ q3 _ (Tropic.spot_intro q10 q222 0 q22 27 rfl rfl))) _ (@Tropic.Mag.plus q10 q222 _ _ (@Tropic.Mag.weak q10 q222 _ q11 q22 _
     (Tropic.spot_intro q10 q222 0 q22 27 rfl rfl) q3 _ (Tropic.spot_intro q10 q222 3 q3 27 rfl rfl) (Tropic.Step.cost_ub _ _ q1664) q62 (Tropic.Mag.twoMark q10 (Scale.v G))) _ (@Tropic.Mag.weak q10 q222 _ q11 q3 _
     (Tropic.spot_intro q10 q222 3 q3 27 rfl rfl) q14 _ (Tropic.spot_intro q10 q222 7 q14 27 rfl rfl) q1690 (Tropic.Step.cmp_link _ q11 _ _ q235 q214) (Tropic.Mag.twoMark q10 (Scale.v G))))) (@Tropic.checked q10 q222 _ 27 rfl
     (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q1692 :) :); have q1694 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q222 12 q5 27 rfl rfl) q1693 :); have q1695 := (Tropic.Lin.plus _ _ _ _ _ q1655 (Tropic.Pack.spot
     (Nat.pow 27 12)) q1694 :); have q1734 := (fun (q1698 : Tropic.Cmp q10 q11 q6 q5) => have q1705 := (fun (q1700 : Tropic.Cmp q10 q11 q22 q16) => have q1701 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q222 12 q5 27 rfl rfl) _ _
     (Tropic.spot_intro q10 q222 1 q16 27 rfl rfl) (@Sigma.mild _ qi5 _ _ _ (Seating.size h) mv mw) (Tropic.Step.cmp_link _ _ _ _ q1698 q1608) (@Tropic.Mag.forceMark q10 q222 q12 q3 _ (Tropic.spot_intro q10 q222 0 q22 27 rfl rfl) _
     (@Tropic.Mag.plus q10 q222 q12 _ q261 _ (@Tropic.Mag.weak q10 q222 q12 q11 q22 _ (Tropic.spot_intro q10 q222 0 q22 27 rfl rfl) q16 _ (Tropic.spot_intro q10 q222 1 q16 27 rfl rfl) q1700 q62 (Tropic.Mag.twoMark q10 q12)))
     (@Tropic.checked q10 q222 _ 27 rfl (@Eq.refl Bool true))) :); have q1702 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q1701 2) _ (@Tropic.Mag.plus q10 q222 q12 _ (@Tropic.Mag.weak q10 q222 q12 q11 q25 _
     (Tropic.spot_intro q10 q222 9 q25 27 rfl rfl) q7 _ (Tropic.spot_intro q10 q222 11 q7 27 rfl rfl) (Classical.byContradiction q1606) (Tropic.Step.cmp_z _ _ _ _ q260) (Tropic.Mag.twoMark q10 q12)) _ (@Tropic.Mag.times q10 q222 q12 _
     (@Tropic.Mag.weak q10 q222 q12 q11 q6 _ (Tropic.spot_intro q10 q222 10 q6 27 rfl rfl) q5 _ (Tropic.spot_intro q10 q222 12 q5 27 rfl rfl) q1698 q1608 (Tropic.Mag.twoMark q10 q12)) 2)) :); have q1703 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q261 _ q1610) _ q1702 :); have q1704 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q222 1 q16 27 rfl rfl) _ _ (Tropic.spot_intro q10 q222 9 q25 27 rfl rfl) q260 q214 _ q1703
     (@Tropic.checked q10 q222 _ 27 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q1704 :) :); have q1706 := (Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q10 q222 0 q22 27 rfl rfl) _ _
     (Tropic.spot_intro q10 q222 3 q3 27 rfl rfl) (Tropic.Step.cost_ub _ _ q1705) q62 (Tropic.Mag.twoMark q10 q236) :); have q1707 := (Tropic.Mag.plus _ _ _ _ q257 _ (Tropic.Mag.plus _ _ _ _ q1706 _ q238) :);
     have q1708 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q10 q222 0 q22 27 rfl rfl) _ q1707 (@Tropic.checked q10 q222 _ 27 rfl (@Eq.refl Bool true)) :); have q1709 := (Tropic.Mag.marked _ _ _ _ _
     (Tropic.spot_intro q10 q222 0 q22 27 rfl rfl) q1708 :); have q1710 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q236 _ q223) _ (Tropic.Mag.plus _ _ _ _ q1709 _ q243) :); have q1713 := (fun (q1699 : ¬Tropic.Cmp q10
     (Scale.v G) q3 q16) => have q1711 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q222 1 q16 27 rfl rfl) _ _ (Tropic.spot_intro q10 q222 3 q3 27 rfl rfl) q1699 q214 _ q1710 (@Tropic.checked q10 q222 _ 27 rfl
     (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q227 q1711) :) :); have q1714 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q3) (Classical.byContradiction q1713) :); have q1715 := (@Iff.mp _
     (¬Tropic.Cmp q10 (Scale.v G) q16 q14) (@Iff.refl _) q1714 :); have q1724 := (fun (q1717 : Tropic.Cmp q10 q11 q3 q12) => have q1718 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q10 q222 q12 _ (@Tropic.Mag.marked q10 q222 q12 q12 _
     (@Tropic.spot_intro q10 q222 13 _ 27 rfl rfl) (@Tropic.Mag.rootMark q10 q12)) _ (@Tropic.Mag.weak q10 q222 q12 q11 q12 _ (Tropic.spot_intro q10 q222 8 q12 27 rfl rfl) _ _ (@Tropic.spot_intro q10 q222 13 _ 27 rfl rfl)
     (@Tropic.Step.cost_lb q10 q12) q254 (Tropic.Mag.twoMark q10 q12))) _ (@Tropic.Mag.plus q10 q222 q12 _ (@Tropic.Mag.weak q10 q222 q12 q11 q22 _ (Tropic.spot_intro q10 q222 0 q22 27 rfl rfl) q3 _
     (Tropic.spot_intro q10 q222 3 q3 27 rfl rfl) (Tropic.Step.cost_ub _ _ q1705) q62 (Tropic.Mag.twoMark q10 q12)) _ (@Tropic.Mag.weak q10 q222 q12 q11 q3 _ (Tropic.spot_intro q10 q222 3 q3 27 rfl rfl) q12 _
     (Tropic.spot_intro q10 q222 8 q12 27 rfl rfl) q1717 (Tropic.Step.cmp_link _ q11 _ _ q235 q214) (Tropic.Mag.twoMark q10 q12))) :); have q1719 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q10 q222 0 q22 27 rfl rfl) _ q1718
     (@Tropic.checked q10 q222 _ 27 rfl (@Eq.refl Bool true)) :); have q1720 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q222 12 q5 27 rfl rfl) _ _ (Tropic.spot_intro q10 q222 1 q16 27 rfl rfl) (@Sigma.mild _ qi5 _ _ _
     (Seating.size h) mv mw) (Tropic.Step.cmp_link _ _ _ _ q1698 q1608) q1719 :); have q1721 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q1720 2) _ (@Tropic.Mag.plus q10 q222 q12 _ (@Tropic.Mag.weak q10 q222 q12 q11 q25 _
     (Tropic.spot_intro q10 q222 9 q25 27 rfl rfl) q7 _ (Tropic.spot_intro q10 q222 11 q7 27 rfl rfl) (Classical.byContradiction q1606) (Tropic.Step.cmp_z _ _ _ _ q260) (Tropic.Mag.twoMark q10 q12)) _ (@Tropic.Mag.times q10 q222 q12 _
     (@Tropic.Mag.weak q10 q222 q12 q11 q6 _ (Tropic.spot_intro q10 q222 10 q6 27 rfl rfl) q5 _ (Tropic.spot_intro q10 q222 12 q5 27 rfl rfl) q1698 q1608 (Tropic.Mag.twoMark q10 q12)) 2)) :); have q1722 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q261 _ q1610) _ q1721 :); have q1723 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q222 1 q16 27 rfl rfl) _ _ (Tropic.spot_intro q10 q222 9 q25 27 rfl rfl) q260 q214 _ q1722
     (@Tropic.checked q10 q222 _ 27 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q1723 :) :); have q1725 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q222 8 q12 27 rfl rfl) q1724 :); have q1730 := (fun
     (q1716 : ¬Tropic.Promo q10 true q3 q14) => have q1726 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q222 7 q14 27 rfl rfl) q1716 :); have q1727 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 8))) q1725 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) q1726 :); have q1728 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q222 _ q3 _ q251) _ q1727 :); (Tropic.Lin.finish q10 q222 true q3 true
     (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.spot_intro q10 q222 3 q3 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))))) q1728 0 (@Tropic.checked q10 q222 _ 27 rfl
     (@Eq.refl Bool true)) q1639 :) :); have q1731 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q1730) :); have q1732 := (Tropic.Step.cmp_link _ q11 _ _ q1731 (Tropic.Step.cmp_link _ q11 _ _ q235 q214) :);
     have q1733 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q222 7 q14 27 rfl rfl) _ _ (Tropic.spot_intro q10 q222 1 q16 27 rfl rfl) q1715 q1732 _ (@Tropic.Mag.plus q10 q222 _ _ (@Tropic.Mag.plus q10 q222 _ _
     (@Tropic.Mag.ofUnit q10 q222 _ _ (Tropic.Mag.negUnit _ _ _ q223)) _ (@Tropic.Mag.scaleLB q10 q222 _ q3 _ (Tropic.spot_intro q10 q222 0 q22 27 rfl rfl))) _ (@Tropic.Mag.plus q10 q222 _ _ (@Tropic.Mag.weak q10 q222 _ q11 q22 _
     (Tropic.spot_intro q10 q222 0 q22 27 rfl rfl) q3 _ (Tropic.spot_intro q10 q222 3 q3 27 rfl rfl) (Tropic.Step.cost_ub _ _ q1705) q62 (Tropic.Mag.twoMark q10 (Scale.v G))) _ (@Tropic.Mag.weak q10 q222 _ q11 q3 _
     (Tropic.spot_intro q10 q222 3 q3 27 rfl rfl) q14 _ (Tropic.spot_intro q10 q222 7 q14 27 rfl rfl) q1731 (Tropic.Step.cmp_link _ q11 _ _ q235 q214) (Tropic.Mag.twoMark q10 (Scale.v G))))) (@Tropic.checked q10 q222 _ 27 rfl
     (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q1733 :) :); have q1757 := (fun (q1697 : Tropic.Cmp q10 q11 q6 q217) => have q1745 := (fun (q1743 : ¬Tropic.Good q10 false false (Tropic.Op.sub q10 q216 q5)) =>
     Tropic.Step.cmp_link _ _ _ _ q1697 q1608 (Tropic.Op.maxComp q10 q5 q215 q1743) :); have q1746 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q1745) :); have q1747 := (Tropic.Lin.ofGood _ _ _ q217 _ _ _
     (@Tropic.spot_intro q10 q222 16 _ 27 rfl rfl) q1746 :); have q1751 := (fun (q1749 : Tropic.Good q10 true true q217) => have q1750 := (Tropic.Step.sign_zero _ q217 (Tropic.Op.maxY q10 q5 q215) q1749 :);
     (Tropic.Step.cmp_link _ _ _ _ q1697 q1608 q1750 :) :); have q1753 := (fun (q1735 : ¬Tropic.Promo q10 true q217 q5) => have q1741 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q222 12 q5 27 rfl rfl) q1735 :);
     have q1742 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))) q1741 2 :); have q1748 := (Tropic.Lin.plus _ _ _ _ _ q1742 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 16))) q1747 :);
     (Tropic.Lin.finish q10 q222 true q217 true (Tropic.Pack.spot (Nat.pow 27 18)) (Tropic.spot_intro q10 q222 18 q217 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 27 14)) (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 16)) (Tropic.Pack.spot (Nat.pow 27 12)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 17)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 18)) (Tropic.Pack.spot (Nat.pow 27 14))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 17))))))) (Tropic.Pack.spot (Nat.pow 27 15))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 16)))))
     (Tropic.Lin.plus _ _ _ _ _ q1740 _ q1748) 0 (@Tropic.checked q10 q222 _ 27 rfl (@Eq.refl Bool true)) q1751 :) :); have q1754 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q1753) :);
     have q1755 := (Tropic.Step.cmp_link _ q11 _ _ q1754 (Tropic.Step.cmp_link _ _ _ _ q1697 q1608) :); have q1756 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q222 12 q5 27 rfl rfl) _ _
     (Tropic.spot_intro q10 q222 10 q6 27 rfl rfl) q1734 q1755 _ (@Tropic.Mag.plus q10 q222 q11 _ (@Tropic.Mag.weak q10 q222 q11 q11 q6 _ (Tropic.spot_intro q10 q222 10 q6 27 rfl rfl) q217 _
     (Tropic.spot_intro q10 q222 18 q217 27 rfl rfl) q1697 q1608 (Tropic.Mag.rootMark q10 q11)) _ (@Tropic.Mag.weak q10 q222 q11 q11 q217 _ (Tropic.spot_intro q10 q222 18 q217 27 rfl rfl) q5 _
     (Tropic.spot_intro q10 q222 12 q5 27 rfl rfl) q1754 (Tropic.Step.cmp_link _ _ _ _ q1697 q1608) (Tropic.Mag.rootMark q10 q11))) (@Tropic.checked q10 q222 _ 27 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q1756 :) :);
     have q1758 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q222 18 q217 27 rfl rfl) q1757 :); have q1765 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15))) q1654 (Tropic.Pack.spot
     (Nat.pow 27 12)) q1694 :); have q1766 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q1764) _ q1765 :); have q1804 := (fun (q1767 : Tropic.Promo q10 true q6 a) => have q1770 := (Tropic.Step.cmp_link _ q11 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q1767) q1608 :); have q1775 := (fun (q1769 : Tropic.Cmp q10 q11 q22 q16) => have q1771 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q222 19 a 27 rfl rfl) _ _
     (Tropic.spot_intro q10 q222 1 q16 27 rfl rfl) ma q1770 (@Tropic.Mag.forceMark q10 q222 q12 q3 _ (Tropic.spot_intro q10 q222 0 q22 27 rfl rfl) _ (@Tropic.Mag.plus q10 q222 q12 _ q261 _ (@Tropic.Mag.weak q10 q222 q12 q11 q22 _
     (Tropic.spot_intro q10 q222 0 q22 27 rfl rfl) q16 _ (Tropic.spot_intro q10 q222 1 q16 27 rfl rfl) q1769 q62 (Tropic.Mag.twoMark q10 q12))) (@Tropic.checked q10 q222 _ 27 rfl (@Eq.refl Bool true))) :);
     have q1772 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q1771 2) _ (@Tropic.Mag.plus q10 q222 q12 _ (@Tropic.Mag.weak q10 q222 q12 q11 q25 _ (Tropic.spot_intro q10 q222 9 q25 27 rfl rfl) q7 _
     (Tropic.spot_intro q10 q222 11 q7 27 rfl rfl) (Classical.byContradiction q1606) (Tropic.Step.cmp_z _ _ _ _ q260) (Tropic.Mag.twoMark q10 q12)) _ (@Tropic.Mag.times q10 q222 q12 _ (@Tropic.Mag.weak q10 q222 q12 q11 q6 _
     (Tropic.spot_intro q10 q222 10 q6 27 rfl rfl) a _ (Tropic.spot_intro q10 q222 19 a 27 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q1767) q1608 (Tropic.Mag.twoMark q10 q12)) 2)) :); have q1773 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q261 _ q1610) _ q1772 :); have q1774 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q222 1 q16 27 rfl rfl) _ _ (Tropic.spot_intro q10 q222 9 q25 27 rfl rfl) q260 q214 _ q1773
     (@Tropic.checked q10 q222 _ 27 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q1774 :) :); have q1776 := (Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q10 q222 0 q22 27 rfl rfl) _ _
     (Tropic.spot_intro q10 q222 3 q3 27 rfl rfl) (Tropic.Step.cost_ub _ _ q1775) q62 (Tropic.Mag.twoMark q10 q236) :); have q1777 := (Tropic.Mag.plus _ _ _ _ q257 _ (Tropic.Mag.plus _ _ _ _ q1776 _ q238) :);
     have q1778 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q10 q222 0 q22 27 rfl rfl) _ q1777 (@Tropic.checked q10 q222 _ 27 rfl (@Eq.refl Bool true)) :); have q1779 := (Tropic.Mag.marked _ _ _ _ _
     (Tropic.spot_intro q10 q222 0 q22 27 rfl rfl) q1778 :); have q1780 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q236 _ q223) _ (Tropic.Mag.plus _ _ _ _ q1779 _ q243) :); have q1783 := (fun (q1768 : ¬Tropic.Cmp q10
     (Scale.v G) q3 q16) => have q1781 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q222 1 q16 27 rfl rfl) _ _ (Tropic.spot_intro q10 q222 3 q3 27 rfl rfl) q1768 q214 _ q1780 (@Tropic.checked q10 q222 _ 27 rfl
     (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q227 q1781) :) :); have q1784 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q3) (Classical.byContradiction q1783) :); have q1785 := (@Iff.mp _
     (¬Tropic.Cmp q10 (Scale.v G) q16 q14) (@Iff.refl _) q1784 :); have q1794 := (fun (q1787 : Tropic.Cmp q10 q11 q3 q12) => have q1788 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q10 q222 q12 _ (@Tropic.Mag.marked q10 q222 q12 q12 _
     (@Tropic.spot_intro q10 q222 13 _ 27 rfl rfl) (@Tropic.Mag.rootMark q10 q12)) _ (@Tropic.Mag.weak q10 q222 q12 q11 q12 _ (Tropic.spot_intro q10 q222 8 q12 27 rfl rfl) _ _ (@Tropic.spot_intro q10 q222 13 _ 27 rfl rfl)
     (@Tropic.Step.cost_lb q10 q12) q254 (Tropic.Mag.twoMark q10 q12))) _ (@Tropic.Mag.plus q10 q222 q12 _ (@Tropic.Mag.weak q10 q222 q12 q11 q22 _ (Tropic.spot_intro q10 q222 0 q22 27 rfl rfl) q3 _
     (Tropic.spot_intro q10 q222 3 q3 27 rfl rfl) (Tropic.Step.cost_ub _ _ q1775) q62 (Tropic.Mag.twoMark q10 q12)) _ (@Tropic.Mag.weak q10 q222 q12 q11 q3 _ (Tropic.spot_intro q10 q222 3 q3 27 rfl rfl) q12 _
     (Tropic.spot_intro q10 q222 8 q12 27 rfl rfl) q1787 (Tropic.Step.cmp_link _ q11 _ _ q235 q214) (Tropic.Mag.twoMark q10 q12))) :); have q1789 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q10 q222 0 q22 27 rfl rfl) _ q1788
     (@Tropic.checked q10 q222 _ 27 rfl (@Eq.refl Bool true)) :); have q1790 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q222 19 a 27 rfl rfl) _ _ (Tropic.spot_intro q10 q222 1 q16 27 rfl rfl) ma q1770 q1789 :);
     have q1791 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q1790 2) _ (@Tropic.Mag.plus q10 q222 q12 _ (@Tropic.Mag.weak q10 q222 q12 q11 q25 _ (Tropic.spot_intro q10 q222 9 q25 27 rfl rfl) q7 _
     (Tropic.spot_intro q10 q222 11 q7 27 rfl rfl) (Classical.byContradiction q1606) (Tropic.Step.cmp_z _ _ _ _ q260) (Tropic.Mag.twoMark q10 q12)) _ (@Tropic.Mag.times q10 q222 q12 _ (@Tropic.Mag.weak q10 q222 q12 q11 q6 _
     (Tropic.spot_intro q10 q222 10 q6 27 rfl rfl) a _ (Tropic.spot_intro q10 q222 19 a 27 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q1767) q1608 (Tropic.Mag.twoMark q10 q12)) 2)) :); have q1792 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q261 _ q1610) _ q1791 :); have q1793 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q222 1 q16 27 rfl rfl) _ _ (Tropic.spot_intro q10 q222 9 q25 27 rfl rfl) q260 q214 _ q1792
     (@Tropic.checked q10 q222 _ 27 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q1793 :) :); have q1795 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q222 8 q12 27 rfl rfl) q1794 :); have q1800 := (fun
     (q1786 : ¬Tropic.Promo q10 true q3 q14) => have q1796 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q222 7 q14 27 rfl rfl) q1786 :); have q1797 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 8))) q1795 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) q1796 :); have q1798 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q222 _ q3 _ q251) _ q1797 :); (Tropic.Lin.finish q10 q222 true q3 true
     (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.spot_intro q10 q222 3 q3 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))))) q1798 0 (@Tropic.checked q10 q222 _ 27 rfl
     (@Eq.refl Bool true)) q1639 :) :); have q1801 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q1800) :); have q1802 := (Tropic.Step.cmp_link _ q11 _ _ q1801 (Tropic.Step.cmp_link _ q11 _ _ q235 q214) :);
     have q1803 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q222 7 q14 27 rfl rfl) _ _ (Tropic.spot_intro q10 q222 1 q16 27 rfl rfl) q1785 q1802 _ (@Tropic.Mag.plus q10 q222 _ _ (@Tropic.Mag.plus q10 q222 _ _
     (@Tropic.Mag.ofUnit q10 q222 _ _ (Tropic.Mag.negUnit _ _ _ q223)) _ (@Tropic.Mag.scaleLB q10 q222 _ q3 _ (Tropic.spot_intro q10 q222 0 q22 27 rfl rfl))) _ (@Tropic.Mag.plus q10 q222 _ _ (@Tropic.Mag.weak q10 q222 _ q11 q22 _
     (Tropic.spot_intro q10 q222 0 q22 27 rfl rfl) q3 _ (Tropic.spot_intro q10 q222 3 q3 27 rfl rfl) (Tropic.Step.cost_ub _ _ q1775) q62 (Tropic.Mag.twoMark q10 (Scale.v G))) _ (@Tropic.Mag.weak q10 q222 _ q11 q3 _
     (Tropic.spot_intro q10 q222 3 q3 27 rfl rfl) q14 _ (Tropic.spot_intro q10 q222 7 q14 27 rfl rfl) q1801 (Tropic.Step.cmp_link _ q11 _ _ q235 q214) (Tropic.Mag.twoMark q10 (Scale.v G))))) (@Tropic.checked q10 q222 _ 27 rfl
     (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q1803 :) :); have q1805 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q222 19 a 27 rfl rfl) q1804 :); have q1806 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 19))) q1805 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 18))) q1758 :); have q1816 := (fun (q1761 : ¬Tropic.Cmp q10 q11 q6 q218) => have q1807 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q10 q222 20 q218 27 rfl rfl) q1761 :); have q1810 := (Tropic.Lin.plus q10 q222 true q6 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 20))) q1807 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 23))) q1809 :);
     have q1811 := (Tropic.Lin.plus _ _ _ _ _ q1766 _ (Tropic.Lin.plus _ _ _ _ _ q1806 _ q1810) :); (Tropic.Lin.finish q10 q222 true q6 true (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.spot_intro q10 q222 10 q6 27 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 14)) (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 18)) (Tropic.Pack.spot (Nat.pow 27 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 27 20)) (Tropic.Pack.spot (Nat.pow 27 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 21)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 17)) (Tropic.Pack.spot (Nat.pow 27 21)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 22)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 23)) (Tropic.Pack.spot (Nat.pow 27 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10)))))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15))) (Tropic.Pack.spot (Nat.pow 27 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 19))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 18)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 23)))))) q1811 0 (@Tropic.checked q10 q222 _ 27 rfl (@Eq.refl Bool true)) q1814 :) :);
     have q1817 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1816) q1608 :); have q1819 := (fun (q1760 : Tropic.Cmp q10 q11 q6 q221) => Tropic.Step.cmp_link _ _ _ _ q1760 q1608 (Tropic.Op.maxComp q10 a q220 q1817) :);
     have q1820 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q222 25 q221 27 rfl rfl) q1819 :); have q1821 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 25))) q1820 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 23))) q1809 :); have q1824 := (fun (q1646 : Tropic.Good q10 false false a) => have q1696 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro q10 q222 19 a 27 rfl rfl)
     (Tropic.Step.of_zero q10 a false q1646) :); have q1759 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 19)) q1696 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 18))) q1758 :); have q1822 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ q1652 _ q1695) _ (Tropic.Lin.plus _ _ _ _ _ q1759 _ q1821) :); (Tropic.Lin.finish q10 q222 true q6 true (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.spot_intro q10 q222 10 q6 27 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 14)) (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 18)) (Tropic.Pack.spot (Nat.pow 27 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 17)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 27 24)) (Tropic.Pack.spot (Nat.pow 27 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 25)) (Tropic.Pack.spot
     (Nat.pow 27 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 21)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 17)) (Tropic.Pack.spot (Nat.pow 27 21))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 22)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 23)) (Tropic.Pack.spot (Nat.pow 27 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))))))) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15))) 2) (Tropic.Pack.spot (Nat.pow 27 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 19)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 18))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 23)))))) q1822 0 (@Tropic.checked q10 q222 _ 27 rfl (@Eq.refl Bool true)) q1814 :) :);
     have q1825 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q222 10 q6 27 rfl rfl) _ _ (Tropic.spot_intro q10 q222 20 q218 27 rfl rfl) (Classical.byContradiction q1816) q1608 (Tropic.Mag.rootMark q10 q11) :);
     have q1832 := (Tropic.Step.of_zero _ q221 true (Tropic.Op.maxComp q10 a q220 q1817) :); have q1833 := (Tropic.Lin.ofGood q10 q222 true q218 true q221 (Tropic.Pack.spot (Nat.pow 27 25))
     (Tropic.spot_intro q10 q222 25 q221 27 rfl rfl) q1832 :); have q1838 := (fun (q1835 : Tropic.Good q10 true true q218) => have q1836 := (Tropic.Step.sign_zero _ q218 (Tropic.Op.maxX q10 a q220) q1835 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q1816) q1608 q1836 :) :); have q1840 := (fun (q1826 : ¬Tropic.Cmp q10 q11 q218 a) => have q1830 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q10 q222 19 a 27 rfl rfl) q1826 :);
     have q1831 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 19)) q1830 2 :); have q1834 := (Tropic.Lin.plus q10 q222 true q218 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 19)) 2) q1831 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 25))) q1833 :); (Tropic.Lin.finish q10 q222 true q218 true (Tropic.Pack.spot (Nat.pow 27 20)) (Tropic.spot_intro q10 q222 20 q218 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 24)) (Tropic.Pack.spot (Nat.pow 27 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 27 20)) (Tropic.Pack.spot (Nat.pow 27 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 21))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 25)) (Tropic.Pack.spot (Nat.pow 27 24)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 21)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 19)) 2) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 25))))) (Tropic.Lin.plus _ _ _ _ _ q1829 _ q1834) 0 (@Tropic.checked q10 q222 _ 27 rfl (@Eq.refl Bool true)) q1838 :) :); have q1841 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q222 20 q218 27 rfl rfl) _ _
     (Tropic.spot_intro q10 q222 19 a 27 rfl rfl) (Classical.byContradiction q1840) q1817 (Tropic.Mag.rootMark q10 q11) :); have q1842 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q222 19 a 27 rfl rfl) _ _
     (Tropic.spot_intro q10 q222 10 q6 27 rfl rfl) q1645 q1824 _ (Tropic.Mag.plus _ _ _ _ q1825 _ q1841) (@Tropic.checked q10 q222 _ 27 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q1842 :) :);
     have q1844 := (Tropic.Step.of_zero q10 q12 true (Classical.byContradiction q1843) :); have q1845 := (fun (q253 : Tropic.Promo q10 true q16 q12) => Tropic.Step.promo_sign _ _ _ _ q253 q1844 :);
     have q1846 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q222 8 q12 27 rfl rfl) q1845 :); have q1847 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q252) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 8))) q1846 :); have q1851 := (fun (q250 : ¬Tropic.Promo q10 true q16 q14) => have q1848 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q222 7 q14 27 rfl rfl) q250 :); have q1849 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) q1848 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))) q231 :); (Tropic.Lin.finish q10 q222 true q16 true (Tropic.Pack.spot (Nat.pow 27 1))
     (Tropic.spot_intro q10 q222 1 q16 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 1)) 2))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))))) (Tropic.Lin.plus _ _ _ _ _ q1847 _ q1849) 1 (@Tropic.checked q10 q222 _ 27 rfl (@Eq.refl Bool true)) (Tropic.Step.pos_one q10) :) :);
     have q1852 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q1851) :); have q1859 := (fun (q1857 : Tropic.Cmp q10 q11 q3 q12) => Tropic.Step.cmp_link _ _ _ _ q1857 (Tropic.Step.cmp_link _ q11 _ _ q235 q214)
     (Classical.byContradiction q1843) :); have q1860 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q222 8 q12 27 rfl rfl) q1859 :); have q1865 := (fun (q1856 : ¬Tropic.Promo q10 true q3 q14) =>
     have q1861 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q222 7 q14 27 rfl rfl) q1856 :); have q1862 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))) q1860 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 7))) q1861 :); have q1863 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q222 _ q3 _ q251) _ q1862 :); (Tropic.Lin.finish q10 q222 true q3 true (Tropic.Pack.spot (Nat.pow 27 3))
     (Tropic.spot_intro q10 q222 3 q3 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))))) q1863 0 (@Tropic.checked q10 q222 _ 27 rfl (@Eq.refl Bool true)) q1639 :) :);
     have q1866 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q1865) :); have q1867 := (Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q10 q222 3 q3 27 rfl rfl) _ _ (Tropic.spot_intro q10 q222 7 q14 27 rfl rfl) q1866
     (Tropic.Step.cmp_link _ q11 _ _ q235 q214) (Tropic.Mag.twoMark q10 (Scale.v G)) :); have q1870 := (fun (q225 : ¬Tropic.Cmp q10 q11 q22 q16) => have q239 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q10 q222 _ q11 q22 _
     (Tropic.spot_intro q10 q222 0 q22 27 rfl rfl) q3 _ (Tropic.spot_intro q10 q222 3 q3 27 rfl rfl) (@Tropic.Step.cost_ub q10 q3 q225) q62 (@Tropic.Mag.twoMark q10 _)) _ q238 :); have q240 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q10 q222 _ _ (Tropic.Mag.negUnit _ _ _ q223)) _ q239 :); have q241 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q10 q222 0 q22 27 rfl rfl) _ q240 (@Tropic.checked q10 q222 _ 27 rfl rfl) :);
     have q242 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q10 q222 0 q22 27 rfl rfl) q241 :); have q244 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q222 _ _ q223) _ (Tropic.Mag.plus _ _ _ _ q242 _ q243) :); have q247 := (fun
     (q226 : ¬Tropic.Cmp q10 (Scale.v G) q3 q16) => have q245 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q222 1 q16 27 rfl rfl) _ _ (Tropic.spot_intro q10 q222 3 q3 27 rfl rfl) q226 q214 _ q244
     (@Tropic.checked q10 q222 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q227 q245) :) :); have q248 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q3) (Classical.byContradiction q247) :); have q249 := (@Iff.mp _
     (¬Tropic.Cmp q10 (Scale.v G) q16 q14) (@Iff.refl _) q248 :); have q1855 := (Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q10 q222 0 q22 27 rfl rfl) _ _ (Tropic.spot_intro q10 q222 3 q3 27 rfl rfl) (Tropic.Step.cost_ub _ _ q225) q62
     (Tropic.Mag.twoMark q10 (Scale.v G)) :); have q1868 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q1853 _ q1854) _ (Tropic.Mag.plus _ _ _ _ q1855 _ q1867) :); have q1869 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q10 q222 7 q14 27 rfl rfl) _ _ (Tropic.spot_intro q10 q222 1 q16 27 rfl rfl) q249 (Tropic.Step.cmp_link _ q11 _ _ q1852 q214) _ q1868 (@Tropic.checked q10 q222 _ 27 rfl (@Eq.refl Bool true)) :);
     (Tropic.Mag.finish _ _ q1869 :) :); have q1871 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q222 0 q22 27 rfl rfl) _ _ (Tropic.spot_intro q10 q222 1 q16 27 rfl rfl) (Classical.byContradiction q1870) q62
     (Tropic.Mag.rootMark q10 q11) :); have q1872 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q10 _ 0 q22 27 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q224 _ q1871) (@Tropic.checked q10 q222 _ 27 rfl (@Eq.refl Bool true)) :);
     have q1873 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q222 2 q18 27 rfl rfl) _ _ (Tropic.spot_intro q10 q222 1 q16 27 rfl rfl) (And.right (QS_cmp 503000000)) q58 q1872 :); have q1874 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q10 _ 1 q16 27 rfl rfl) _ _ (@Tropic.spot_intro q10 _ 2 q18 27 rfl rfl) q66 q214 _ q1873 (@Tropic.checked q10 q222 _ 27 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q1874 :)
   have q1876 := Ray.displacement q164 (Classical.byContradiction q212) (Classical.byContradiction q1875)
   have q1878 := fun (q36 : Tropic.Cmp q10 q12 q16 q26) => Iff.mp (@Iff.refl _) q1876 (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q36)
   have q1880 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q31 7 q27 15 rfl rfl) _ _ (Tropic.spot_intro q10 q31 8 q7 15 rfl rfl) _ _ (Tropic.spot_intro q10 q31 9 q4 15 rfl rfl) (Tropic.Op.subRow q10 q4 q7)
   have q1881 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q31 _ (@Tropic.Lin.radd q10 q31 q28 _ (@Tropic.spot_intro q10 q31 10 q28 15 rfl rfl) q7 _ (Tropic.spot_intro q10 q31 8 q7 15 rfl rfl) q25 _
     (@Tropic.spot_intro q10 q31 11 q25 15 rfl rfl) (@Tropic.Op.subRow q10 q25 q7))) _ (@Tropic.Lin.rzNeg q10 q31 _ (@Tropic.Lin.radd q10 q31 q26 _ (Tropic.spot_intro q10 q31 6 q26 15 rfl rfl) q25 _
     (@Tropic.spot_intro q10 q31 11 q25 15 rfl rfl) q4 _ (Tropic.spot_intro q10 q31 9 q4 15 rfl rfl) (@Tropic.Op.subRow q10 q4 q25)))
   have q1882 := Tropic.Lin.ofZero _ _ false q27 _ (Tropic.Lin.rzPlus _ _ _ q1880 _ q1881)
   have q1895 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q10 q31 3 q16 15 rfl rfl)
   have q1896 := Tropic.Mag.ofUnit _ _ q12 _ (Tropic.Mag.negUnit _ _ _ q1895)
   have q1905 := Tropic.Lin.ofZero _ _ true q16 _ (@Tropic.Lin.rzPlus q10 q31 _ (@Tropic.Lin.rscale q10 q31 _ _ (@Tropic.spot_intro q10 q31 12 _ 15 rfl rfl) q16 _ (Tropic.spot_intro q10 q31 3 q16 15 rfl rfl) 1 2
     (@Tropic.Op.castRow q10 2)) _ (@Tropic.Lin.radd q10 q31 q30 _ (@Tropic.spot_intro q10 q31 13 q30 15 rfl rfl) q3 _ (Tropic.spot_intro q10 q31 2 q3 15 rfl rfl) _ _ (@Tropic.spot_intro q10 q31 12 _ 15 rfl rfl)
     (@Tropic.Op.subRow q10 _ q3)))
   have q1907 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q10 q31 13 q30 15 rfl rfl) q138
   have q1910 := fun (q1904 : ¬Tropic.Promo q10 true q16 q3) => have q1906 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q31 2 q3 15 rfl rfl) q1904 :); have q1908 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 15 2))) q1906 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))) q1907 :);
     (Tropic.Lin.finish q10 q31 true q16 true (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.spot_intro q10 q31 3 q16 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 12)) 1)
        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 3)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 15 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))))) (Tropic.Lin.plus _ _ _ _ _ q1905 _ q1908) 1 (@Tropic.checked q10 q31 _ 15 rfl
        (@Eq.refl Bool true)) (Tropic.Step.pos_one q10) :)
   have q1911 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q1910)
   have q1912 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q31 2 q3 15 rfl rfl) _ _ (Tropic.spot_intro q10 q31 3 q16 15 rfl rfl) (And.left (QS_cmp 503000000)) (Tropic.Step.cmp_link _ q11 _ _ q1911 q21) q237
   have q1916 := Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q10 q31 2 q3 15 rfl rfl) _ _ (Tropic.spot_intro q10 q31 4 q22 15 rfl rfl) (Tropic.Step.cost_lb q10 q3) (Tropic.Step.cmp_link _ q11 _ _ q1911 q21)
     (Tropic.Mag.twoMark q10 q236)
   have q1924 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q10 q31 12 2 15 rfl rfl) _ _ (Tropic.spot_intro q10 q31 3 q16 15 rfl rfl) _ _ (Tropic.Op.castRow q10 2)
   have q1925 := Tropic.Lin.rzPlus _ _ _ q1924 _ (@Tropic.Lin.rzPlus q10 q31 _ (@Tropic.Lin.radd q10 q31 q30 _ (Tropic.spot_intro q10 q31 13 q30 15 rfl rfl) q3 _ (Tropic.spot_intro q10 q31 2 q3 15 rfl rfl) _ _
     (Tropic.spot_intro q10 q31 12 2 15 rfl rfl) (@Tropic.Op.subRow q10 _ q3)) _ (@Tropic.Lin.radd q10 q31 q14 _ (@Tropic.spot_intro q10 q31 0 q14 15 rfl rfl) q12 _ (@Tropic.spot_intro q10 q31 1 q12 15 rfl rfl) q3 _
     (Tropic.spot_intro q10 q31 2 q3 15 rfl rfl) (Tropic.Op.subRow q10 q3 q12)))
   have q1931 := fun (q1929 : ¬Tropic.Good q10 true false q16) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q1929)
   have q1932 := Tropic.Lin.ofGood _ _ _ q30 _ _ _ (Tropic.spot_intro q10 q31 3 q16 15 rfl rfl) (Classical.byContradiction q1931)
   have q1933 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 3)) q1932 2
   have q1934 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q31 _ q30 _ q1925) _ q1933
   have q1937 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q31 _ q1924) _ (@Tropic.Lin.rzNeg q10 q31 _ (@Tropic.Lin.radd q10 q31 q30 _ (Tropic.spot_intro q10 q31 13 q30 15 rfl rfl) q3 _ (Tropic.spot_intro q10 q31 2 q3 15 rfl rfl) _ _
     (Tropic.spot_intro q10 q31 12 2 15 rfl rfl) (@Tropic.Op.subRow q10 _ q3)))
   have q1949 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q1910)
   have q1970 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q1895)
   have q1971 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q10 q31 4 q22 15 rfl rfl)
   have q1994 := fun (q1 : ¬AlmostEq q3 q4 q7) => have q1885 := (fun (q1884 : ¬Tropic.Cmp q10 q3 q16 q27) => q1 (@Iff.mpr _ _ (@Iff.refl _) q1884) :); have q1886 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1885) q21 :);
     have q1888 := (fun (q1883 : Tropic.Cmp q10 q11 q27 q28) => have q1887 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q31 10 q28 15 rfl rfl) _ _ (Tropic.spot_intro q10 q31 3 q16 15 rfl rfl) q1591
     (Tropic.Step.cmp_link _ _ _ _ q1883 q1886) _ (@Tropic.Mag.plus q10 q31 q3 _ (@Tropic.Mag.weak q10 q31 q3 q3 q16 _ (Tropic.spot_intro q10 q31 3 q16 15 rfl rfl) q27 _ (Tropic.spot_intro q10 q31 7 q27 15 rfl rfl)
     (Classical.byContradiction q1885) q21 (@Tropic.Mag.rootMark q10 q3)) _ (@Tropic.Mag.weak q10 q31 q3 q11 q27 _ (Tropic.spot_intro q10 q31 7 q27 15 rfl rfl) q28 _ (Tropic.spot_intro q10 q31 10 q28 15 rfl rfl) q1883 q1886
     (@Tropic.Mag.twoMark q10 q3))) (@Tropic.checked q10 q31 _ 15 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q1887 :) :); have q1889 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q10 q31 10 q28 15 rfl rfl) q1888 :); have q1893 := (fun (q1879 : ¬Tropic.Cmp q10 q11 q27 q26) => have q1890 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q10 q31 6 q26 15 rfl rfl) q1879 :);
     have q1891 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 10)) q1889 (Tropic.Pack.spot (Nat.pow 15 6)) q1890 :); (Tropic.Lin.finish q10 q31 false q27 false (Tropic.Pack.spot (Nat.pow 15 7))
     (Tropic.spot_intro q10 q31 7 q27 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11))))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.Pack.spot
     (Nat.pow 15 6)))) (Tropic.Lin.plus _ _ _ _ _ q1882 _ q1891) 0 (@Tropic.checked q10 q31 _ 15 rfl (@Eq.refl Bool true)) q1886 :) :); have q1894 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1893) q1886 :);
     have q1900 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q31 7 q27 15 rfl rfl) _ _ (Tropic.spot_intro q10 q31 6 q26 15 rfl rfl) (Classical.byContradiction q1893) q1886 (Tropic.Mag.twoMark q10 q12) :); have q1902 := (fun
     (q35 : Tropic.Cmp q10 q11 q22 q16) => have q1897 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q31 4 q22 15 rfl rfl) _ _ (Tropic.spot_intro q10 q31 3 q16 15 rfl rfl) q35 q62 (Tropic.Mag.twoMark q10 q12) :);
     have q1898 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q10 q31 4 q22 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q1896 _ q1897) (@Tropic.checked q10 q31 _ 15 rfl (@Eq.refl Bool true)) :); have q1899 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q10 q31 3 q16 15 rfl rfl) _ _ (Tropic.spot_intro q10 q31 7 q27 15 rfl rfl) (Classical.byContradiction q1885) q21 q1898 :); have q1901 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q10 q31 6 q26 15 rfl rfl) _ _ (Tropic.spot_intro q10 q31 3 q16 15 rfl rfl) q1878 q1894 _ (Tropic.Mag.plus _ _ _ _ q1899 _ q1900) (@Tropic.checked q10 q31 _ 15 rfl (@Eq.refl Bool true)) :);
     (Tropic.Mag.finish _ _ q1901 :) :); have q1903 := (Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q10 q31 4 q22 15 rfl rfl) _ _ (Tropic.spot_intro q10 q31 2 q3 15 rfl rfl) (Tropic.Step.cost_ub _ _ q1902) q62
     (Tropic.Mag.twoMark q10 q236) :); have q1913 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q31 _ _ (@Tropic.Mag.negUnit q10 q31 _ (@Tropic.Mag.ofOne q10 q31 _ (Tropic.spot_intro q10 q31 3 q16 15 rfl rfl)))) _
     (Tropic.Mag.plus _ _ _ _ q1903 _ q1912) :); have q1914 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q10 q31 4 q22 15 rfl rfl) _ q1913 (@Tropic.checked q10 q31 _ 15 rfl (@Eq.refl Bool true)) :);
     have q1915 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q10 q31 4 q22 15 rfl rfl) q1914 :); have q1917 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q31 _ _ (@Tropic.Mag.ofOne q10 q31 _
     (Tropic.spot_intro q10 q31 3 q16 15 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q1915 _ q1916) :); have q1920 := (fun (q15 : ¬Tropic.Cmp q10 (Scale.v G) q3 q16) => have q1918 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q10 q31 3 q16 15 rfl rfl) _ _ (Tropic.spot_intro q10 q31 2 q3 15 rfl rfl) q15 q21 _ q1917 (@Tropic.checked q10 q31 _ 15 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q34 q1918) :) :); have q1921 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q3) (Classical.byContradiction q1920) :); have q1922 := (@Iff.mp _ (¬Tropic.Cmp q10 (Scale.v G) q16 q14) (@Iff.refl _) q1921 :);
     have q1943 := (fun (q1938 : Tropic.Cmp q10 q11 q3 q16) => have q1939 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q10 q31 4 q22 15 rfl rfl) _ (@Tropic.Mag.plus q10 q31 q11 _ (@Tropic.Mag.ofUnit q10 q31 q11 _
     (Tropic.Mag.negUnit _ _ _ q1895)) _ (@Tropic.Mag.plus q10 q31 q11 _ (@Tropic.Mag.weak q10 q31 q11 q11 q22 _ (Tropic.spot_intro q10 q31 4 q22 15 rfl rfl) q3 _ (Tropic.spot_intro q10 q31 2 q3 15 rfl rfl)
     (Tropic.Step.cost_ub _ _ q1902) q62 (Tropic.Mag.rootMark q10 q11)) _ (@Tropic.Mag.weak q10 q31 q11 q11 q3 _ (Tropic.spot_intro q10 q31 2 q3 15 rfl rfl) q16 _ (Tropic.spot_intro q10 q31 3 q16 15 rfl rfl) q1938
     (Tropic.Step.cmp_link _ q11 _ _ q1911 q21) (Tropic.Mag.rootMark q10 q11)))) (@Tropic.checked q10 q31 _ 15 rfl (@Eq.refl Bool true)) :); have q1940 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q10 q31 4 q22 15 rfl rfl) q1939 :);
     have q1941 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q11 _ q1895) _ q1940 :); have q1942 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q31 3 q16 15 rfl rfl) _ _
     (Tropic.spot_intro q10 q31 4 q22 15 rfl rfl) q1902 q21 _ q1941 (@Tropic.checked q10 q31 _ 15 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q1942 :) :); have q1944 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q10 q31 3 q16 15 rfl rfl) q1943 :); have q1945 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) q1944 2 :); have q1951 := (fun (q1936 : ¬Tropic.Cmp q10 q11 q3 q30) =>
     have q1946 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q10 q31 13 q30 15 rfl rfl) q1936 :); have q1947 := (Tropic.Lin.plus _ _ _ _ _ q1945 (Tropic.Pack.spot (Nat.pow 15 13)) q1946 :);
     have q1948 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q3 _ q1937) _ q1947 :); (Tropic.Lin.finish q10 q31 true q3 true (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.spot_intro q10 q31 2 q3 15 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 3)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 3))) 2) (Tropic.Pack.spot (Nat.pow 15 13)))) q1948 0 (@Tropic.checked q10 q31 _ 15 rfl (@Eq.refl Bool true)) q1949 :) :); have q1952 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q31 2 q3 15 rfl rfl) _ _
     (Tropic.spot_intro q10 q31 13 q30 15 rfl rfl) (Classical.byContradiction q1951) (Tropic.Step.cmp_link _ q11 _ _ q1911 q21) (Tropic.Mag.twoMark q10 q12) :); have q1953 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1951)
     (Tropic.Step.cmp_link _ q11 _ _ q1911 q21) :); have q1966 := (fun (q1964 : Tropic.Good q10 true false q30) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1951) (Tropic.Step.cmp_link _ q11 _ _ q1911 q21)
     (Tropic.Step.sign_zero _ _ q1964 q138) :); have q1974 := (fun (q1927 : ¬Tropic.Good q10 false false q12) => have q1960 := (fun (q1935 : Tropic.Cmp q10 q11 q30 q12) => have q1954 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q10 q31 13 q30 15 rfl rfl) _ _ (Tropic.spot_intro q10 q31 1 q12 15 rfl rfl) q1935 q1953 (Tropic.Mag.twoMark q10 q12) :); have q1955 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q10 q31 q12 q11 q12 _
     (Tropic.spot_intro q10 q31 1 q12 15 rfl rfl) _ _ (@Tropic.spot_intro q10 q31 14 _ 15 rfl rfl) (@Tropic.Step.cost_lb q10 q12) q1927 (Tropic.Mag.twoMark q10 q12)) _ (Tropic.Mag.plus _ _ _ _ q1952 _ q1954) :);
     have q1956 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q10 q31 q12 _ (@Tropic.Mag.weak q10 q31 q12 q11 q22 _ (Tropic.spot_intro q10 q31 4 q22 15 rfl rfl) q3 _ (Tropic.spot_intro q10 q31 2 q3 15 rfl rfl)
     (Tropic.Step.cost_ub _ _ q1902) q62 (Tropic.Mag.twoMark q10 q12)) _ (@Tropic.Mag.marked q10 q31 q12 q12 _ (@Tropic.spot_intro q10 q31 14 _ 15 rfl rfl) (@Tropic.Mag.rootMark q10 q12))) _ q1955 :);
     have q1957 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q10 q31 4 q22 15 rfl rfl) _ q1956 (@Tropic.checked q10 q31 _ 15 rfl (@Eq.refl Bool true)) :); have q1958 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q10 q31 3 q16 15 rfl rfl) _ _ (Tropic.spot_intro q10 q31 7 q27 15 rfl rfl) (Classical.byContradiction q1885) q21 q1957 :); have q1959 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q10 q31 6 q26 15 rfl rfl) _ _ (Tropic.spot_intro q10 q31 3 q16 15 rfl rfl) q1878 q1894 _ (Tropic.Mag.plus _ _ _ _ q1958 _ q1900) (@Tropic.checked q10 q31 _ 15 rfl (@Eq.refl Bool true)) :);
     (Tropic.Mag.finish _ _ q1959 :) :); have q1961 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q31 1 q12 15 rfl rfl) q1960 :); have q1968 := (fun (q1928 : ¬Tropic.Promo q10 true q30 q14) =>
     have q1962 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q31 0 q14 15 rfl rfl) q1928 :); have q1963 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) q1961 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 15 0))) q1962 :); (Tropic.Lin.finish q10 q31 true q30 false (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.spot_intro q10 q31 13 q30 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 3)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 15 13)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 15 2)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 3)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))))
     (Tropic.Lin.plus _ _ _ _ _ q1934 _ q1963) 0 (@Tropic.checked q10 q31 _ 15 rfl (@Eq.refl Bool true)) q1966 :) :); have q1969 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q1968) :); have q1972 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q1970 _ q1971) _ (@Tropic.Mag.plus q10 q31 _ _ (@Tropic.Mag.weak q10 q31 _ q11 q22 _ (Tropic.spot_intro q10 q31 4 q22 15 rfl rfl) q3 _ (Tropic.spot_intro q10 q31 2 q3 15 rfl rfl)
     (Tropic.Step.cost_ub _ _ q1902) q62 (Tropic.Mag.twoMark q10 (Scale.v G))) _ (@Tropic.Mag.plus q10 q31 _ _ (@Tropic.Mag.weak q10 q31 _ q11 q3 _ (Tropic.spot_intro q10 q31 2 q3 15 rfl rfl) q30 _
     (Tropic.spot_intro q10 q31 13 q30 15 rfl rfl) (Classical.byContradiction q1951) (Tropic.Step.cmp_link _ q11 _ _ q1911 q21) (Tropic.Mag.twoMark q10 (Scale.v G))) _ (@Tropic.Mag.weak q10 q31 _ q11 q30 _
     (Tropic.spot_intro q10 q31 13 q30 15 rfl rfl) q14 _ (Tropic.spot_intro q10 q31 0 q14 15 rfl rfl) q1969 q1953 (Tropic.Mag.twoMark q10 (Scale.v G))))) :); have q1973 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q10 q31 0 q14 15 rfl rfl) _ _ (Tropic.spot_intro q10 q31 3 q16 15 rfl rfl) q1922 (Tropic.Step.cmp_link _ q11 _ _ q1969 q1953) _ q1972 (@Tropic.checked q10 q31 _ 15 rfl (@Eq.refl Bool true)) :);
     (Tropic.Mag.finish _ _ q1973 :) :); have q1975 := (Tropic.Step.of_zero q10 q12 true (Classical.byContradiction q1974) :); have q1976 := (fun (q1926 : Tropic.Promo q10 true q16 q12) => Tropic.Step.promo_sign _ _ _ _ q1926 q1975 :);
     have q1977 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q31 1 q12 15 rfl rfl) q1976 :); have q1978 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q1925) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 1))) q1977 :); have q1982 := (fun (q1923 : ¬Tropic.Promo q10 true q16 q14) => have q1979 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q31 0 q14 15 rfl rfl) q1923 :); have q1980 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))) q1907 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q1979 :); (Tropic.Lin.finish q10 q31 true q16 true (Tropic.Pack.spot (Nat.pow 15 3))
     (Tropic.spot_intro q10 q31 3 q16 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 15 3)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))) (Tropic.Lin.plus _ _ _ _ _ q1978 _ q1980) 1 (@Tropic.checked q10 q31 _ 15 rfl (@Eq.refl Bool true)) (Tropic.Step.pos_one q10) :) :);
     have q1983 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q1982) :); have q1986 := (fun (q13 : Tropic.Promo q10 true q3 q14) => have q1984 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q1970 _ q1971) _
     (@Tropic.Mag.plus q10 q31 _ _ (@Tropic.Mag.weak q10 q31 _ q11 q22 _ (Tropic.spot_intro q10 q31 4 q22 15 rfl rfl) q3 _ (Tropic.spot_intro q10 q31 2 q3 15 rfl rfl) (Tropic.Step.cost_ub _ _ q1902) q62 (Tropic.Mag.twoMark q10
     (Scale.v G))) _ (@Tropic.Mag.weak q10 q31 _ q11 q3 _ (Tropic.spot_intro q10 q31 2 q3 15 rfl rfl) q14 _ (Tropic.spot_intro q10 q31 0 q14 15 rfl rfl) (@Tropic.Step.promo_cmp q10 q3 q14 _ q13) (Tropic.Step.cmp_link _ q11 _ _ q1911 q21)
     (Tropic.Mag.twoMark q10 (Scale.v G)))) :); have q1985 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q10 _ 0 q14 15 rfl rfl) _ _ (@Tropic.spot_intro q10 _ 3 _ 15 rfl rfl) q1922
     (Tropic.Step.cmp_link _ q11 _ _ q1983 q21) _ q1984 (@Tropic.checked q10 q31 _ 15 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q1985 :) :); have q1987 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q10 q31 0 q14 15 rfl rfl) q1986 :); have q1992 := (fun (q8 : ¬Tropic.Cmp q10 q11 q3 q12) => have q1988 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q31 1 q12 15 rfl rfl) q8 :);
     have q1989 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) q1988 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q1987 :); have q1990 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 _ _ q3 _
     (@Tropic.Lin.radd q10 _ _ _ (@Tropic.spot_intro q10 _ 0 _ 15 rfl rfl) q12 _ (@Tropic.spot_intro q10 _ 1 q12 15 rfl rfl) q3 _ (@Tropic.spot_intro q10 _ 2 q3 15 rfl rfl) (@Tropic.Op.subRow q10 q3 q12))) _ q1989 :);
     (Tropic.Lin.finish q10 q31 true q3 true (Tropic.Pack.spot (Nat.pow 15 2)) (@Tropic.spot_intro q10 _ 2 q3 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot
     (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))) q1990 0
     (@Tropic.checked q10 q31 _ 15 rfl (@Eq.refl Bool true)) q1949 :) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1992) (Tropic.Step.cmp_link _ q11 _ _ q1911 q21) (Classical.byContradiction q1974) :)
   exact Classical.byContradiction q1994)

end Deck
end OAI.NumberTheory.RankCircuits.XTR.Player
