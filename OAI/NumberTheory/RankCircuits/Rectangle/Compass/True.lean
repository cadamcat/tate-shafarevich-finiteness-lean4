-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Compass.Trim
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Hold

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open HX DeskTheory

namespace Boat
open Params
set_option linter.unusedSectionVars false
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime}
variable {s t : Slot} {a b : Mode}

variable {J : NSA.Obj.{0}}
variable (f : J ⟶ᵢ z.k.Gal ⟶ᵢ z.k.K) (l : z.L ⟶ᵢ J) (k : z.L ⟶ᵢ fixed ℤ)
variable (hp : z.Has p) (hs : z.Live s)

section
include hp hs

lemma plot_trim :
    z.Cruise (z.sail s s p .sep .sep (z.trim s p f l k)) (z.trim s p f l k) :=
  z.plot_sail hp hs hs z.valid_sep z.valid_sep (z.trim_preserves ..)

lemma bij_trim : (z.sail s s p .sep .sep (z.trim s p f l k)).Bijective := by
  have g := z.plot_trim f l k hp hs
  have h := z.plot_trim f l (z.antiskew k) hp hs
  have m := (z.model_hull hp hs z.valid_sep).idPlot
  have c := (g.comp h).eq m (z.trim_cancel ..)
  have e := z.trim_cancel f l (z.antiskew k) s p
  rw [show z.antiskew (z.antiskew k) = k by (suffices q0 : ∀ (capture : Type) (k : capture → ℤ), - -k = k from (by
                                                set_option backward.isDefEq.respectTransparency false in
                                                rename_i qi1 _
                                                let q4 := z.toParams
                                                let q11 := Arr q4.L (fixed ℤ)
                                                let q12 := antiskew q4 k
                                                have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q4.L q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                  (GermKit.U.standard Type) _ q4.L _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) q5
                                                  (@Transfer.tr_std q1 Type ℤ) :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :); have q21 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → q2
                                                  (q8.run i) → ℤ) (q10 : Rep q8.stage k q9) => have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (antiskew._proof_1 q4 k) _ (@Transfer.Prog.models_push _ _ _ q11 _ k _ q9
                                                  (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q8)) q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                  (GermKit.U.standard Type) _ q4.L _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (@Rep.reidx q1 _ _ _ q2 q3 q8) :); have q15 := (@Transfer.Prog.models_push q8.stage
                                                  ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ℤ) q11 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q4.L) q12 (fun i => ⟨PUnit.unit, q2 (q8.run i)⟩)
                                                  (fun i => -q9 i) q14 q13 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (antiskew._proof_1 q4 q12) _ q15 :); have q17 := (Transfer.tr_eq _ _ (antiskew q4 q12) _ _ _ q16 q10 :);
                                                  have q19 := (fun (q18 : ShelfModel.Sample) => q0 (q2 (q8.run q18)) (q9 q18) :); (Transfer.doneBase q8.stage _ (Transfer.finish _ _ q17 q19) :) :);
                                                  (Transfer.discharge _ _ q11 _ _ q7 q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q22 :)
                                                exact Transfer.doneClose _ _ q24); clear k bij_trim g h c e; intro capture k); simp] at e
  apply Hom.bijective_of_inverse (z.sail s s p .sep .sep (z.trim s p f l (z.antiskew k)))
  · intro; rw [← Hom.comp_apply,(h.comp g).eq m e,Hom.id_apply]
  · intro; rw [← Hom.comp_apply,c,Hom.id_apply]

end

open Classical in
/-- Gauge correction on separated mode. -/
def trueGlass (s : Slot) (p : HPrime) {J : NSA.Obj.{0}}
    (f : J ⟶ᵢ z.k.Gal ⟶ᵢ z.k.K) (l : z.L ⟶ᵢ J) (k : z.L ⟶ᵢ fixed ℤ) :
    (z.hull s p .sep).obj.Aut :=
  if h : z.Live s ∧ z.Has p then ⟨_,z.bij_trim f l k h.2 h.1⟩ else .refl _

include hp hs

lemma plot_trueGlass :
    z.Cruise (z.trueGlass s p f l k).hom (z.trim s p f l k) := by
  rw [trueGlass,dif_pos (And.intro hs hp)]
  exact z.plot_trim f l k hp hs

lemma fix_true {U L} (m : Marks (z.hull s p .sep) U L) (d : z.stern s .sep ≤ L)
    (h : (z.trim s p f l k).Sends L L) :
    (z.trueGlass s p f l k).hom.image U = U :=
  HX.Obj.Sub.eq_of_le_of_dim_ge ((z.plot_trueGlass f l k hp hs).paints.maps m m d h)
    ((z.trueGlass s p f l k).dim_image U).ge

lemma true_canon :
    (z.trueGlass s p f l k).hom.image (z.carry s p .canon .sep 1).range =
      (z.carry s p .canon .sep 1).range := by
  refine z.fix_true f l k hp hs (z.carry_one_range hp hs z.valid_canon z.valid_sep ?_)
    (z.stern_top hp hs z.valid_sep z.valid_canon)
    ((Wind.sends ..).mpr (z.trim_preserves ..))
  exact z.visa_one (by (suffices q0 : @LE.le ℤ _ (@Gauge.shift (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 1) (@Fin.instOfNat 3 Mode.canon._proof_1 (nat_lit 1))) 0)) (@Gauge.shift (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 0)
                          (@Fin.instOfNat 3 Mode.canon._proof_1 (nat_lit 0))) 0)) from (by
                           set_option backward.isDefEq.respectTransparency false in
                           have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                           have q2 := @Transfer.tr_std ShelfModel.Stage.first Gauge (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 1) _) 0)
                           have q3 := Transfer.Prog.models_push _ (fun ρ => Gauge) (fixed Gauge) _ Mode.sep _ (fun (i : ShelfModel.Sample) => @Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 1) _) 0) q1 q2
                           have q4 := Transfer.Prog.rep_read _ _ _ _ _ (Mode.shift._proof_1 Mode.sep) _ q3
                           have q5 := Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (Mode.shift Mode.sep) _ (fun (i : ShelfModel.Sample) => @Gauge.shift (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 1) _) 0)) q1 q4
                           have q6 := @Transfer.tr_std ShelfModel.Stage.first Gauge (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 0) _) 0)
                           have q7 := Transfer.Prog.models_push _ (fun ρ => Gauge) (fixed Gauge) _ Mode.canon _ (fun (i : ShelfModel.Sample) => @Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 0) _) 0) q1 q6
                           have q8 := Transfer.Prog.rep_read _ _ _ _ _ (Mode.shift._proof_1 Mode.canon) _ q7
                           have q9 := Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (Mode.shift Mode.canon) _ (fun (i : ShelfModel.Sample) => @Gauge.shift (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 0) _) 0)) q5 q8
                           have q10 := Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q9
                           exact Transfer.finish _ _ q10 (fun (q11 : ShelfModel.Sample) => q0))); decide) (
                                             z.berth_shape (by (suffices q0 : @LE.le (Fin 3) _ (@Gauge.shape (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 0) (@Fin.instOfNat 3 Mode.canon._proof_1 (nat_lit 0))) 0)) (@Gauge.shape (@Gauge.mk
                                                                  (@OfNat.ofNat (Fin 3) (nat_lit 1) (@Fin.instOfNat 3 Mode.canon._proof_1 (nat_lit 1))) 0)) from (by
                                                                   set_option backward.isDefEq.respectTransparency false in
                                                                   have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                                                   have q2 := @Transfer.tr_std ShelfModel.Stage.first Gauge (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 0) _) 0)
                                                                   have q3 := Transfer.Prog.models_push _ (fun ρ => Gauge) (fixed Gauge) _ Mode.canon _ (fun (i : ShelfModel.Sample) => @Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 0) _) 0) q1 q2
                                                                   have q4 := Transfer.Prog.rep_read _ _ _ _ _ (Mode.shape._proof_1 Mode.canon) _ q3
                                                                   have q5 := Transfer.Prog.models_push _ (fun ρ => Fin 3) (fixed (Fin 3)) _ (Mode.shape Mode.canon) _ (fun (i : ShelfModel.Sample) => @Gauge.shape (@Gauge.mk (@OfNat.ofNat
                                                                     (Fin 3) (nat_lit 0) _) 0)) q1 q4
                                                                   have q6 := @Transfer.tr_std ShelfModel.Stage.first Gauge (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 1) _) 0)
                                                                   have q7 := Transfer.Prog.models_push _ (fun ρ => Gauge) (fixed Gauge) _ Mode.sep _ (fun (i : ShelfModel.Sample) => @Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 1) _) 0) q1 q6
                                                                   have q8 := Transfer.Prog.rep_read _ _ _ _ _ (Mode.shape._proof_1 Mode.sep) _ q7
                                                                   have q9 := Transfer.Prog.models_push _ (fun ρ => Fin 3) (fixed (Fin 3)) _ (Mode.shape Mode.sep) _ (fun (i : ShelfModel.Sample) => @Gauge.shape (@Gauge.mk (@OfNat.ofNat
                                                                     (Fin 3) (nat_lit 1) _) 0)) q5 q8
                                                                   have q10 := Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q9
                                                                   exact Transfer.finish _ _ q10 (fun (q11 : ShelfModel.Sample) => q0))); decide) (by 
                                                                                        (suffices q0 : @LE.le ℤ _ (@Gauge.shift (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 1) (@Fin.instOfNat 3 Mode.canon._proof_1 (nat_lit 1))) 0))
                                                                                           (@Gauge.shift (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 0) (@Fin.instOfNat 3 Mode.canon._proof_1 (nat_lit 0))) 0)) from (by
                                                                                            set_option backward.isDefEq.respectTransparency false in
                                                                                            have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                                                                            have q2 := @Transfer.tr_std ShelfModel.Stage.first Gauge (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 1) _) 0)
                                                                                            have q3 := Transfer.Prog.models_push _ (fun ρ => Gauge) (fixed Gauge) _ Mode.sep _ (fun (i : ShelfModel.Sample) => @Gauge.mk (@OfNat.ofNat (Fin 3)
                                                                                              (nat_lit 1) _) 0) q1 q2
                                                                                            have q4 := Transfer.Prog.rep_read _ _ _ _ _ (Mode.shift._proof_1 Mode.sep) _ q3
                                                                                            have q5 := Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (Mode.shift Mode.sep) _ (fun (i : ShelfModel.Sample) => @Gauge.shift (@Gauge.mk
                                                                                              (@OfNat.ofNat (Fin 3) (nat_lit 1) _) 0)) q1 q4
                                                                                            have q6 := @Transfer.tr_std ShelfModel.Stage.first Gauge (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 0) _) 0)
                                                                                            have q7 := Transfer.Prog.models_push _ (fun ρ => Gauge) (fixed Gauge) _ Mode.canon _ (fun (i : ShelfModel.Sample) => @Gauge.mk (@OfNat.ofNat (Fin 3)
                                                                                              (nat_lit 0) _) 0) q1 q6
                                                                                            have q8 := Transfer.Prog.rep_read _ _ _ _ _ (Mode.shift._proof_1 Mode.canon) _ q7
                                                                                            have q9 := Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (Mode.shift Mode.canon) _ (fun (i : ShelfModel.Sample) => @Gauge.shift (@Gauge.mk
                                                                                              (@OfNat.ofNat (Fin 3) (nat_lit 0) _) 0)) q5 q8
                                                                                            have q10 := Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q9
                                                                                            exact Transfer.finish _ _ q10 (fun (q11 : ShelfModel.Sample) => q0))); decide) _)

end Boat
end OAI.NumberTheory.RankCircuits.Square
