-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Rebase.Gain

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

open OAI.NumberTheory.RankCircuits.HX.Obj

section
variable {G : Scale} {κ : Sig G} {C : HX G κ}
variable {I : NSA.Obj.{0}} [G.Small I]
variable {X Y Z : C.Obj}

def unplug (X : C.Obj) (i : I) :=
  Hom.id (Πₕ _ : I, X) + -((Hom.single _ i).comp (Hom.eval _ i))

/-- Switch off a selected column. -/
def plugOff (X Y : C.Obj) (i : I) :
    ((Πₕ _ : I, X) ×ₕ Y) ⟶ₕ ((Πₕ _ : I, X) ×ₕ Y) :=
  ((unplug X i).comp (Hom.fst ..)).pair (Hom.snd ..)

def plugSpell (X Y : C.Obj) (i : I) : Spell (plugOff X Y i) :=
  let s : Spell (unplug X i) := .add (.id _) (.neg (.comp (.single (hA := by exact fun I_1 => plot_fun fun J r x a => legal_auto X J) _ i) (.eval _ i)))
  .pair (.comp s (.fst ..)) (.snd ..)

theorem off_eq {i : I} {f g : I → (X ⟶ₕ Z)}
    (lf : Legal f) (lg : Legal g) (h : f i = 0) (e : ∀ j, i ≠ j → g j = f j)
    (v : Y ⟶ₕ Z) :
    ((-(Hom.copi g)).copair v).comp (plugOff _ _ i) =
      (-(Hom.copi f)).copair v := by
  have d : (Hom.copi g).comp (unplug X i) = Hom.copi f := by
    refine Hom.pi_left_ext (hA := by exact fun I_1 => plot_fun fun J r x a => legal_auto X J) ?_
    intro j
    ext
    by_cases hj : i = j
    · subst j
      rename_i p4_1 p4_2
      exact of_eq_true
              (Eq.trans
                (congr
                  (congrArg Eq
                    (Eq.trans
                      (Hom.comp_apply
                        (Hom.comp (Hom.copi g)
                          (Hom.id (pi fun x => X) +
                            -Hom.comp (Hom.single (fun i => X) i) (Hom.eval (fun i => X) i)))
                        (Hom.single (fun i => X) i) p4_2)
                      (Eq.trans
                        (Hom.comp_apply (Hom.copi g)
                          (Hom.id (pi fun x => X) +
                            -Hom.comp (Hom.single (fun i => X) i) (Hom.eval (fun i => X) i))
                          (Hom.apply (Hom.single (fun i => X) i) p4_2))
                        (Eq.trans
                          (congrArg (Hom.apply (Hom.copi g))
                            (Eq.trans
                              (Hom.add_apply (Hom.id (pi fun x => X))
                                (-Hom.comp (Hom.single (fun i => X) i) (Hom.eval (fun i => X) i))
                                (Hom.apply (Hom.single (fun i => X) i) p4_2))
                              (Eq.trans
                                (congr
                                  (congrArg HAdd.hAdd
                                    (Hom.id_apply (Hom.apply (Hom.single (fun i => X) i) p4_2)))
                                  (Eq.trans
                                    (Hom.neg_apply
                                      (Hom.comp (Hom.single (fun i => X) i) (Hom.eval (fun i => X) i))
                                      (Hom.apply (Hom.single (fun i => X) i) p4_2))
                                    (congrArg Neg.neg
                                      (Eq.trans
                                        (Hom.comp_apply (Hom.single (fun i => X) i) (Hom.eval (fun i => X) i)
                                          (Hom.apply (Hom.single (fun i => X) i) p4_2))
                                        (congrArg (Hom.apply (Hom.single (fun i => X) i))
                                          (Hom.eval_single_self
                                            (id fun I_1 => plot_fun fun J r x a => legal_auto X J)))))))
                                (add_neg_cancel (Hom.apply (Hom.single (fun i => X) i) p4_2)))))
                          (Hom.apply_zero (Hom.copi g))))))
                  (Eq.trans
                    (congrFun'
                      (congrFun
                        (congrArg Hom.apply
                          (Eq.trans
                            (Hom.copi_comp_single (id fun I_1 => plot_fun fun J r x a => legal_auto X J)
                              (id fun I => lf I))
                            h))
                        ⊤)
                      p4_2)
                    (Hom.zero_apply p4_2)))
                (eq_self 0))
    · have p4hX : Legal (fun _ : I.El => X) := fun I_1 => plot_fun fun J r x a => legal_auto X J
      simp (disch := (try unfold autoParam); with_unfolding_all first | apply p4hX | apply lg | apply lf) [unplug,e _ hj]
      rw [Hom.eval_single_of_ne (hA := by exact fun I_1 => plot_fun fun J r x a => legal_auto X J) hj,Hom.apply_zero]
  ext
  rw [← d]
  simp [plugOff]

end

theorem Params.replace_self (z : Params) (f : z.Cart) (i A) : z.replace f i A i = A := by
  (suffices q0 : ∀ (capture : StationField) (capture_1 : Type) (capture_2 : ℕ) (f : Fin capture_2 → Gal(capture.K/ℚ) → Matrix capture_1 capture_1 capture.K) (i : Fin capture_2)
     (A : Gal(capture.K/ℚ) → Matrix capture_1 capture_1 capture.K), Function.update f i A i = A from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed StationField
      let q5 := z.k
      let q8 := GermKit.U.standard Type
      let q9 := z.L
      let q21 := NF.Gal q5
      let q25 := branch z
      have q83 := fun (q1 : ShelfModel.Stage) => have q81 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q5 q2) => have q19 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q19 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q21 _ (fun i => Gal((q2 i).K/ℚ))
        (@Transfer.Prog.models_empty q1) q20 :); have q79 := (fun (q6 : ShelfModel.Sample → Type) (q7 : Rep q1 q9 q6) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _ q6 (@Transfer.Prog.models_empty q1) q7 :);
        have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _ q6 q15 q7 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ q2 q16 q3 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q17 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (mat z) _ (fun i => Matrix (q6 i) (q6 i) (q2 i).K) q22 q18 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q23 :); have q77 := (fun (q10 : ShelfModel.Sample → ℕ) (q11 : Rep q1 (EjN 14) q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (EjN 14) _ q10 (@Transfer.Prog.models_empty q1) q11 :);
        have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Quota _ (fun i => Fin (q10 i)) (@Transfer.Prog.models_empty q1) q13 :);
        have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q25 _ (fun i => Gal((q2 i).K/ℚ) → Matrix (q6 i) (q6 i) (q2 i).K) q14 q24 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q26 :); have q76 := (fun
        (q28 : Reidx q1) (q29 : (i : ShelfModel.Sample) → Fin (q10 (q28.run i)) → Gal((q2 (q28.run i)).K/ℚ) → Matrix (q6 (q28.run i)) (q6 (q28.run i)) (q2 (q28.run i)).K) (q30 : Rep q28.stage f q29) => have q74 := (fun
        (q31 : Reidx q28.stage) (q32 : (i : ShelfModel.Sample) → Fin (q10 (q28.run (q31.run i)))) (q33 : Rep q31.stage i q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q28.run (q31.run i)))
        (@Transfer.Prog.models_empty q31.stage) (Rep.reidx (Rep.reidx q3 q28) q31) :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q21 _
        (fun i => Gal((q2 (q28.run (q31.run i))).K/ℚ)) (@Transfer.Prog.models_empty q31.stage) q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _ (fun i => q6 (q28.run (q31.run i)))
        (@Transfer.Prog.models_empty q31.stage) (Rep.reidx (Rep.reidx q7 q28) q31) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _ (fun i => q6 (q28.run (q31.run i))) q37 (Rep.reidx (Rep.reidx q7 q28) q31) :);
        have q39 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q28.run (q31.run i))) q38 (Rep.reidx (Rep.reidx q3 q28) q31) :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (mat z) _ (fun i => Matrix (q6 (q28.run (q31.run i))) (q6 (q28.run (q31.run i))) (q2 (q28.run (q31.run i))).K) q36 q40 :);
        have q42 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q41 :); have q73 := (fun (q43 : Reidx q31.stage) (q44 : (i : ShelfModel.Sample) → Gal((q2 (q28.run (q31.run (q43.run i)))).K/ℚ) → Matrix (q6 (q28.run (q31.run
        (q43.run i)))) (q6 (q28.run (q31.run (q43.run i)))) (q2 (q28.run (q31.run (q43.run i)))).K) (q45 : Rep q43.stage A q44) => have q46 := (Rep.reidx (Rep.reidx (Rep.reidx q11 q28) q31) q43 :); have q47 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ (EjN 14) _ (fun i => q10 (q28.run (q31.run (q43.run i)))) (@Transfer.Prog.models_empty q43.stage) q46 :); have q48 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q47 :);
        have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Quota _ (fun i => Fin (q10 (q28.run (q31.run (q43.run i))))) (@Transfer.Prog.models_empty q43.stage) q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q8 _ q21 _ (fun i => Gal((q2 (q28.run (q31.run (q43.run i)))).K/ℚ)) (@Transfer.Prog.models_empty q43.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _
        (@Transfer.Prog.models_empty q43.stage) (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx q3 q28) q31) q43))) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _ (fun i => q6 (q28.run (q31.run (q43.run i))))
        (@Transfer.Prog.models_empty q43.stage) (Rep.reidx (Rep.reidx (Rep.reidx q7 q28) q31) q43) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _ (fun i => q6 (q28.run (q31.run (q43.run i)))) q51 (Rep.reidx
        (Rep.reidx (Rep.reidx q7 q28) q31) q43) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q28.run (q31.run (q43.run i)))) q52 (Rep.reidx (Rep.reidx (Rep.reidx q3 q28) q31) q43) :);
        have q54 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (mat z) _ (fun i => Matrix (q6 (q28.run (q31.run (q43.run i)))) (q6 (q28.run
        (q31.run (q43.run i)))) (q2 (q28.run (q31.run (q43.run i)))).K) q50 q54 :); have q56 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q25 _ (fun i =>
        Gal((q2 (q28.run (q31.run (q43.run i)))).K/ℚ) → Matrix (q6 (q28.run (q31.run (q43.run i)))) (q6 (q28.run (q31.run (q43.run i)))) (q2 (q28.run (q31.run (q43.run i)))).K) q49 q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) q4 _ z.k _ (fun i => q2 (q28.run (q31.run (q43.run i)))) q47 (Rep.reidx (Rep.reidx (Rep.reidx q3 q28) q31) q43) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ z.L _ (fun i => q6 (q28.run (q31.run
        (q43.run i)))) q58 (Rep.reidx (Rep.reidx (Rep.reidx q7 q28) q31) q43) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.2 → Gal(ρ.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.2.K) (Cart z) _ f _ (fun i => q29 (q31.run
        (q43.run i))) q59 (Rep.reidx (@Rep.reidx _ _ _ f q29 q30 q31) q43) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.1.2) Quota _ i _ (fun i => q32 (q43.run i)) q60 (Rep.reidx q33 q43) :);
        have q62 := (Transfer.Prog.models_push _ (fun ρ => Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) q25 _ A _ q44 q61 q45 :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (replace._proof_1 z f i A) _ q62 :);
        have q64 := (@Transfer.Prog.models_push q43.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Quota q25) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q8 Transfer.Prog.empty Quota) q25) (replace z f i A) (fun i => ⟨⟨PUnit.unit, Fin (q10 (q28.run (q31.run (q43.run i))))⟩, Gal((q2 (q28.run (q31.run (q43.run i)))).K/ℚ) → Matrix (q6 (q28.run (q31.run (q43.run i)))) (q6 (q28.run
        (q31.run (q43.run i)))) (q2 (q28.run (q31.run (q43.run i)))).K⟩) (fun i => Function.update (q29 (q31.run (q43.run i))) (q32 (q43.run i)) (q44 i)) q57 q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Quota _ i _
        (fun i => q32 (q43.run i)) q64 (Rep.reidx q33 q43) :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Quota q25 (replace z f i A) i) _ q65 :); have q67 := (Transfer.tr_eq _ _ (ieval
        (replace z f i A) i) _ _ _ q66 q45 :); have q71 : (∀ (q68 : ShelfModel.Sample), Function.update (q29 (q31.run (q43.run q68))) (q32 (q43.run q68)) (q44 q68) (q32 (q43.run q68)) = q44 q68) := (fun (q68 : ShelfModel.Sample) =>
        let q69 := (q28.run (q31.run (q43.run q68)) :); (q0 (q2 q69) (q6 q69) (q10 q69) (q29 (q31.run (q43.run q68))) (q32 (q43.run q68)) (q44 q68) :) :); (Transfer.doneBase q43.stage _ (Transfer.finish _ _ q67 q71) :) :);
        (Transfer.discharge _ _ q25 _ _ q42 q73 :) :); (Transfer.discharge _ _ Quota _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx q1 _ _ _ q10 q11 q28))) q74 :) :); (Transfer.discharge _ _ (Cart z) _ _ q27 q76 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q77 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
        (Type 1) Type) q79 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q81 :)
      exact Transfer.doneClose _ _ q83); clear f i A; intro capture capture capture f i A); simp

namespace Plates
variable (z : Plates true)

variable [z.G.Small Quota]

theorem emitCart_one (c : Quote) (f : z.Cart) (i : Quota) :
    (z.emitCart c f).comp
      (((Hom.single _ i).comp (Hom.fst ..)).pair (Hom.snd ..)) =
      z.row c.s c.x c.y (f i) := by
  ext
  rename_i p4_1 p4_2
  exact of_eq_true
          (Eq.trans
            (congr
              (congrArg Eq
                (Eq.trans
                  (Hom.comp_apply
                    (Hom.copair
                      (-Hom.copi fun i =>
                          Hom.comp (br z (Quote.s c) (ieval f i)) (ev z (Quote.s c) (Quote.x c)))
                      (ev z (Quote.s c) (Quote.y c)))
                    (Hom.pair
                      (Hom.comp (Hom.single (fun x => Sheets.V z.toSheets (Quote.x c)) i)
                        (Hom.fst (Sheets.V z.toSheets (Quote.x c)) (Sheets.V z.toSheets (Quote.y c))))
                      (Hom.snd (Sheets.V z.toSheets (Quote.x c)) (Sheets.V z.toSheets (Quote.y c))))
                    p4_2)
                  (Eq.trans
                    (Eq.trans
                      (congrArg
                        (Hom.apply
                          (Hom.copair
                            (-Hom.copi fun i =>
                                Hom.comp (br z (Quote.s c) (ieval f i)) (ev z (Quote.s c) (Quote.x c)))
                            (ev z (Quote.s c) (Quote.y c))))
                        (Eq.trans
                          (Hom.pair_apply
                            (Hom.comp (Hom.single (fun x => Sheets.V z.toSheets (Quote.x c)) i)
                              (Hom.fst (Sheets.V z.toSheets (Quote.x c)) (Sheets.V z.toSheets (Quote.y c))))
                            (Hom.snd (Sheets.V z.toSheets (Quote.x c)) (Sheets.V z.toSheets (Quote.y c)))
                            p4_2)
                          (congr
                            (congrArg El.pair
                              (Eq.trans
                                (Hom.comp_apply (Hom.single (fun x => Sheets.V z.toSheets (Quote.x c)) i)
                                  (Hom.fst (Sheets.V z.toSheets (Quote.x c))
                                    (Sheets.V z.toSheets (Quote.y c)))
                                  p4_2)
                                (congrArg
                                  (Hom.apply (Hom.single (fun x => Sheets.V z.toSheets (Quote.x c)) i))
                                  (Hom.fst_apply p4_2))))
                            (Hom.snd_apply p4_2))))
                      (Hom.copair_apply
                        (-Hom.copi fun i =>
                            Hom.comp (br z (Quote.s c) (ieval f i)) (ev z (Quote.s c) (Quote.x c)))
                        (ev z (Quote.s c) (Quote.y c))
                        (El.pair
                          (Hom.apply (Hom.single (fun x => Sheets.V z.toSheets (Quote.x c)) i)
                            (El.fst p4_2))
                          (El.snd p4_2))))
                    (congr
                      (congrArg HAdd.hAdd
                        (Eq.trans
                          (Eq.trans
                            (congrArg
                              (Hom.apply
                                (-Hom.copi fun i =>
                                    Hom.comp (br z (Quote.s c) (ieval f i)) (ev z (Quote.s c) (Quote.x c))))
                              (El.fst_pair
                                (Hom.apply (Hom.single (fun x => Sheets.V z.toSheets (Quote.x c)) i)
                                  (El.fst p4_2))
                                (El.snd p4_2)))
                            (Hom.neg_apply
                              (Hom.copi fun i =>
                                Hom.comp (br z (Quote.s c) (ieval f i)) (ev z (Quote.s c) (Quote.x c)))
                              (Hom.apply (Hom.single (fun x => Sheets.V z.toSheets (Quote.x c)) i)
                                (El.fst p4_2))))
                          (congrArg Neg.neg
                            (Eq.trans
                              (Hom.copi_single
                                (id fun I =>
                                  plot_fun fun J r x a => legal_auto (Sheets.V z.toSheets (Quote.x c)) J)
                                (id fun I =>
                                  plot_fun fun J r x a =>
                                    Plot.app
                                      (Plot.app
                                        (Plot.app
                                          (Plot.app
                                            (Plot.app (Hom.legal_comp J)
                                              (legal_auto (Sheets.V z.toSheets (Quote.x c)) J))
                                            (legal_auto (Sheets.X z.toSheets (Quote.s c)) J))
                                          (legal_auto (Sheets.X z.toSheets (Quote.s c)) J))
                                        (Plot.app (Plot.app (legal_br z J) (legal_auto (Quote.s c) J))
                                          (Plot.app (legal_ieval_const f J) a)))
                                      (legal_auto (ev z (Quote.s c) (Quote.x c)) J)))
                              (Hom.comp_apply (br z (Quote.s c) (ieval f i)) (ev z (Quote.s c) (Quote.x c))
                                (El.fst p4_2))))))
                      (congrArg (Hom.apply (ev z (Quote.s c) (Quote.y c)))
                        (El.snd_pair
                          (Hom.apply (Hom.single (fun x => Sheets.V z.toSheets (Quote.x c)) i)
                            (El.fst p4_2))
                          (El.snd p4_2)))))))
              (Eq.trans
                (Hom.copair_apply (-Hom.comp (br z (Quote.s c) (ieval f i)) (ev z (Quote.s c) (Quote.x c)))
                  (ev z (Quote.s c) (Quote.y c)) p4_2)
                (congrFun'
                  (congrArg HAdd.hAdd
                    (Eq.trans
                      (Hom.neg_apply
                        (Hom.comp (br z (Quote.s c) (ieval f i)) (ev z (Quote.s c) (Quote.x c)))
                        (El.fst p4_2))
                      (congrArg Neg.neg
                        (Hom.comp_apply (br z (Quote.s c) (ieval f i)) (ev z (Quote.s c) (Quote.x c))
                          (El.fst p4_2)))))
                  (Hom.apply (ev z (Quote.s c) (Quote.y c)) (El.snd p4_2)))))
            (eq_self
              (-Hom.apply (br z (Quote.s c) (ieval f i))
                    (Hom.apply (ev z (Quote.s c) (Quote.x c)) (El.fst p4_2)) +
                Hom.apply (ev z (Quote.s c) (Quote.y c)) (El.snd p4_2))))

theorem emitCart_replace [Rooted z] {c : Quote} (hs : z.Live c.s)
    {f : z.Cart} {i : Quota} (h : f i = 0) (A) :
    (z.emitCart c (z.replace f i A)).comp (plugOff _ _ i) = z.emitCart c f := by
  apply off_eq (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_comp J) (legal_auto (Sheets.V z.toSheets (Quote.x c)) J)) (legal_auto (Sheets.X z.toSheets (Quote.s c)) J)) (legal_auto
                     (Sheets.X z.toSheets (Quote.s c)) J)) (Plot.app (Plot.app (legal_br z J) (legal_auto (Quote.s c) J)) (Plot.app (legal_ieval_const f J) a))) (legal_auto (ev z (Quote.s c) (Quote.x c)) J))
    (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_comp J) (legal_auto (Sheets.V z.toSheets (Quote.x c)) J)) (legal_auto (Sheets.X z.toSheets (Quote.s c)) J)) (legal_auto
          (Sheets.X z.toSheets (Quote.s c)) J)) (Plot.app (Plot.app (legal_br z J) (legal_auto (Quote.s c) J)) (Plot.app (legal_ieval_const (Params.replace z.toParams f i A) J) a))) (legal_auto (ev z (Quote.s c) (Quote.x c)) J))
  · rw [h,z.br_zero hs]
    ext; simp
  · intro j hj
    rw [show z.replace f i A j = f j by unfold Params.replace; revert hj; (suffices q0 : ∀ (capture : ℕ) {i : Fin capture} (j : Fin capture) (capture_1 : StationField)
                                                                             (capture_2 : Type) {f : Fin capture → Gal(capture_1.K/ℚ) → Matrix capture_2 capture_2 capture_1.K} (A : Gal(capture_1.K/ℚ) → Matrix capture_2 capture_2 capture_1.K), ¬i = j → Function.update f i A j = f j from
                                                                             (by
                                                                              set_option backward.isDefEq.respectTransparency false in
                                                                              let q12 := fixed StationField
                                                                              let q13 := z.toParams
                                                                              let q14 := q13.k
                                                                              let q17 := GermKit.U.standard Type
                                                                              let q25 := Params.mat q13
                                                                              let q26 := NF.Gal q14
                                                                              let q32 := Params.branch q13
                                                                              let q38 := Params.Cart q13
                                                                              have q50 := Params.replace._proof_1 q13 f i A
                                                                              let q51 := Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × StationField) × Type) × (Fin ρ.1.1.2 → Gal(ρ.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.2.K)) × Fin ρ.1.1.1.2) × (Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K))
                                                                                (fun ρ => Fin ρ.1.1.1.1.1.2 → Gal(ρ.1.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.1.1.2.K) (fun ρ => Function.update ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
                                                                                ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × StationField) × Type) × (Fin ρ.1.1.2 → Gal(ρ.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.2.K)) × Fin ρ.1.1.1.2) (fun ρ =>
                                                                                Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) q32 (Transfer.Prog.push
                                                                                ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × StationField) × Type) × (Fin ρ.1.1.2 → Gal(ρ.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.2.K)) (fun ρ => Fin ρ.1.1.1.2) Quota
                                                                                (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × StationField) × Type) (fun ρ => Fin ρ.1.1.2 → Gal(ρ.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.2.K) q38
                                                                                (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × StationField) (fun ρ => Type) q17 (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => StationField) q12
                                                                                (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (EjN 14)) q14) q13.L) f) i) A) q38 q50
                                                                              have q92 := fun (q1 : ShelfModel.Stage) => have q90 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (EjN 14) q2) => have q88 := (fun (q4 : Reidx q1)
                                                                                (q5 : (i : ShelfModel.Sample) → Fin (q2 (q4.run i))) (q6 : Rep q4.stage i q5) => have q86 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Fin (q2
                                                                                (q4.run (q7.run i)))) (q9 : Rep q7.stage j q8) => have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (EjN 14) _ (fun i => q2 (q4.run (q7.run i)))
                                                                                (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q18 :);
                                                                                have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ Quota _ (fun i => Fin (q2 (q4.run (q7.run i)))) (@Transfer.Prog.models_empty q7.stage) q19 :);
                                                                                have q84 := (fun (q10 : ShelfModel.Sample → StationField) (q11 : Rep q7.stage q14 q10) => have q27 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                StationField) q12 _ q14 _ q10 (@Transfer.Prog.models_empty q7.stage) q11 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q27 :);
                                                                                have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ q26 _ (fun i => Gal((q10 i).K/ℚ)) (@Transfer.Prog.models_empty q7.stage) q28 :); have q82 := (fun
                                                                                (q15 : ShelfModel.Sample → Type) (q16 : Rep q7.stage q13.L q15) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ q13.L _ q15
                                                                                (@Transfer.Prog.models_empty q7.stage) q16 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ q13.L _ q15 q21 q16 :);
                                                                                have q23 := (Transfer.Prog.models_push _ (fun ρ => StationField) q12 _ q14 _ q10 q22 q11 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                                Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q23 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ q25 _ (fun i => Matrix (q15 i) (q15 i)
                                                                                (q10 i).K) q29 q24 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q30 :); have q33 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                Type) q17 _ q32 _ (fun i => Gal((q10 i).K/ℚ) → Matrix (q15 i) (q15 i) (q10 i).K) q20 q31 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                                ρ.1.2 → ρ.2) _ _ q33 :); have q81 := (fun (q35 : Reidx q7.stage) (q36 : (i : ShelfModel.Sample) → Fin (q2 (q4.run (q7.run (q35.run i)))) → Gal((q10
                                                                                (q35.run i)).K/ℚ) → Matrix (q15 (q35.run i)) (q15 (q35.run i)) (q10 (q35.run i)).K) (q37 : Rep q35.stage f q36) => have q39 := (Transfer.Prog.models_push _
                                                                                (fun ρ => Type) q17 _ q26 _ (fun i => Gal((q10 (q35.run i)).K/ℚ)) (@Transfer.Prog.models_empty q35.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
                                                                                (@Transfer.Prog.models_push _ (PUnit.{1}) _ q12 _ q14 _ _ (@Transfer.Prog.models_empty q35.stage) (@Rep.reidx _ q12 _ _ q10 q11 q35))) :);
                                                                                have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ q13.L _ (fun i => q15 (q35.run i)) (@Transfer.Prog.models_empty q35.stage)
                                                                                (@Rep.reidx _ q17 _ _ q15 q16 q35) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ q13.L _ (fun i => q15 (q35.run i)) q40
                                                                                (Rep.reidx q16 q35) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => StationField) q12 _ q14 _ (fun i => q10 (q35.run i)) q41 (Rep.reidx q11 q35) :);
                                                                                have q43 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ q25 _
                                                                                (fun i => Matrix (q15 (q35.run i)) (q15 (q35.run i)) (q10 (q35.run i)).K) q39 q43 :); have q45 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                                ρ.1.2 → ρ.2) _ _ q44 :); have q80 := (fun (q46 : Reidx q35.stage) (q47 : (i : ShelfModel.Sample) → Gal((q10 (q35.run (q46.run i))).K/ℚ) → Matrix (q15 (q35.run
                                                                                (q46.run i))) (q15 (q35.run (q46.run i))) (q10 (q35.run (q46.run i))).K) (q48 : Rep q46.stage A q47) => have q49 := (Transfer.tr_eq _ _ _ _ _ _
                                                                                (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i q5 q6 q7) q35) q46) (@Rep.reidx _ _ _ j _ (@Rep.reidx _ _ _ j q8 q9 q35) q46) :);
                                                                                have q52 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q35) q46 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (EjN 14) _
                                                                                (fun i => q2 (q4.run (q7.run (q35.run (q46.run i))))) (@Transfer.Prog.models_empty q46.stage) q52 :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                                Fin ρ.2) _ _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ Quota _ (fun i => Fin (q2 (q4.run (q7.run (q35.run (q46.run i))))))
                                                                                (@Transfer.Prog.models_empty q46.stage) q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ q26 _ (fun i => Gal((q10 (q35.run
                                                                                (q46.run i))).K/ℚ)) (@Transfer.Prog.models_empty q46.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q12 _ q14 _ _
                                                                                (@Transfer.Prog.models_empty q46.stage) (@Rep.reidx _ q12 _ _ _ (Rep.reidx q11 q35) q46))) :); have q57 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                Type) q17 _ q13.L _ (fun i => q15 (q35.run (q46.run i))) (@Transfer.Prog.models_empty q46.stage) (@Rep.reidx _ q17 _ _ _ (Rep.reidx q16 q35) q46) :);
                                                                                have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ q13.L _ (fun i => q15 (q35.run (q46.run i))) q57 (Rep.reidx (Rep.reidx q16 q35) q46) :);
                                                                                have q59 := (Transfer.Prog.models_push _ (fun ρ => StationField) q12 _ q14 _ (fun i => q10 (q35.run (q46.run i))) q58 (Rep.reidx (Rep.reidx q11 q35) q46) :);
                                                                                have q60 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ q25 _
                                                                                (fun i => Matrix (q15 (q35.run (q46.run i))) (q15 (q35.run (q46.run i))) (q10 (q35.run (q46.run i))).K) q56 q60 :); have q62 := (Transfer.Prog.rep_readType _
                                                                                (fun ρ => ρ.1.2 → ρ.2) _ _ q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ q32 _ (fun i => Gal((q10 (q35.run (q46.run i))).K/ℚ) → Matrix
                                                                                (q15 (q35.run (q46.run i))) (q15 (q35.run (q46.run i))) (q10 (q35.run (q46.run i))).K) q55 q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                StationField) q12 _ q13.k _ (fun i => q10 (q35.run (q46.run i))) q53 (Rep.reidx (Rep.reidx q11 q35) q46) :); have q65 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                Type) q17 _ q13.L _ (fun i => q15 (q35.run (q46.run i))) q64 (Rep.reidx (Rep.reidx q16 q35) q46) :); have q66 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                Fin ρ.1.1.2 → Gal(ρ.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.2.K) q38 _ f _ (fun i => q36 (q46.run i)) q65 (Rep.reidx q37 q46) :); have q67 := (Transfer.Prog.models_push _
                                                                                (fun ρ => Fin ρ.1.1.1.2) Quota _ i _ (fun i => q5 (q7.run (q35.run (q46.run i)))) q66 (Rep.reidx (Rep.reidx (Rep.reidx q6 q7) q35) q46) :);
                                                                                have q68 := (Transfer.Prog.models_push _ (fun ρ => Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) q32 _ A _ q47 q67 q48 :);
                                                                                have q69 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr Quota q32) _ q51 _ (fun i => Function.update (q36 (q46.run i)) (q5 (q7.run (q35.run
                                                                                (q46.run i)))) (q47 i)) q63 (Transfer.Prog.rep_read _ _ _ _ _ q50 _ q68) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Quota _ j _ (fun i =>
                                                                                q8 (q35.run (q46.run i))) q69 (@Rep.reidx _ _ _ j _ (@Rep.reidx _ _ _ j q8 q9 q35) q46) :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                (@ieval._proof_1 Quota q32 q51 j) _ q70 :); have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Quota q32 f j) _
                                                                                (@Transfer.Prog.models_push _ _ _ _ _ j _ _ (@Transfer.Prog.models_push _ _ _ _ _ f _ _ q63 (Rep.reidx q37 q46)) (@Rep.reidx _ _ _ j _
                                                                                (@Rep.reidx _ _ _ j q8 q9 q35) q46)) :); have q73 := (Transfer.tr_eq _ _ (ieval q51 j) (ieval f j) _ _ q71 q72 :); have q74 := (Transfer.tr_arrow _ _ _ _
                                                                                (Transfer.tr_not _ _ q49) q73 :); have q78 : (∀ (q75 : ShelfModel.Sample), ¬q5 (q7.run (q35.run (q46.run q75))) = q8 (q35.run (q46.run q75)) → Function.update
                                                                                                                    (q36 (q46.run q75)) (q5 (q7.run (q35.run (q46.run q75)))) (q47 q75) (q8 (q35.run (q46.run q75))) = q36 (q46.run q75) (q8
                                                                                                                    (q35.run (q46.run q75)))) := (fun (q75 : ShelfModel.Sample) => let q76 := (q35.run (q46.run q75) :); (@q0 (q2 (q4.run
                                                                                (q7.run q76))) (q5 (q7.run q76)) (q8 q76) (q10 q76) (q15 q76) (q36 (q46.run q75)) (q47 q75) :) :); (Transfer.doneBase q46.stage _
                                                                                (Transfer.finish _ _ q74 q78) :) :); (Transfer.discharge _ _ q32 _ _ q45 q80 :) :); (Transfer.discharge _ _ q38 _ _ q34 q81 :) :);
                                                                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage (Type 1) Type) q82 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage
                                                                                (Type 1) StationField) q84 :) :); (Transfer.discharge _ _ Quota _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                                                                (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q4))) q86 :) :); (Transfer.discharge _ _ Quota _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
                                                                                (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q88 :) :);
                                                                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q90 :)
                                                                              exact Transfer.doneClose _ _ q92); clear f i h A j; intro capture i j capture capture f A); simp +contextual [Ne.symm]]

end Plates

namespace Span
variable {z : Plates true} (b : Span z)

/-- Pre-quotient mask: on a column, within upper reading,
targeting lower cut. -/
def helm (c : Quote) (A : z.branch) :=
  (z.row c.s c.x c.y A).preimage (z.restrict b.L c.s.mu) ⊓
    (z.restrict b.U c.x).prod (z.restrict b.U c.y)

variable [Rooted z] [z.G.Small Quota]

theorem helm_cart {c : Quote} (hs : z.Live c.s) (hx : z.Width c.x) (hy : z.Wide c.y)
    {f : z.Cart} {i : Quota} (h : f i = 0) {A} (a : z.CheapB A) :
    z.height (b.helm c A).zone ≤
      z.costCart c f b.L - z.costCart c f b.U +
      (z.costCart c (z.replace f i A) ⊥ - z.costCart c f ⊥) := by
  refine le_trans ?_ (z.columns_rule (plugSpell _ _ _) (z.emitCart_replace hs h A)
    (z.emitCart_surj _ _ hs hy) (L := z.restrict b.L _) (U := z.restrict b.U _)
      _ (z.restrict_mono bot_le _))
  have k := z.emitCart_one c (z.replace f i A) i
  rw [z.replace_self] at k
  have r := z.segment_rule (.pair (.comp (.single (hA := by exact fun I => plot_fun fun J r x a => legal_auto (Sheets.V z.toSheets (Quote.x c)) J) _ i) (.fst ..)) (.snd ..)) k
    (z.restrict_mono b.le _) (b.syncU.row hs hx hy a)
  have d : z.height ((z.restrict b.U c.x).prod (z.restrict b.U c.y)).zone = 0 :=
    (z.Q.ht_prod _ _).trans ((congrArg₂ _ (b.syncU.flat_restrict _) (b.syncU.flat_restrict _)).trans
      (add_zero _))
  rw [d,sub_zero] at r
  exact r

set_option maxHeartbeats 4000000 in
/-- One saturated cart controls all bought columns for the quote:
pre-quotient price after normalizing by mass meets budget through Low. -/
theorem helm_paid {c : Quote} (hc : z.Client c) (pos : 0 < b.amount)
    (big : 1 ≼ₐ[Ej 12] b.amount.val) (paid : b.Paid c) {A} (a : z.Buys c A)
    {v : z.G.R} (h : v ≤ z.height (b.helm c A).zone) :
    (v / b.amount).val ≤ₐ[Slack 600000000] z.limit c := by
  obtain ⟨f,⟨_,i,e,k⟩,p⟩ := paid
  have m := (Rooted.mesh (z := z)).law
  obtain ⟨x,y⟩ := m.width Rooted.roomy hc
  have g := h.trans (b.helm_cart hc.1 x.width y e (m.cheap Rooted.roomy hc a))
  have u : v / b.amount ≤ b.gain c f / b.amount + z.G.res c.floor +
      (z.costCart c (z.replace f i A) ⊥ - z.costCart c f ⊥) / b.amount := by
    rw [gain,sub_div,mul_div_cancel_right₀ _ pos.ne',sub_add_cancel, ← add_div]
    exact div_le_div_of_nonneg_right g pos.le
  have v : c.floor + 50 * z.target c ≤ z.limit c := by
    unfold Quote.floor Params.target Params.limit
    rw [sub_mul]
    linarith only [show 0 ≤ z.K0*c.s.self by (set_option backward.isDefEq.respectTransparency false in
                                              rename_i qi1 _ _
                                              let q2 := z.K0
                                              let q3 := Slot.self (Quote.s c)
                                              let q4 := q2 * q3
                                              have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                              let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                              let q7 := Slot.t (Quote.s c)
                                              let q8 := q7 * Slot.ell (Quote.s c)
                                              let q9 := Slot.I (Quote.s c)
                                              let q10 := HB.b q9
                                              let q12 := Tropic.Step.zero q6
                                              have q14 := fun (q11 : ¬Tropic.Good q6 true false q7) => @Iff.mp (0 < q7) (¬Tropic.Good q6 true true q7) (Tropic.Op.ltNot q6 q12 q7) (Slot.t_pos (Quote.s c)) (Tropic.Step.sign_cover _ _ q11)
                                              let q16 := HB.ell q9
                                              have q18 := fun (q15 : ¬Tropic.Good q6 true false q16) => @Iff.mp (0 < q16) (¬Tropic.Good q6 true true q16) (Tropic.Op.ltNot q6 q12 q16) (HB.ell_pos q9) (Tropic.Step.sign_cover _ _ q15)
                                              have q19 := Tropic.Step.prod_sign q6 q7 q16 q8 rfl false false (Classical.byContradiction q14) (Classical.byContradiction q18)
                                              let q21 := Tropic.Op.inv q6 q10
                                              let q23 := HB.a q9
                                              let q24 := Tropic.Op.sub q6 q10 q23
                                              let q25 := Slot.mu (Quote.s c) / Slot.b (Quote.s c)
                                              let q26 := Slot.nu (Quote.s c)
                                              let q27 := Tropic.Op.sub q6 q25 q26
                                              have q28 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                              let q29 := 2 * Slot.a (Quote.s c)
                                              let q30 := Tropic.Op.sub q6 q10 q29
                                              let q31 := q7 * q26
                                              let q32 := Tropic.Op.sub q6 (q31 / 2) q3
                                              have q33 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999999998)
                                              let q34 := Tropic.Op.sub q6 1000000000 q2
                                              let q35 := Tropic.Op.inv q6 2
                                              let q36 : (Tropic.Basis q6) := { base := 6000000007, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q27) fun h => q26) (Tropic.fork q6 2 (fun h => q25)
                                                                                 fun h => q24)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q23) fun h => q10) (Tropic.fork q6 6 (fun h => q29) fun h => q30))) (Tropic.fork q6 11
                                                (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => q31 / 2) fun h => q31) (Tropic.fork q6 10 (fun h => q32) fun h => q3)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => 1000000000) fun h =>
                                                Tropic.Step.one q6) (Tropic.fork q6 14 (fun h => q34) (Tropic.fork q6 15 (fun h => q2) fun h => q35)))) }
                                              have q37 := Tropic.spot_intro q6 q36 3 q24 6000000007 rfl rfl
                                              have q38 := Tropic.spot_intro q6 q36 4 q23 6000000007 rfl rfl
                                              have q39 := Tropic.spot_intro q6 q36 5 q10 6000000007 rfl rfl
                                              have q40 := Tropic.Lin.radd _ _ _ _ q37 _ _ q38 _ _ q39 (Tropic.Op.subRow q6 q10 q23)
                                              have q41 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q40) 2
                                              have q42 := Tropic.spot_intro q6 q36 6 q29 6000000007 rfl rfl
                                              have q43 := Tropic.Op.scaleMul q6 2 q23 q29 1 2 rfl (Tropic.Op.castRow q6 2)
                                              have q44 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q42 _ _ q38 _ _ q43)
                                              have q45 := Tropic.spot_intro q6 q36 7 q30 6000000007 rfl rfl
                                              have q46 := Tropic.Lin.radd _ _ _ _ q45 _ _ q42 _ _ q39 (Tropic.Op.subRow q6 q10 q29)
                                              have q47 := Tropic.Lin.rzPlus _ _ _ q41 _ (Tropic.Lin.rzPlus _ _ _ q44 _ q46)
                                              have q48 := @Iff.mp _ (Tropic.Good q6 true true q30) (Tropic.Op.leSub q6 q10 q29) (Params.b_le (Quote.s c))
                                              have q53 := fun (q51 : Tropic.Good q6 true true q24) => Iff.mp (Tropic.Op.ltNot q6 q23 q10) (HB.lt q9) (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q10 q23) q51)
                                              have q55 := fun (q22 : ¬Tropic.Promo q6 true q24 q10) => have q49 := (Tropic.Lin.plus q6 q36 true q24 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6000000007 5)))
                                                (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q39 q22) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6000000007 7))) (Tropic.Lin.ofGood _ _ _ q24 _ _ _ q45 q48) :); have q50 := (Tropic.Lin.plus _ _ _ _ _
                                                (Tropic.Lin.ofZero _ _ true q24 _ q47) _ q49 :); (Tropic.Lin.finish q6 q36 true q24 true (Tropic.Pack.spot (Nat.pow 6000000007 3)) (@Tropic.spot_intro q6 _ 3 q24 6000000007 rfl rfl)
                                                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                    (Nat.pow 6000000007 3)) (Tropic.Pack.spot (Nat.pow 6000000007 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6000000007 5))))) 2)
                                                                                                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6000000007 6)) 1) (Tropic.Pack.swap
                                                                                                    (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6000000007 4)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                    (Nat.pow 6000000007 7)) (Tropic.Pack.spot (Nat.pow 6000000007 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6000000007 5))))))
                                                                                                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6000000007 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                    (Nat.pow 6000000007 7))))) q50 1 (@Tropic.checked q6 q36 _ 6000000007 rfl rfl) q53 :)
                                              have q57 := fun (q20 : ¬Tropic.Good q6 true false q21) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q55) (@Iff.mp _ _ (@Tropic.Step.inv_good q6 q10 q21 rfl _ _)
                                                (@Tropic.Step.sign_cover q6 q21 q20))
                                              have q58 := Tropic.Step.prod_sign q6 q8 q21 q25 (Tropic.Op.divRow q6 q8 q10) false false q19 (Classical.byContradiction q57)
                                              have q59 := Tropic.spot_intro q6 q36 2 q25 6000000007 rfl rfl
                                              have q60 := Tropic.spot_intro q6 q36 0 q27 6000000007 rfl rfl
                                              have q61 := @Iff.mp _ (Tropic.Good q6 true true q27) (Tropic.Op.leSub q6 q25 q26) (@And.left _ _ (@Slot.nu_bounds _))
                                              have q62 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 6000000007 2)) (Tropic.Lin.ofGood _ _ _ q26 false _ _ q59 q58) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6000000007 0)))
                                                (Tropic.Lin.ofGood _ _ _ q26 _ _ _ q60 q61)
                                              have q63 := Tropic.spot_intro q6 q36 1 q26 6000000007 rfl rfl
                                              have q64 := Tropic.Lin.radd _ _ _ _ q60 _ _ q63 _ _ q59 (Tropic.Op.subRow q6 q25 q26)
                                              have q65 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q26 _ q64) _ q62
                                              have q67 := Tropic.spot_intro q6 q36 11 q3 6000000007 rfl rfl
                                              have q68 := Tropic.spot_intro q6 q36 9 q31 6000000007 rfl rfl
                                              have q69 := Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro q6 q36 8 _ 6000000007 rfl rfl) _ _ q68 _ _ (@Tropic.Op.scaleMul q6 q35 q31 _ 2 1 (@Tropic.Op.flipMul q6 q31 q35 _
                                                (@Tropic.Op.divRow q6 q31 _)) (@Tropic.Op.scaleInv q6 _ 0 1 (Tropic.Op.castRow q6 2)))
                                              have q70 := Tropic.Lin.rzPlus _ _ _ q69 _ (@Tropic.Lin.rzTimes q6 q36 _ (@Tropic.Lin.radd q6 q36 q32 _ (@Tropic.spot_intro q6 q36 10 q32 6000000007 rfl rfl) q3 _ q67 _ _
                                                (@Tropic.spot_intro q6 q36 8 _ 6000000007 rfl rfl) (@Tropic.Op.subRow q6 _ q3)) 2)
                                              have q72 := Tropic.spot_intro q6 q36 10 q32 6000000007 rfl rfl
                                              have q73 := @Iff.mp _ (Tropic.Good q6 true true q32) (@Tropic.Op.leSub q6 _ q3) (@And.left _ _ (@Slot.self_bounds _))
                                              have q74 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6000000007 10))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q72 q73) 2
                                              have q79 := Tropic.spot_intro q6 q36 15 q2 6000000007 rfl rfl
                                              have q80 := Tropic.spot_intro q6 q36 12 1000000000 6000000007 rfl rfl
                                              have q81 := Tropic.spot_intro q6 q36 13 (Tropic.Step.one q6) 6000000007 rfl rfl
                                              have q82 := Tropic.Lin.rscale _ _ _ _ q80 _ _ q81 _ _ (Tropic.Op.castRow q6 1000000000)
                                              have q83 := Tropic.spot_intro q6 q36 14 q34 6000000007 rfl rfl
                                              have q84 := Tropic.Lin.radd _ _ _ _ q83 _ _ q79 _ _ q80 (Tropic.Op.subRow q6 1000000000 q2)
                                              have q85 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q6 q36 _ (@Tropic.Lin.rscale q6 q36 q35 _ (@Tropic.spot_intro q6 q36 16 q35 6000000007 rfl rfl) _ _ q81 2 1 (@Tropic.Op.scaleInv q6 _ 0 1
                                                (Tropic.Op.castRow q6 2)))) 1000000000
                                              have q86 := Tropic.Lin.rzPlus _ _ _ q82 _ (Tropic.Lin.rzPlus _ _ _ q84 _ q85)
                                              have q87 := @Iff.mp _ (Tropic.Good q6 true true q34) (Tropic.Op.leSub q6 1000000000 q2) (MeshParameters.large (@Rooted.mesh _ qi1))
                                              have q88 := Tropic.spot_intro q6 q36 16 q35 6000000007 rfl rfl
                                              have q90 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q6 2)
                                              have q92 := fun (q89 : ¬Tropic.Good q6 true false q35) => Tropic.Op.scalePos _ _ _ _ q90 (Tropic.Step.sign_cover _ _ q89)
                                              have q93 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ q88 (Classical.byContradiction q92)
                                              have q94 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 6000000007 16)) q93 2000000000
                                              have q95 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6000000007 14))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q83 q87) _ q94
                                              have q96 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q2 _ q86) _ q95
                                              have q98 := fun (q78 : ¬Tropic.Good q6 true false q2) => Tropic.Lin.finish q6 q36 true q2 false (Tropic.Pack.spot (Nat.pow 6000000007 15)) q79 (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6000000007 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6000000007 13)) 1000000000)))
                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6000000007 14)) (Tropic.Pack.spot (Nat.pow 6000000007 15))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 6000000007 12)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6000000007 16)) 2) (Tropic.Pack.swap (Tropic.Pack.times
                                                (Tropic.Pack.spot (Nat.pow 6000000007 13)) 1)))) 1000000000))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6000000007 14))) (Tropic.Pack.times (Tropic.Pack.spot
                                                (Nat.pow 6000000007 16)) 2000000000))) q96 0 (@Tropic.checked q6 q36 _ 6000000007 rfl rfl) q78
                                              have q104 := fun (q1 : ¬0 ≤ q4) => have q100 := (fun (q77 : Tropic.Good q6 true false q3) => have q99 := (Tropic.Step.prod_sign q6 q2 q3 q4 rfl false false
                                                (Classical.byContradiction q98) q77 :); (q1 q99 :) :); have q102 := (fun (q66 : Tropic.Good q6 true false q26) => have q71 := (Tropic.Step.prod_sign q6 q7 q26 q31 rfl false false
                                                (Classical.byContradiction q14) q66 :); have q75 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 6000000007 9)) (Tropic.Lin.ofGood _ _ _ q3 false _ _ q68 q71) _ q74 :);
                                                have q76 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q3 _ q70) _ q75 :); (Tropic.Lin.finish q6 q36 true q3 false (Tropic.Pack.spot (Nat.pow 6000000007 11)) q67 (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6000000007 8)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6000000007 9)) 1)))
                                                (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6000000007 10)) (Tropic.Pack.spot (Nat.pow 6000000007 11))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 6000000007 8)))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6000000007 9)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6000000007 10))) 2))) q76 1
                                                (@Tropic.checked q6 q36 _ 6000000007 rfl rfl) q100 :) :); (Tropic.Lin.finish q6 q36 true q26 false (Tropic.Pack.spot (Nat.pow 6000000007 1)) (@Tropic.spot_intro _ _ 1 _ 6000000007 rfl rfl)
                                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6000000007 0)) (Tropic.Pack.spot
                                                                                                             (Nat.pow 6000000007 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6000000007 2)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                             (Nat.pow 6000000007 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6000000007 0))))) q65 0
                                                                                                             (@Tropic.checked q6 q36 _ 6000000007 rfl rfl) q102 :)
                                              exact Classical.byContradiction q104), show 0 ≤ c.s.mu*c.s.nu by (set_option backward.isDefEq.respectTransparency false in
                                                                                                                let q2 := Slot.nu (Quote.s c)
                                                                                                                have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                                let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                                                                let q5 := Slot.I (Quote.s c)
                                                                                                                let q6 := HB.b q5
                                                                                                                let q7 := HB.a q5
                                                                                                                let q8 := Tropic.Op.sub q4 q6 q7
                                                                                                                have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                                let q10 := 2 * Slot.a (Quote.s c)
                                                                                                                let q11 := Tropic.Op.sub q4 q6 q10
                                                                                                                let q12 := Slot.mu (Quote.s c) / Slot.b (Quote.s c)
                                                                                                                let q13 := Tropic.Op.sub q4 q12 q2
                                                                                                                let q14 : (Tropic.Basis q4) := { base := 17, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q8) fun h =>
                                                                                                                                                   q7) (Tropic.fork q4 2 (fun h => q6) fun h => q10)) (Tropic.fork q4 5 (Tropic.fork q4 4
                                                                                                                  (fun h => q11) fun h => q13) (Tropic.fork q4 6 (fun h => q2) fun h => q12)) }
                                                                                                                have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q14 0 q8 17 rfl rfl) _ _
                                                                                                                  (Tropic.spot_intro q4 q14 1 q7 17 rfl rfl) _ _ (Tropic.spot_intro q4 q14 2 q6 17 rfl rfl) (Tropic.Op.subRow q4 q6 q7)
                                                                                                                have q16 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q15) 2
                                                                                                                have q17 := Tropic.Op.scaleMul q4 2 q7 q10 1 2 rfl (Tropic.Op.castRow q4 2)
                                                                                                                have q18 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q4 q14 3 q10 17 rfl rfl) _ _
                                                                                                                  (Tropic.spot_intro q4 q14 1 q7 17 rfl rfl) _ _ q17
                                                                                                                have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q14 4 q11 17 rfl rfl) _ _
                                                                                                                  (Tropic.spot_intro q4 q14 3 q10 17 rfl rfl) _ _ (Tropic.spot_intro q4 q14 2 q6 17 rfl rfl) (Tropic.Op.subRow q4 q6 q10)
                                                                                                                have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q18) _ q19
                                                                                                                have q21 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q20)
                                                                                                                let q24 := Slot.t (Quote.s c)
                                                                                                                let q25 := q24 * Slot.ell (Quote.s c)
                                                                                                                let q27 := Tropic.Step.zero q4
                                                                                                                have q29 := fun (q26 : ¬Tropic.Good q4 true false q24) => @Iff.mp (0 < q24) (¬Tropic.Good q4 true true q24)
                                                                                                                  (Tropic.Op.ltNot q4 q27 q24) (Slot.t_pos (Quote.s c)) (Tropic.Step.sign_cover _ _ q26)
                                                                                                                let q31 := HB.ell q5
                                                                                                                have q33 := fun (q30 : ¬Tropic.Good q4 true false q31) => @Iff.mp (0 < q31) (¬Tropic.Good q4 true true q31)
                                                                                                                  (Tropic.Op.ltNot q4 q27 q31) (HB.ell_pos q5) (Tropic.Step.sign_cover _ _ q30)
                                                                                                                have q34 := Tropic.Step.prod_sign q4 q24 q31 q25 rfl false false (Classical.byContradiction q29) (Classical.byContradiction q33)
                                                                                                                have q37 := @Iff.mp _ (Tropic.Good q4 true true q13) (Tropic.Op.leSub q4 q12 q2) (@And.left _ _ (@Slot.nu_bounds _))
                                                                                                                have q38 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q4 q14 5 q13 17 rfl rfl) q37
                                                                                                                have q49 := @Iff.mp _ (Tropic.Good q4 true true q11) (Tropic.Op.leSub q4 q6 q10) (Params.b_le (Quote.s c))
                                                                                                                have q50 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q4 q14 4 q11 17 rfl rfl) q49
                                                                                                                have q54 := fun (q52 : Tropic.Good q4 true true q8) => Iff.mp (Tropic.Op.ltNot q4 q7 q6) (HB.lt q5) (@Iff.mpr _ _
                                                                                                                  (@Tropic.Op.leSub q4 q6 q7) q52)
                                                                                                                have q56 := fun (q1 : ¬0 ≤ Slot.mu (Quote.s c) * q2) => have q43 := (fun (q41 : Tropic.Good q4 true false q2) =>
                                                                                                                  have q42 := (Tropic.Step.prod_sign q4 q25 q2 (Slot.mu (Quote.s c) * q2) rfl false false q34 q41 :); (q1 q42 :) :);
                                                                                                                  have q45 := (fun (q23 : Tropic.Good q4 true false q6) => have q35 := (Tropic.Step.prod_sign q4 q25 (Tropic.Op.inv q4 q6) q12
                                                                                                                  (Tropic.Op.divRow q4 q25 q6) false false q34 (@Iff.mpr _ _ (@Tropic.Step.inv_good q4 q6 _ rfl _ _) q23) :);
                                                                                                                  have q36 := (Tropic.Lin.ofGood _ _ _ q2 false _ _ (Tropic.spot_intro q4 q14 7 q12 17 rfl rfl) q35 :);
                                                                                                                  have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 7)) q36 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                  (Nat.pow 17 5))) q38 :); have q40 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q14 _ q2 _
                                                                                                                  (@Tropic.Lin.radd q4 q14 q13 _ (@Tropic.spot_intro q4 q14 5 q13 17 rfl rfl) q2 _
                                                                                                                  (Tropic.spot_intro q4 q14 6 q2 17 rfl rfl) q12 _ (@Tropic.spot_intro q4 q14 7 q12 17 rfl rfl)
                                                                                                                  (@Tropic.Op.subRow q4 q12 q2))) _ q39 :); (Tropic.Lin.finish q4 q14 true q2 false (Tropic.Pack.spot (Nat.pow 17 6))
                                                                                                                  (Tropic.spot_intro q4 q14 6 q2 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                  (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7)))) (Tropic.Pack.plus
                                                                                                                  (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))) q40 0
                                                                                                                  (@Tropic.checked q4 q14 _ 17 rfl rfl) q43 :) :); have q47 := (fun (q22 : Tropic.Promo q4 true q8 q6) =>
                                                                                                                  Tropic.Step.promo_sign _ _ _ _ q22 (Tropic.Step.sign_cover _ _ q45) :); have q48 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                                                                  (Tropic.spot_intro q4 q14 2 q6 17 rfl rfl) q47 :); have q51 := (Tropic.Lin.plus q4 q14 true q8 (Tropic.Pack.swap
                                                                                                                  (Tropic.Pack.spot (Nat.pow 17 2))) q48 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))) q50 :);
                                                                                                                  (Tropic.Lin.finish q4 q14 true q8 true (Tropic.Pack.spot (Nat.pow 17 0)) (@Tropic.spot_intro _ _ 0 _ 17 rfl rfl)
                                                                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                     (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                     (Nat.pow 17 2))))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                                     (Nat.pow 17 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 1)) 2)))) (Tropic.Pack.plus
                                                                                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                     (Nat.pow 17 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.swap
                                                                                                                     (Tropic.Pack.spot (Nat.pow 17 4))))) (Tropic.Lin.plus _ _ _ _ _ q21 _ q51) 1 (@Tropic.checked q4 q14 _ 17 rfl rfl) q54 :)
                                                                                                                exact Classical.byContradiction q56)]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 _
   let q2 := z.toParams
   let q3 := q2.toSettings
   let q4 := q3.G
   let q5 := Params.limit q2 c
   have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
   let q9 := Scale.v q4
   let q10 := Quote.floor c
   let q11 := Tropic.Step.one q8
   let q13 := Scale.res q4 q10
   let q14 := q10 - Scale.R.val q13
   have q15 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
   let q16 := q3.bar
   have q17 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q3.u) q16 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
   have q18 := Tropic.Step.cmp_link q8 (Scale.v q3.r) q16 q11 (And.left q15) (Tropic.Step.cmp_z _ _ _ _ q17)
   have q19 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 12) 17 rfl)
   have q20 := @Iff.mp _ (¬Tropic.Cmp q8 (Ej 12) (Ej 17) q11) (@Iff.refl _) q19
   let q21 := Ej 0
   have q22 := Tropic.Mag.rootMark q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Ej 12) q9) (Slack 600000000)) (Slack 580000000)) q21)
   have q23 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q22)
   have q24 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q23)
   let q25 := max (Scale.R.val (gain b c f / amount b) - 50 * Params.target q2 c) 0
   let q26 := Scale.v (EjS 17)
   let q27 := Tropic.Step.cost q8 q26
   let q28 := Scale.R.val (qi3 / amount b) - q5
   let q29 := max q28 0
   let q30 := Tropic.Step.zero q8
   let q31 := Tropic.Op.sub q8 q29 q30
   let q32 := Slack 0
   let q33 := Scale.R.val (amount b)
   let q34 := Scale.R.val (gain b c f)
   let q35 := q34 / q33
   let q36 := Plates.costCart z c (Params.replace q2 f i A) ⊥
   let q37 := q36 - Plates.costCart z c f ⊥
   let q38 := Scale.R.val q37 / q33
   let q39 := Scale.R.val (gain b c f / amount b + q13) + Scale.R.val (q37 / amount b)
   have q40 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 48)
   let q41 := Scale.R.val q36 - Scale.R.val (Plates.costCart z c f ⊥)
   let q42 := max q41 0
   let q43 := Tropic.Op.inv q8 q33
   let q44 := Q 510000000
   let q45 : (Tropic.Basis q8) := { base := 43, env := Tropic.fork q8 20 (Tropic.fork q8 9 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q11) fun h => q10) (Tropic.fork q8 2 (fun h => q25) (Tropic.fork q8 3 (fun h =>
                                      Tropic.Op.sub q8 q9 q26) fun h => q26))) (Tropic.fork q8 6 (Tropic.fork q8 5 (fun h => q9) fun h => q27) (Tropic.fork q8 7 (fun h => Tropic.Step.cost q8 q9) (Tropic.fork q8 8 (fun h => Ej 17) fun h =>
                                      q14)))) (Tropic.fork q8 14 (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => q29) fun h => q31) (Tropic.fork q8 12 (fun h => Slack 580000000) (Tropic.fork q8 13 (fun h => Tropic.Step.cost q8
                                      (Slack 580000000)) fun h => q32))) (Tropic.fork q8 17 (Tropic.fork q8 15 (fun h => Tropic.Step.cost q8 q21) (Tropic.fork q8 16 (fun h => q21) fun h => Ej 12)) (Tropic.fork q8 18 (fun h =>
                                      Tropic.Step.cost q8 (Ej 12)) (Tropic.fork q8 19 (fun h => q28) fun h => q5))))) (Tropic.fork q8 31 (Tropic.fork q8 25 (Tropic.fork q8 22 (Tropic.fork q8 21 (fun h => Scale.R.val qi3 / q33) fun h =>
     Tropic.Op.sub q8 q29 q28) (Tropic.fork q8 23 (fun h => q30) (Tropic.fork q8 24 (fun h => Scale.R.val (gain b c f / amount b) - 50 * Params.target q2 c) fun h => 50 * Params.target q2 c))) (Tropic.fork q8 28 (Tropic.fork q8 26 (fun h =>
     q35) (Tropic.fork q8 27 (fun h => Tropic.Op.sub q8 q25 (Scale.R.val (gain b c f / amount b) - 50 * Params.target q2 c)) fun h => Scale.R.val q13)) (Tropic.fork q8 29 (fun h => Scale.R.val (gain b c f / amount b) + Scale.R.val q13)
     (Tropic.fork q8 30 (fun h => q38) fun h => q39)))) (Tropic.fork q8 36 (Tropic.fork q8 33 (Tropic.fork q8 32 (fun h => Tropic.Op.sub q8 (Scale.R.val qi3 / q33) q39) fun h => q10 + 50 * Params.target q2 c) (Tropic.fork q8 34 (fun h =>
     Tropic.Op.sub q8 (q10 + 50 * Params.target q2 c) q5) (Tropic.fork q8 35 (fun h => Tropic.Op.sub q8 q42 q41) fun h => q41))) (Tropic.fork q8 39 (Tropic.fork q8 37 (fun h => q42) (Tropic.fork q8 38 (fun h => q33) fun h => q43))
     (Tropic.fork q8 40 (fun h => Tropic.Op.sub q8 q32 q44) (Tropic.fork q8 41 (fun h => q44) fun h => Tropic.Op.sub q8 q21 q44))))) }
   have q46 := Tropic.spot_intro q8 q45 7 (Tropic.Step.cost q8 q9) 43 rfl rfl
   have q47 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q3.h) q9 q11) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q15))
   let q48 := Tropic.Step.two q8
   have q49 := Tropic.Mag.twoMark q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Ej 12) q9) (Slack 600000000)) (Slack 580000000)) q21)
   have q50 := Tropic.Mag.weak _ _ _ q48 _ _ (Tropic.spot_intro q8 q45 5 q9 43 rfl rfl) _ _ q46 (Tropic.Step.cost_lb q8 q9) (Tropic.Step.cmp_z _ _ _ _ q47) q49
   have q51 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q46 q24) _ q50
   have q55 := fun (q53 : Tropic.Good q8 false false q27) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q53)
   have q63 := Tropic.spot_intro q8 q45 3 (Tropic.Op.sub q8 q9 q26) 43 rfl rfl
   have q64 := @congrArg _ (NSA.Obj.El (fixed ℝ)) _ _ Scale.v (@Rooted.mid _ qi1)
   have q65 := @Iff.mp _ (Tropic.Good q8 false false (Tropic.Op.sub q8 q9 q26)) (Tropic.Op.eqSub q8 q9 q26) q64
   have q69 := fun (q61 : ¬Tropic.Cmp q8 q48 q9 q26) => have q62 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q8 q45 4 q26 43 rfl rfl) q61 :); have q66 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 4))) q62 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 3))) (Tropic.Lin.ofGood _ _ false q9 true _ _ q63 q65) :); have q67 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q45 _ q9 _ (@Tropic.Lin.radd q8 q45 _ _
     (@Tropic.spot_intro q8 q45 3 _ 43 rfl rfl) q26 _ (Tropic.spot_intro q8 q45 4 q26 43 rfl rfl) q9 _ (Tropic.spot_intro q8 q45 5 q9 43 rfl rfl) (@Tropic.Op.subRow q8 q9 q26))) _ q66 :);
     (Tropic.Lin.finish q8 q45 false q9 true (Tropic.Pack.spot (Nat.pow 43 5)) (Tropic.spot_intro q8 q45 5 q9 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Pack.spot
        (Nat.pow 43 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 3))))) q67 0
        (@Tropic.checked q8 q45 _ 43 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q47) :)
   have q70 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q69) (Tropic.Step.cmp_z _ _ _ _ q47)
   have q71 := Tropic.Mag.weak _ _ _ q48 _ _ (Tropic.spot_intro q8 q45 4 q26 43 rfl rfl) _ _ (Tropic.spot_intro q8 q45 6 q27 43 rfl rfl) (Tropic.Step.cost_lb q8 q26) q70 (Tropic.Mag.twoMark q8 (Scale.v q3.h))
   have q72 := Tropic.Mag.plus _ _ _ _ q71 _ (@Tropic.Mag.weak q8 q45 _ q48 q9 _ (Tropic.spot_intro q8 q45 5 q9 43 rfl rfl) q26 _ (Tropic.spot_intro q8 q45 4 q26 43 rfl rfl) (Classical.byContradiction q69) (Tropic.Step.cmp_z _ _ _ _ q47)
     (Tropic.Mag.twoMark q8 (Scale.v q3.h)))
   have q74 := fun (q52 : Tropic.Cmp q8 q48 q27 q11) => have q56 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q45 6 q27 43 rfl rfl) _ _ (Tropic.spot_intro q8 q45 0 q11 43 rfl rfl) q52 q55 (Tropic.Mag.twoMark q8 (Scale.v q3.h)) :);
     have q57 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q45 _ _ (@Tropic.Mag.negUnit q8 q45 _ (@Tropic.Mag.ofOne q8 q45 _ (Tropic.spot_intro q8 q45 0 q11 43 rfl rfl)))) _ q56 :); have q58 := (Tropic.Mag.forceMark _ _ _ _ _
     (Tropic.spot_intro q8 q45 6 q27 43 rfl rfl) _ q57 (@Tropic.checked q8 q45 _ 43 rfl rfl) :); have q59 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q8 q45 6 q27 43 rfl rfl) q58 :); have q60 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q8 q45 _ _ (@Tropic.Mag.ofOne q8 q45 _ (Tropic.spot_intro q8 q45 0 q11 43 rfl rfl))) _ q59 :); have q73 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q45 0 q11 43 rfl rfl) _ _
     (Tropic.spot_intro q8 q45 5 q9 43 rfl rfl) q47 q18 _ (Tropic.Mag.plus _ _ _ _ q60 _ q72) (@Tropic.checked q8 q45 _ 43 rfl rfl) :); (Tropic.Mag.finish _ _ q73 :)
   have q75 := Tropic.Mag.weak _ _ _ q48 _ _ (Tropic.spot_intro q8 q45 6 q27 43 rfl rfl) _ _ (Tropic.spot_intro q8 q45 4 q26 43 rfl rfl) (Tropic.Step.cost_ub _ _ q74) q55 q49
   have q81 := fun (q76 : ¬Tropic.Cmp q8 q48 q26 q9) => have q77 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q45 5 q9 43 rfl rfl) q76 :); have q78 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 5)) q77
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 3))) (Tropic.Lin.ofGood _ _ false q26 true _ _ q63 q65) :); have q79 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q45 _ q26 _ (@Tropic.Lin.radd q8 q45 _ _ q63 q26 _
     (Tropic.spot_intro q8 q45 4 q26 43 rfl rfl) q9 _ (Tropic.spot_intro q8 q45 5 q9 43 rfl rfl) (@Tropic.Op.subRow q8 q9 q26))) _ q78 :);
     (Tropic.Lin.finish q8 q45 false q26 false (Tropic.Pack.spot (Nat.pow 43 4)) (Tropic.spot_intro q8 q45 4 q26 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Pack.spot
        (Nat.pow 43 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 3))))) q79 0 (@Tropic.checked q8 q45 _ 43 rfl rfl) q70 :)
   have q82 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q45 4 q26 43 rfl rfl) _ _ (Tropic.spot_intro q8 q45 5 q9 43 rfl rfl) (Classical.byContradiction q81) q70 q49
   have q83 := Tropic.Mag.plus _ _ _ _ q51 _ (Tropic.Mag.plus _ _ _ _ q75 _ q82)
   have q84 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q8 _ 6 _ 43 rfl rfl) _ q83 (@Tropic.checked q8 q45 _ 43 rfl rfl)
   have q85 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q45 8 (Ej 17) 43 rfl rfl) _ _ (Tropic.spot_intro q8 q45 0 q11 43 rfl rfl) (And.right (EjS_cmp 17)) (Tropic.Step.cmp_z _ _ _ _ q20) q84
   have q86 := Tropic.checked q8 q45 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 43 8))))) 43 rfl rfl
   have q87 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q45 0 q11 43 rfl rfl) _ _ (Tropic.spot_intro q8 q45 8 (Ej 17) 43 rfl rfl) q20 q18 _ q85 q86
   have q89 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q45 _ (@Tropic.Lin.radd q8 q45 q28 _ (@Tropic.spot_intro q8 q45 19 q28 43 rfl rfl) q5 _ (@Tropic.spot_intro q8 q45 20 q5 43 rfl rfl) _ _
     (@Tropic.spot_intro q8 q45 21 _ 43 rfl rfl) (@Tropic.Op.subRow q8 _ q5))) _ (@Tropic.Lin.radd q8 q45 _ _ (@Tropic.spot_intro q8 q45 22 _ 43 rfl rfl) q28 _ (@Tropic.spot_intro q8 q45 19 q28 43 rfl rfl) q29 _
     (@Tropic.spot_intro q8 q45 10 q29 43 rfl rfl) (@Tropic.Op.subRow q8 q29 q28))
   have q90 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q45 _ _ (@Tropic.spot_intro q8 q45 24 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q8 q45 25 _ 43 rfl rfl) q35 _ (@Tropic.spot_intro q8 q45 26 q35 43 rfl rfl)
     (@Tropic.Op.subRow q8 q35 _)) _ (@Tropic.Lin.rzNeg q8 q45 _ (@Tropic.Lin.radd q8 q45 _ _ (@Tropic.spot_intro q8 q45 27 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q8 q45 24 _ 43 rfl rfl) q25 _ (@Tropic.spot_intro q8 q45 2 q25 43 rfl rfl)
     (@Tropic.Op.subRow q8 q25 _)))
   have q91 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q45 _ (@Tropic.Lin.radd q8 q45 q31 _ (Tropic.spot_intro q8 q45 11 q31 43 rfl rfl) q30 _ (@Tropic.spot_intro q8 q45 23 q30 43 rfl rfl) q29 _
     (@Tropic.spot_intro q8 q45 10 q29 43 rfl rfl) (@Tropic.Op.subRow q8 q29 q30))) _ q90
   have q92 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q45 q35 _ (@Tropic.spot_intro q8 q45 26 q35 43 rfl rfl) _ _ (@Tropic.spot_intro q8 q45 28 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q8 q45 29 _ 43 rfl rfl) rfl) _
     (@Tropic.Lin.rzPlus q8 q45 _ (@Tropic.Lin.radd q8 q45 _ _ (@Tropic.spot_intro q8 q45 29 _ 43 rfl rfl) q38 _ (@Tropic.spot_intro q8 q45 30 q38 43 rfl rfl) q39 _ (@Tropic.spot_intro q8 q45 31 q39 43 rfl rfl) rfl) _
     (@Tropic.Lin.radd q8 q45 _ _ (@Tropic.spot_intro q8 q45 32 _ 43 rfl rfl) q39 _ (@Tropic.spot_intro q8 q45 31 q39 43 rfl rfl) _ _ (@Tropic.spot_intro q8 q45 21 _ 43 rfl rfl) (@Tropic.Op.subRow q8 _ q39)))
   have q93 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q45 _ _ (@Tropic.spot_intro q8 q45 34 _ 43 rfl rfl) q5 _ (@Tropic.spot_intro q8 q45 20 q5 43 rfl rfl) _ _ (@Tropic.spot_intro q8 q45 33 _ 43 rfl rfl) (@Tropic.Op.subRow q8 _ q5)) _
     (@Tropic.Lin.rzNeg q8 q45 _ (@Tropic.Lin.radd q8 q45 q14 _ (Tropic.spot_intro q8 q45 9 q14 43 rfl rfl) _ _ (@Tropic.spot_intro q8 q45 28 _ 43 rfl rfl) q10 _ (@Tropic.spot_intro q8 q45 1 q10 43 rfl rfl) (@Tropic.Op.subRow q8 q10 _)))
   have q94 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q45 _ (@Tropic.Lin.radd q8 q45 q10 _ (@Tropic.spot_intro q8 q45 1 q10 43 rfl rfl) _ _ (@Tropic.spot_intro q8 q45 25 _ 43 rfl rfl) _ _
     (@Tropic.spot_intro q8 q45 33 _ 43 rfl rfl) rfl)) _ q93
   have q95 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q89 _ q91) _ (Tropic.Lin.rzPlus _ _ _ q92 _ q94)
   have q96 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q30)
   have q97 := Tropic.Lin.ofGood _ _ _ q31 _ _ _ (Tropic.spot_intro q8 q45 23 q30 43 rfl rfl) q96
   have q98 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q31 _ q95) (Tropic.Pack.spot (Nat.pow 43 23)) q97
   have q101 := Tropic.Lin.ofZero _ _ false q29 _ (@Tropic.Lin.rzNeg q8 q45 _ (@Tropic.Lin.radd q8 q45 q31 _ (Tropic.spot_intro q8 q45 11 q31 43 rfl rfl) q30 _ (Tropic.spot_intro q8 q45 23 q30 43 rfl rfl) q29 _
     (Tropic.spot_intro q8 q45 10 q29 43 rfl rfl) (@Tropic.Op.subRow q8 q29 q30)))
   have q102 := Tropic.Lin.ofGood _ _ false q29 false _ _ (Tropic.spot_intro q8 q45 23 q30 43 rfl rfl) rfl
   have q124 := @Iff.mp _ (¬Tropic.Cmp q8 (Ej 12) q11 q42) (@Iff.refl _) (k _ a)
   have q126 := Tropic.Lin.ofZero _ _ true q41 _ (@Tropic.Lin.rzNeg q8 q45 _ (@Tropic.Lin.radd q8 q45 _ _ (@Tropic.spot_intro q8 q45 35 _ 43 rfl rfl) q41 _ (Tropic.spot_intro q8 q45 36 q41 43 rfl rfl) q42 _
     (Tropic.spot_intro q8 q45 37 q42 43 rfl rfl) (@Tropic.Op.subRow q8 q42 q41)))
   have q128 := Tropic.Lin.ofGood _ _ true q41 false _ _ (@Tropic.spot_intro q8 q45 35 _ 43 rfl rfl) (Tropic.Op.maxX q8 q41 q30)
   have q133 := fun (q131 : ¬Tropic.Good q8 true false q43) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val q4 0) q33) (¬Tropic.Good q8 true true q33) (Tropic.Op.ltNot q8 q30 q33) (Iff.mp (@RTrop.lt q4 0 (amount b)) pos)
     (@Iff.mp _ _ (@Tropic.Step.inv_good q8 q33 q43 rfl _ _) (@Tropic.Step.sign_cover q8 q43 q131))
   have q147 := fun (q143 : Tropic.Good q8 false false q33) => have q144 := (Iff.mpr (Tropic.Step.inv_good q8 q33 q43 rfl false false) q143 :); have q145 := (Iff.mp (Tropic.Step.inv_good q8 q33 q43 rfl true true)
     (Tropic.Step.of_zero _ _ true q144) :); (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val q4 0) q33) (¬Tropic.Good q8 true true q33) (Tropic.Op.ltNot q8 q30 q33) (Iff.mp (@RTrop.lt q4 0 (amount b)) pos) q145 :)
   have q148 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q8 q45 38 q33 43 rfl rfl) _ _ (Tropic.spot_intro q8 q45 39 q43 43 rfl rfl) rfl q147
   let q149 := Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Ej 12) (Slack 600000000)) (Slack 580000000)) q21
   have q150 := Tropic.Mag.ofUnit _ _ q149 _ (Tropic.Mag.negUnit _ _ _ q148)
   have q151 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q45 _ _ (@Tropic.Mag.ofOne q8 q45 _ (Tropic.spot_intro q8 q45 0 q11 43 rfl rfl))) _ q150
   have q152 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q8 q149 _ _ (@Tropic.Mag.leftMark q8 q149 _ q21 (@Tropic.Mag.rootMark q8 q149)))
   have q154 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q8 q149 _ _ (@Tropic.Mag.leftMark q8 q149 _ q21 (@Tropic.Mag.rootMark q8 q149)))
   have q155 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q45 0 q11 43 rfl rfl) _ _ (Tropic.spot_intro q8 q45 38 q33 43 rfl rfl) big q18 q154
   have q161 := Tropic.spot_intro q8 q45 12 (Slack 580000000) 43 rfl rfl
   have q162 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q45 0 q11 43 rfl rfl)
   have q163 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q45 13 _ 43 rfl rfl) (@Tropic.Mag.rightMark q8 q149 _ _ (@Tropic.Mag.leftMark q8 q149 _ q21 (@Tropic.Mag.rootMark q8 q149)))
   have q164 := @Nat.le_of_ble_eq_true (Nat.succ 580000000) 600000000 rfl
   have q165 := @Iff.mp _ (¬Tropic.Cmp q8 (Slack 600000000) (Slack 580000000) q11) (@Iff.refl _) (Slack_gap q164)
   have q166 := Tropic.Mag.weak _ _ _ q48 _ _ q161 _ _ (@Tropic.spot_intro q8 q45 13 _ 43 rfl rfl) (Tropic.Step.cost_lb q8 (Slack 580000000)) (Tropic.Step.cmp_z _ _ _ _ q165) (Tropic.Mag.twoMark q8 q149)
   have q167 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q149 _ q162) _ (Tropic.Mag.plus _ _ _ _ q163 _ q166)
   have q168 := Tropic.checked q8 q45 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 13))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 12))))))) 43 rfl rfl
   have q169 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q45 0 q11 43 rfl rfl) _ _ q161 q165 q18 _ q167 q168
   have q170 := Tropic.spot_intro q8 q45 15 (Tropic.Step.cost q8 q21) 43 rfl rfl
   have q171 := Tropic.Mag.marked _ _ _ _ _ q170 (@Tropic.Mag.rightMark q8 q149 _ q21 (@Tropic.Mag.rootMark q8 q149))
   have q172 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q149 _ q162) _ q171
   have q174 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q45 _ _ (@Tropic.spot_intro q8 q45 40 _ 43 rfl rfl) q44 _ (@Tropic.spot_intro q8 q45 41 q44 43 rfl rfl) q32 _ (Tropic.spot_intro q8 q45 14 q32 43 rfl rfl)
     (@Tropic.Op.subRow q8 q32 q44)) _ (@Tropic.Lin.rzNeg q8 q45 _ (@Tropic.Lin.radd q8 q45 _ _ (@Tropic.spot_intro q8 q45 42 _ 43 rfl rfl) q44 _ (@Tropic.spot_intro q8 q45 41 q44 43 rfl rfl) q21 _
     (Tropic.spot_intro q8 q45 16 q21 43 rfl rfl) (@Tropic.Op.subRow q8 q21 q44)))
   have q175 := And.right (And.right (And.right (Slack_growth 0)))
   have q176 := @Iff.mp _ (Tropic.Good q8 false false (Tropic.Op.sub q8 q32 q44)) (Tropic.Op.eqSub q8 q32 q44) q175
   have q177 := Tropic.Lin.ofGood _ _ _ q32 _ _ _ (@Tropic.spot_intro q8 q45 40 _ 43 rfl rfl) (Tropic.Step.of_zero _ _ true q176)
   have q178 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q32 _ q174) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 40))) q177
   have q180 := @Iff.mp _ (Tropic.Good q8 false false (Tropic.Op.sub q8 q21 q44)) (Tropic.Op.eqSub q8 q21 q44) (And.left (And.right (Ej_trigger 17)))
   have q181 := Tropic.Lin.ofGood _ _ _ q32 _ _ _ (@Tropic.spot_intro q8 q45 42 _ 43 rfl rfl) (Tropic.Step.of_zero _ _ false q180)
   have q184 := fun (q173 : ¬Tropic.Promo q8 true q32 q21) => have q179 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q45 16 q21 43 rfl rfl) q173 :); have q182 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 16))) q179 (Tropic.Pack.spot (Nat.pow 43 42)) q181 :); (Tropic.Lin.finish q8 q45 true q32 true (Tropic.Pack.spot (Nat.pow 43 14)) (Tropic.spot_intro q8 q45 14 q32 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 40)) (Tropic.Pack.spot (Nat.pow 43 41))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                           (Nat.pow 43 14)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 42)) (Tropic.Pack.spot (Nat.pow 43 41))) (Tropic.Pack.swap
                                                                           (Tropic.Pack.spot (Nat.pow 43 16)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 40)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 16)))
                                                                           (Tropic.Pack.spot (Nat.pow 43 42)))) (Tropic.Lin.plus _ _ _ _ _ q178 _ q182) 0 (@Tropic.checked q8 q45 _ 43 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q8 q30 q32)
     (@And.left _ _ (Slack_growth 0))) :)
   have q185 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q184)
   have q186 := @Nat.le_of_ble_eq_true (Nat.succ 0) 580000000 rfl
   have q187 := @Iff.mp _ (¬Tropic.Cmp q8 (Slack 580000000) q32 q11) (@Iff.refl _) (Slack_gap q186)
   have q188 := Tropic.Step.cmp_link _ q48 _ _ q185 (Tropic.Step.cmp_z _ _ _ _ q187)
   have q189 := Tropic.Mag.weak _ _ _ q48 _ _ (Tropic.spot_intro q8 q45 16 q21 43 rfl rfl) _ _ q170 (Tropic.Step.cost_lb q8 q21) q188 (Tropic.Mag.twoMark q8 q149)
   have q190 := Tropic.Mag.weak _ _ _ q48 _ _ (Tropic.spot_intro q8 q45 14 q32 43 rfl rfl) _ _ (Tropic.spot_intro q8 q45 16 q21 43 rfl rfl) q185 (Tropic.Step.cmp_z _ _ _ _ q187) (Tropic.Mag.twoMark q8 q149)
   have q191 := Tropic.Mag.plus _ _ _ _ q172 _ (Tropic.Mag.plus _ _ _ _ q189 _ q190)
   have q192 := Tropic.checked q8 q45 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 16)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 16))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 14))))))) 43 rfl rfl
   have q193 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q45 0 q11 43 rfl rfl) _ _ (Tropic.spot_intro q8 q45 14 q32 43 rfl rfl) q187 q18 _ q191 q192
   have q195 := Tropic.spot_intro q8 q45 18 (Tropic.Step.cost q8 (Ej 12)) 43 rfl rfl
   have q196 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 12 rfl)
   have q197 := @Iff.mp _ (¬Tropic.Cmp q8 q21 (Ej 12) q11) (@Iff.refl _) q196
   have q198 := Tropic.Mag.weak _ _ _ q48 _ _ (Tropic.spot_intro q8 q45 17 (Ej 12) 43 rfl rfl) _ _ q195 (Tropic.Step.cost_lb q8 (Ej 12)) (Tropic.Step.cmp_z _ _ _ _ q197) (Tropic.Mag.twoMark q8 q149)
   have q199 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q195 q154) _ q198
   have q200 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q149 _ q162) _ q199
   have q201 := Tropic.checked q8 q45 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 17)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 18))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 18)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 17))))))) 43 rfl rfl
   have q202 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q45 0 q11 43 rfl rfl) _ _ (Tropic.spot_intro q8 q45 17 (Ej 12) 43 rfl rfl) q197 q18 _ q200 q201
   have q206 := Tropic.Lin.ofGood _ _ true q31 false _ _ (@Tropic.spot_intro q8 q45 27 _ 43 rfl rfl) (@Tropic.Op.maxX q8 _ q30)
   have q208 := Tropic.spot_intro q8 q45 32 (Tropic.Op.sub q8 (Scale.R.val qi3 / q33) q39) 43 rfl rfl
   have q209 := @Iff.mp (Scale.R.val (qi3 / amount b) ≤ Scale.R.val (gain b c f / amount b + q13 + q37 / amount b)) (Tropic.Good q8 true true (Tropic.Op.sub q8 (Scale.R.val qi3 / q33) q39)) (Tropic.Op.leSub q8 (Scale.R.val qi3 / q33) q39)
     (@Iff.mp _ _ (@RTrop.le q4 _ _) u)
   have q211 := Tropic.spot_intro q8 q45 34 (Tropic.Op.sub q8 (q10 + 50 * Params.target q2 c) q5) 43 rfl rfl
   have q212 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 (q10 + 50 * Params.target q2 c) q5)) (@Tropic.Op.leSub q8 _ q5) v
   have q224 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q45 _ _ q162) _ (@Tropic.Mag.plus q8 q45 _ _ (@Tropic.Mag.marked q8 q45 _ _ _ (@Tropic.spot_intro q8 q45 13 _ 43 rfl rfl) (@Tropic.Mag.rightMark q8 _ _ _
     (Tropic.Mag.leftMark _ _ _ _ q22))) _ (@Tropic.Mag.weak q8 q45 _ q48 _ _ q161 _ _ (@Tropic.spot_intro q8 q45 13 _ 43 rfl rfl) (Tropic.Step.cost_lb q8 (Slack 580000000)) (Tropic.Step.cmp_z _ _ _ _ q165) q49))
   have q225 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q45 0 q11 43 rfl rfl) _ _ q161 q165 q18 _ q224 q168
   have q227 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q45 _ _ (@Tropic.Mag.ofUnit q8 q45 _ _ q162) _ (@Tropic.Mag.marked q8 q45 _ q21 _ q170 (@Tropic.Mag.rightMark q8 _ _ q21 q22))) _ (@Tropic.Mag.plus q8 q45 _ _
     (@Tropic.Mag.weak q8 q45 _ q48 q21 _ (Tropic.spot_intro q8 q45 16 q21 43 rfl rfl) _ _ q170 (Tropic.Step.cost_lb q8 q21) q188 q49) _ (@Tropic.Mag.weak q8 q45 _ q48 q32 _ (Tropic.spot_intro q8 q45 14 q32 43 rfl rfl) q21 _
     (Tropic.spot_intro q8 q45 16 q21 43 rfl rfl) q185 (Tropic.Step.cmp_z _ _ _ _ q187) q49))
   have q228 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q45 0 q11 43 rfl rfl) _ _ (Tropic.spot_intro q8 q45 14 q32 43 rfl rfl) q187 q18 _ q227 q192
   have q229 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q45 _ _ q162) _ (@Tropic.Mag.plus q8 q45 _ _ (@Tropic.Mag.marked q8 q45 _ _ _ q195 (@Tropic.Mag.leftMark q8 _ _ q9 (Tropic.Mag.leftMark _ _ _ _ q23))) _
     (@Tropic.Mag.weak q8 q45 _ q48 _ _ (Tropic.spot_intro q8 q45 17 (Ej 12) 43 rfl rfl) _ _ q195 (Tropic.Step.cost_lb q8 (Ej 12)) (Tropic.Step.cmp_z _ _ _ _ q197) q49))
   have q230 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q45 0 q11 43 rfl rfl) _ _ (Tropic.spot_intro q8 q45 17 (Ej 12) 43 rfl rfl) q197 q18 _ q229 q201
   have q236 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q45 _ (@Tropic.Lin.radd q8 q45 q28 _ (@Tropic.spot_intro q8 q45 19 q28 43 rfl rfl) q5 _ (@Tropic.spot_intro q8 q45 20 q5 43 rfl rfl) _ _
     (@Tropic.spot_intro q8 q45 21 _ 43 rfl rfl) (@Tropic.Op.subRow q8 _ q5))) _ (@Tropic.Lin.rzPlus q8 q45 _ (@Tropic.Lin.radd q8 q45 _ _ (@Tropic.spot_intro q8 q45 22 _ 43 rfl rfl) q28 _ (@Tropic.spot_intro q8 q45 19 q28 43 rfl rfl) q29 _
     (Tropic.spot_intro q8 q45 10 q29 43 rfl rfl) (@Tropic.Op.subRow q8 q29 q28)) _ (@Tropic.Lin.radd q8 q45 _ _ (@Tropic.spot_intro q8 q45 24 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q8 q45 25 _ 43 rfl rfl) q35 _
     (@Tropic.spot_intro q8 q45 26 q35 43 rfl rfl) (@Tropic.Op.subRow q8 q35 _)))
   have q237 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q45 _ (@Tropic.Lin.radd q8 q45 _ _ (@Tropic.spot_intro q8 q45 27 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q8 q45 24 _ 43 rfl rfl) q25 _ (Tropic.spot_intro q8 q45 2 q25 43 rfl rfl)
     (@Tropic.Op.subRow q8 q25 _))) _ (@Tropic.Lin.radd q8 q45 _ _ q208 q39 _ (@Tropic.spot_intro q8 q45 31 q39 43 rfl rfl) _ _ (@Tropic.spot_intro q8 q45 21 _ 43 rfl rfl) (@Tropic.Op.subRow q8 _ q39))
   have q238 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q45 _ (@Tropic.Lin.radd q8 q45 q10 _ (Tropic.spot_intro q8 q45 1 q10 43 rfl rfl) _ _ (@Tropic.spot_intro q8 q45 25 _ 43 rfl rfl) _ _
     (@Tropic.spot_intro q8 q45 33 _ 43 rfl rfl) rfl)) _ (@Tropic.Lin.radd q8 q45 _ _ q211 q5 _ (@Tropic.spot_intro q8 q45 20 q5 43 rfl rfl) _ _ (@Tropic.spot_intro q8 q45 33 _ 43 rfl rfl) (@Tropic.Op.subRow q8 _ q5))
   have q239 := Tropic.Lin.rzPlus _ _ _ q236 _ (Tropic.Lin.rzPlus _ _ _ q237 _ q238)
   have q242 := Tropic.Lin.ofZero _ _ true q29 _ (@Tropic.Lin.rzNeg q8 q45 _ (@Tropic.Lin.radd q8 q45 q31 _ (Tropic.spot_intro q8 q45 11 q31 43 rfl rfl) q30 _ (Tropic.spot_intro q8 q45 23 q30 43 rfl rfl) q29 _
     (Tropic.spot_intro q8 q45 10 q29 43 rfl rfl) (@Tropic.Op.subRow q8 q29 q30)))
   have q243 := Tropic.Lin.ofGood _ _ _ q29 _ _ _ (Tropic.spot_intro q8 q45 23 q30 43 rfl rfl) q96
   have q244 := Tropic.Lin.ofGood _ _ true q29 false _ _ (Tropic.spot_intro q8 q45 11 q31 43 rfl rfl) (Tropic.Op.maxY q8 q28 q30)
   have q245 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 23)) q243 (Tropic.Pack.spot (Nat.pow 43 11)) q244
   have q247 := fun (q241 : ¬Tropic.Good q8 true false q29) => Tropic.Lin.finish q8 q45 true q29 false (Tropic.Pack.spot (Nat.pow 43 10)) (Tropic.spot_intro q8 q45 10 q29 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 11)) (Tropic.Pack.spot (Nat.pow 43 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 10))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 23)) (Tropic.Pack.spot (Nat.pow 43 11))))
     (Tropic.Lin.plus _ _ _ _ _ q242 _ q245) 0 (@Tropic.checked q8 q45 _ 43 rfl rfl) q241
   have q249 := fun (q240 : Tropic.Promo q8 false q10 q29) => Tropic.Step.promo_sign _ _ _ _ q240 (Classical.byContradiction q247)
   have q250 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q45 10 q29 43 rfl rfl) q249
   have q251 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q239) (Tropic.Pack.spot (Nat.pow 43 10)) q250
   have q258 := Tropic.checked q8 q45 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 26)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 26)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1)))))) 43 rfl rfl
   have q270 := Tropic.Lin.ofGood _ _ true q10 false _ _ (@Tropic.spot_intro q8 q45 27 _ 43 rfl rfl) (@Tropic.Op.maxX q8 _ q30)
   have q273 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 32))) (@Tropic.Lin.ofGood q8 q45 _ q10 _ _ _ q208 q209) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 34)))
     (@Tropic.Lin.ofGood q8 q45 _ q10 _ _ _ q211 q212)
   have q283 := @Scale.R.mod q4 (gain b c f / amount b + q13 + q37 / amount b)
   have q296 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q45 _ (@Tropic.Lin.radd q8 q45 q31 _ (Tropic.spot_intro q8 q45 11 q31 43 rfl rfl) q30 _ (Tropic.spot_intro q8 q45 23 q30 43 rfl rfl) q29 _
     (Tropic.spot_intro q8 q45 10 q29 43 rfl rfl) (@Tropic.Op.subRow q8 q29 q30))) _ (@Tropic.Lin.radd q8 q45 _ _ (@Tropic.spot_intro q8 q45 24 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q8 q45 25 _ 43 rfl rfl) q35 _
     (Tropic.spot_intro q8 q45 26 q35 43 rfl rfl) (@Tropic.Op.subRow q8 q35 _))
   have q297 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q89 _ q296) _ (Tropic.Lin.rzPlus _ _ _ q237 _ q238)
   have q298 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q31 _ q297) (Tropic.Pack.spot (Nat.pow 43 23)) q97
   have q303 := fun (q301 : Tropic.Good q8 false false q43) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val q4 0) q33) (¬Tropic.Good q8 true true q33) (Tropic.Op.ltNot q8 q30 q33) (Iff.mp (@RTrop.lt q4 0 (amount b)) pos)
     (@Iff.mp _ _ (Tropic.Step.inv_good q8 q33 q43 rfl true true) (@Tropic.Step.of_zero q8 q43 _ q301))
   have q314 := Tropic.Lin.ofGood _ _ true q31 false _ _ (Tropic.spot_intro q8 q45 1 q10 43 rfl rfl) (And.left (MeshLaw.floor m hc))
   have q315 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 1)) q314 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 34))) (Tropic.Lin.ofGood _ _ _ q31 _ _ _ q211 q212)
   have q316 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 32))) (Tropic.Lin.ofGood _ _ _ q31 _ _ _ q208 q209) _ q315
   have q335 := fun (q1 : ¬AlmostLE (Slack 600000000) (Scale.R.val (qi3 / amount b)) q5) => have q106 := (fun (q105 : ¬Tropic.Cmp q8 (Slack 600000000) q11 q29) => q1 (@Iff.mpr _ _ (@Iff.refl _) q105) :);
     have q107 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q106) q18 :); have q109 := (fun (q100 : ¬Tropic.Cmp q8 q48 q29 q31) => have q103 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q8 q45 11 q31 43 rfl rfl) q100 :); have q104 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 23)) q102 (Tropic.Pack.spot (Nat.pow 43 11)) q103 :); (Tropic.Lin.finish q8 q45 false q29 false (Tropic.Pack.spot
     (Nat.pow 43 10)) (Tropic.spot_intro q8 q45 10 q29 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 11)) (Tropic.Pack.spot (Nat.pow 43 23))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 43 10))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 23)) (Tropic.Pack.spot (Nat.pow 43 11)))) (Tropic.Lin.plus _ _ _ _ _ q101 _ q104) 0 (@Tropic.checked q8 q45 _ 43 rfl rfl) q107 :) :);
     have q111 := (fun (q99 : ¬Tropic.Good q8 false false (Tropic.Op.sub q8 q29 q28)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q109) q107 (Tropic.Op.maxComp q8 q28 q30 q99) :); have q112 := (Tropic.Step.of_zero _ _ true
     (Classical.byContradiction q111) :); have q113 := (Tropic.Lin.ofGood _ _ _ q31 _ _ _ (@Tropic.spot_intro q8 q45 22 _ 43 rfl rfl) q112 :); have q115 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q109) q107 :);
     have q117 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q45 0 q11 43 rfl rfl) _ _ (Tropic.spot_intro q8 q45 10 q29 43 rfl rfl) (Classical.byContradiction q106) q18 (Tropic.Mag.rootMark q8 (Slack 600000000)) :);
     have q120 := (fun (q114 : Tropic.Promo q8 true q31 q25) => have q116 := (Tropic.Step.cmp_link _ q48 _ _ (Tropic.Step.promo_cmp _ _ _ _ q114) q115 :); have q118 := (Tropic.Mag.plus _ _ _ _ q117 _ (@Tropic.Mag.plus q8 q45 _ _
     (@Tropic.Mag.weak q8 q45 _ q48 q29 _ (Tropic.spot_intro q8 q45 10 q29 43 rfl rfl) q31 _ (Tropic.spot_intro q8 q45 11 q31 43 rfl rfl) (Classical.byContradiction q109) q107 (@Tropic.Mag.twoMark q8 _)) _
     (@Tropic.Mag.weak q8 q45 _ q48 q31 _ (Tropic.spot_intro q8 q45 11 q31 43 rfl rfl) q25 _ (Tropic.spot_intro q8 q45 2 q25 43 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q114) q115 (@Tropic.Mag.twoMark q8 _))) :);
     have q119 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q45 2 q25 43 rfl rfl) _ _ (Tropic.spot_intro q8 q45 0 q11 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) p) q116 _ q118 (@Tropic.checked q8 q45 _ 43 rfl rfl) :);
     (Tropic.Mag.finish _ _ q119 :) :); have q121 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q45 2 q25 43 rfl rfl) q120 :); have q122 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 22))) q113
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2))) q121 :); have q153 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q45 0 q11 43 rfl rfl) _ _ (Tropic.spot_intro q8 q45 10 q29 43 rfl rfl)
     (Classical.byContradiction q106) q18 q152 :); have q156 := (Tropic.Mag.plus _ _ _ _ q151 _ (Tropic.Mag.plus _ _ _ _ q153 _ q155) :); have q204 := (fun (q123 : Tropic.Promo q8 true q31 q38) => have q135 := (fun
     (q130 : Tropic.Good q8 true true q41) => have q134 := (Tropic.Step.prod_sign q8 q41 q43 q38 (Tropic.Op.divRow q8 q41 q33) true false q130 (Classical.byContradiction q133) :); (Tropic.Step.promo_sign _ _ _ _ q123 q134 :) :);
     have q137 := (fun (q125 : ¬Tropic.Promo q8 true q41 q42) => have q127 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q45 37 q42 43 rfl rfl) q125 :); have q129 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 37))) q127 (Tropic.Pack.spot (Nat.pow 43 35)) q128 :); (Tropic.Lin.finish q8 q45 true q41 true (Tropic.Pack.spot (Nat.pow 43 36)) (Tropic.spot_intro q8 q45 36 q41 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 35)) (Tropic.Pack.spot (Nat.pow 43 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 37))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 37)))
     (Tropic.Pack.spot (Nat.pow 43 35)))) (Tropic.Lin.plus _ _ _ _ _ q126 _ q129) 0 (@Tropic.checked q8 q45 _ 43 rfl rfl) q135 :) :); have q138 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q137) :); have q142 := (fun
     (q139 : Tropic.Good q8 false false q41) => have q140 := (Tropic.Step.prod_left q8 q41 q43 q38 (Tropic.Op.divRow q8 q41 q33) q139 :); (Tropic.Step.cmp_link _ q48 _ _ (Tropic.Step.promo_cmp _ _ _ _ q123) q115 q140 :) :);
     have q157 := (Tropic.Mag.weak _ _ _ q48 _ _ (Tropic.spot_intro q8 q45 36 q41 43 rfl rfl) _ _ (Tropic.spot_intro q8 q45 37 q42 43 rfl rfl) q138 q142 (Tropic.Mag.twoMark q8 q149) :); have q158 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q8 q45 q149 _ (@Tropic.Mag.ofMul q8 q45 q41 _ (Tropic.spot_intro q8 q45 36 q41 43 rfl rfl) q43 _ (Tropic.spot_intro q8 q45 39 q43 43 rfl rfl) q38 _ (Tropic.spot_intro q8 q45 30 q38 43 rfl rfl)
     (Tropic.Op.divRow q8 q41 q33) (@Tropic.Step.cmp_link q8 q48 q31 q38 (Tropic.Step.promo_cmp _ _ _ _ q123) q115))) _ q157 :); have q159 := (Tropic.Mag.plus _ _ _ _ q158 _ (@Tropic.Mag.plus q8 q45 q149 _
     (@Tropic.Mag.weak q8 q45 q149 q48 q29 _ (Tropic.spot_intro q8 q45 10 q29 43 rfl rfl) q31 _ (Tropic.spot_intro q8 q45 11 q31 43 rfl rfl) (Classical.byContradiction q109) q107 (Tropic.Mag.twoMark q8 q149)) _
     (@Tropic.Mag.weak q8 q45 q149 q48 q31 _ (Tropic.spot_intro q8 q45 11 q31 43 rfl rfl) q38 _ (Tropic.spot_intro q8 q45 30 q38 43 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q123) q115 (Tropic.Mag.twoMark q8 q149))) :);
     have q160 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q45 37 q42 43 rfl rfl) _ _ (Tropic.spot_intro q8 q45 0 q11 43 rfl rfl) q124 (Tropic.Step.cmp_link _ q48 _ _ q138 q142) _ (Tropic.Mag.plus _ _ _ _ q156 _ q159)
     (@Tropic.checked q8 q45 _ 43 rfl rfl) :); have q194 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q160 q169) q193 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q194 q202) :) :);
     have q205 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q45 30 q38 43 rfl rfl) q204 :); have q207 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 27)) q206 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 30))) q205 :); have q219 := (fun (q216 : Tropic.Good q8 true true q31) => have q217 := (Tropic.Step.sign_zero _ q31 (Tropic.Op.maxY q8 q28 q30) q216 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q109) q107 q217 :) :); have q221 := (fun (q88 : ¬Tropic.Promo q8 false q31 q14) => have q210 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q45 9 q14 43 rfl rfl) q88 :);
     have q213 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 34))) (Tropic.Lin.ofGood _ _ _ q31 _ _ _ q211 q212) (Tropic.Pack.spot (Nat.pow 43 9)) q210 :); have q214 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 32))) (Tropic.Lin.ofGood _ _ _ q31 _ _ _ q208 q209) _ q213 :); have q215 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q98 _ q122) _ (Tropic.Lin.plus _ _ _ _ _ q207 _ q214) :);
     (Tropic.Lin.finish q8 q45 true q31 true (Tropic.Pack.spot (Nat.pow 43 11)) (Tropic.spot_intro q8 q45 11 q31 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 19)) (Tropic.Pack.spot (Nat.pow 43 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 21))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 43 22)) (Tropic.Pack.spot (Nat.pow 43 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 11)) (Tropic.Pack.spot
     (Nat.pow 43 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 24)) (Tropic.Pack.spot (Nat.pow 43 25))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 26)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 27)) (Tropic.Pack.spot (Nat.pow 43 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2)))))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 26)) (Tropic.Pack.spot (Nat.pow 43 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 29)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 43 29)) (Tropic.Pack.spot (Nat.pow 43 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 31)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 32)) (Tropic.Pack.spot (Nat.pow 43 31)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 21)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 1)) (Tropic.Pack.spot (Nat.pow 43 25))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 33))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 34)) (Tropic.Pack.spot (Nat.pow 43 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 33)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 9)) (Tropic.Pack.spot (Nat.pow 43 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1))))))))) (Tropic.Pack.spot (Nat.pow 43 23))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 43 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 27)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 30)))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 32))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 34))) (Tropic.Pack.spot (Nat.pow 43 9)))))) q215 0 (@Tropic.checked q8 q45 _ 43 rfl rfl) q219 :) :);
     have q222 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q221) :); have q232 := (fun (q12 : ¬Tropic.Cmp q8 q9 q11 q14) => have q223 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q45 9 q14 43 rfl rfl) _ _
     (Tropic.spot_intro q8 q45 0 q11 43 rfl rfl) q12 (Tropic.Step.cmp_link _ q48 _ _ q222 q115) _ (@Tropic.Mag.plus q8 q45 _ _ (@Tropic.Mag.weak q8 q45 _ _ q11 _ (Tropic.spot_intro q8 q45 0 q11 43 rfl rfl) q29 _
     (Tropic.spot_intro q8 q45 10 q29 43 rfl rfl) (Classical.byContradiction q106) q18 (@Tropic.Mag.rightMark q8 _ _ _ q23)) _ (@Tropic.Mag.plus q8 q45 _ _ (@Tropic.Mag.weak q8 q45 _ q48 q29 _
     (Tropic.spot_intro q8 q45 10 q29 43 rfl rfl) q31 _ (Tropic.spot_intro q8 q45 11 q31 43 rfl rfl) (Classical.byContradiction q109) q107 q49) _ (@Tropic.Mag.weak q8 q45 _ q48 q31 _ (Tropic.spot_intro q8 q45 11 q31 43 rfl rfl) q14 _
     (Tropic.spot_intro q8 q45 9 q14 43 rfl rfl) q222 q115 q49))) (@Tropic.checked q8 q45 _ 43 rfl rfl) :); have q226 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q87 q223) q225 :); have q231 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q226 q228) q230 :); (Tropic.Mag.finish _ _ q231 :) :); have q234 := (fun (q6 : Tropic.Cmp q8 q9 q10 q11) => @Iff.mp _ (¬Tropic.Cmp q8 q9 q11 q14) (@Iff.refl _) (@Tropic.Op.impApp _ _
     (@Scale.res_approx q4 q10) q6) (Classical.byContradiction q232) :); have q268 := (fun (q263 : Tropic.Promo q8 true q10 q25) => have q264 := (Tropic.Step.cmp_link _ q48 _ _ (Tropic.Step.promo_cmp _ _ _ _ q263)
     (Tropic.Step.cmp_z _ _ _ _ q234) :); have q265 := (Tropic.Mag.strong _ _ q9 _ _ _ (Tropic.spot_intro q8 q45 2 q25 43 rfl rfl) _ _ (Tropic.spot_intro q8 q45 0 q11 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) p) q264 :);
     have q266 := (Tropic.Mag.weak _ _ _ q48 _ _ (Tropic.spot_intro q8 q45 1 q10 43 rfl rfl) _ _ (Tropic.spot_intro q8 q45 2 q25 43 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q263) (Tropic.Step.cmp_z _ _ _ _ q234)
     (Tropic.Mag.twoMark q8 q9) :); have q267 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q45 0 q11 43 rfl rfl) _ _ (Tropic.spot_intro q8 q45 1 q10 43 rfl rfl) q234 q18 _ (Tropic.Mag.plus _ _ _ _ q265 _ q266)
     (@Tropic.checked q8 q45 _ 43 rfl rfl) :); (Tropic.Mag.finish _ _ q267 :) :); have q269 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q45 2 q25 43 rfl rfl) q268 :); have q271 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 43 2))) q269 (Tropic.Pack.spot (Nat.pow 43 27)) q270 :); have q278 := (fun (q276 : Tropic.Good q8 true true q10) => have q277 := (Tropic.Step.sign_zero q8 q10 (And.left (MeshLaw.floor m hc)) q276 :);
     (Tropic.Step.cmp_z _ _ _ _ q234 q277 :) :); have q287 := (fun (q253 : ¬Tropic.Good q8 false false q35) => have q256 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q45 26 q35 43 rfl rfl) _ _
     (Tropic.spot_intro q8 q45 0 q11 43 rfl rfl) (@Scale.R.mod q4 (gain b c f / amount b)) q253 (Tropic.Mag.rootMark q8 q9) :); have q260 := (fun (q255 : Tropic.Cmp q8 q48 q10 q35) => have q257 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q8 q45 1 q10 43 rfl rfl) _ _ (Tropic.spot_intro q8 q45 26 q35 43 rfl rfl) q255 (Tropic.Step.cmp_z _ _ _ _ q234) (Tropic.Mag.twoMark q8 q9) :); have q259 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q8 q45 0 q11 43 rfl rfl) _ _ (Tropic.spot_intro q8 q45 1 q10 43 rfl rfl) q234 q18 _ (Tropic.Mag.plus _ _ _ _ q256 _ q257) q258 :); (Tropic.Mag.finish _ _ q259 :) :);
     have q261 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q8 q45 26 q35 43 rfl rfl) q260 :); have q262 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 22)))
     (@Tropic.Lin.ofGood q8 q45 _ q10 _ _ _ (@Tropic.spot_intro q8 q45 22 _ 43 rfl rfl) q112) (Tropic.Pack.spot (Nat.pow 43 26)) q261 :); have q280 := (fun (q254 : ¬Tropic.Promo q8 true q10 q39) =>
     have q272 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q45 31 q39 43 rfl rfl) q254 :); have q274 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 31))) q272 _ q273 :);
     have q275 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q251 _ q262) _ (Tropic.Lin.plus _ _ _ _ _ q271 _ q274) :); (Tropic.Lin.finish q8 q45 true q10 true (Tropic.Pack.spot (Nat.pow 43 1))
     (Tropic.spot_intro q8 q45 1 q10 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 19))
     (Tropic.Pack.spot (Nat.pow 43 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 21))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 22)) (Tropic.Pack.spot (Nat.pow 43 19))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 43 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 24)) (Tropic.Pack.spot (Nat.pow 43 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 26)))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 27)) (Tropic.Pack.spot (Nat.pow 43 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 43 32)) (Tropic.Pack.spot (Nat.pow 43 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 21))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 1))
     (Tropic.Pack.spot (Nat.pow 43 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 33))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 34)) (Tropic.Pack.spot (Nat.pow 43 20))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 33))))))) (Tropic.Pack.spot (Nat.pow 43 10))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 22))) (Tropic.Pack.spot (Nat.pow 43 26)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 43 2))) (Tropic.Pack.spot (Nat.pow 43 27))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 31))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 32))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 43 34))))))) q275 0 (@Tropic.checked q8 q45 _ 43 rfl rfl) q278 :) :); have q281 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q280) :); have q282 := (Tropic.Step.cmp_link _ q48 _ _ q281
     (Tropic.Step.cmp_z _ _ _ _ q234) :); have q284 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q45 31 q39 43 rfl rfl) _ _ (Tropic.spot_intro q8 q45 0 q11 43 rfl rfl) q283 q282 (Tropic.Mag.rootMark q8 q9) :);
     have q285 := (Tropic.Mag.weak _ _ _ q48 _ _ (Tropic.spot_intro q8 q45 1 q10 43 rfl rfl) _ _ (Tropic.spot_intro q8 q45 31 q39 43 rfl rfl) q281 (Tropic.Step.cmp_z _ _ _ _ q234) (Tropic.Mag.twoMark q8 q9) :);
     have q286 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q45 0 q11 43 rfl rfl) _ _ (Tropic.spot_intro q8 q45 1 q10 43 rfl rfl) q234 q18 _ (Tropic.Mag.plus _ _ _ _ q284 _ q285) (@Tropic.checked q8 q45 _ 43 rfl rfl) :);
     (Tropic.Mag.finish _ _ q286 :) :); have q289 := (fun (q252 : Tropic.Cmp q8 q48 q10 q35) => Tropic.Step.cmp_link _ _ _ _ q252 (Tropic.Step.cmp_z _ _ _ _ q234) (Classical.byContradiction q287) :);
     have q290 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q8 q45 26 q35 43 rfl rfl) q289 :); have q291 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 22)))
     (@Tropic.Lin.ofGood q8 q45 _ q10 _ _ _ (@Tropic.spot_intro q8 q45 22 _ 43 rfl rfl) q112) (Tropic.Pack.spot (Nat.pow 43 26)) q290 :); have q305 := (fun (q300 : ¬Tropic.Good q8 false false q34) => Tropic.Step.prod_nz q8 q34 q43 q35
     (Tropic.Op.divRow q8 q34 q33) q300 q303 (Classical.byContradiction q287) :); have q306 := (Tropic.Step.of_zero q8 q34 false (Classical.byContradiction q305) :); have q307 := (Tropic.Step.prod_sign q8 q34 q43 q35
     (Tropic.Op.divRow q8 q34 q33) false false q306 (Classical.byContradiction q133) :); have q308 := (fun (q299 : Tropic.Promo q8 false q31 q35) => Tropic.Step.promo_sign _ _ _ _ q299 q307 :);
     have q309 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q45 26 q35 43 rfl rfl) q308 :); have q310 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 26)) q309 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 2))) q121 :); have q311 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 22))) q113 _ q310 :); have q319 := (fun (q295 : ¬Tropic.Promo q8 true q31 q39) =>
     have q312 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q45 31 q39 43 rfl rfl) q295 :); have q313 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 27)) q206 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 31))) q312 :); have q317 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q298 _ q311) _ (Tropic.Lin.plus _ _ _ _ _ q313 _ q316) :); (Tropic.Lin.finish q8 q45 true q31 true (Tropic.Pack.spot (Nat.pow 43 11))
     (Tropic.spot_intro q8 q45 11 q31 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 43 19)) (Tropic.Pack.spot (Nat.pow 43 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 21))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 22)) (Tropic.Pack.spot (Nat.pow 43 19))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 43 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 11)) (Tropic.Pack.spot (Nat.pow 43 23))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 24)) (Tropic.Pack.spot (Nat.pow 43 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 26)))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 27)) (Tropic.Pack.spot (Nat.pow 43 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 43 32)) (Tropic.Pack.spot (Nat.pow 43 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 21))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 1)) (Tropic.Pack.spot
     (Nat.pow 43 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 33))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 34)) (Tropic.Pack.spot (Nat.pow 43 20))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 33))))))) (Tropic.Pack.spot (Nat.pow 43 23))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 22))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 26)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 27)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 31)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 32))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 43 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 34))))))) q317 0 (@Tropic.checked q8 q45 _ 43 rfl rfl) q219 :) :); have q320 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q319) :);
     have q321 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q45 31 q39 43 rfl rfl) _ _ (Tropic.spot_intro q8 q45 0 q11 43 rfl rfl) q283 (Tropic.Step.cmp_link _ q48 _ _ q320 q115) (Tropic.Mag.rootMark q8 q9) :); have q324 := (fun
     (q294 : Tropic.Promo q8 true q10 q39) => have q322 := (Tropic.Mag.weak _ _ _ q48 _ _ (Tropic.spot_intro q8 q45 1 q10 43 rfl rfl) _ _ (Tropic.spot_intro q8 q45 31 q39 43 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q294)
     (Tropic.Step.cmp_z _ _ _ _ q234) (Tropic.Mag.twoMark q8 q9) :); have q323 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q45 0 q11 43 rfl rfl) _ _ (Tropic.spot_intro q8 q45 1 q10 43 rfl rfl) q234 q18 _
     (Tropic.Mag.plus _ _ _ _ q321 _ q322) (@Tropic.checked q8 q45 _ 43 rfl rfl) :); (Tropic.Mag.finish _ _ q323 :) :); have q325 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q45 31 q39 43 rfl rfl) q324 :);
     have q326 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 31))) q325 _ q273 :); have q329 := (fun (q235 : ¬Tropic.Promo q8 true q10 q25) => have q292 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q8 q45 2 q25 43 rfl rfl) q235 :); have q293 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2))) q292 (Tropic.Pack.spot (Nat.pow 43 27)) q270 :); have q327 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ q251 _ q291) _ (Tropic.Lin.plus _ _ _ _ _ q293 _ q326) :); (Tropic.Lin.finish q8 q45 true q10 true (Tropic.Pack.spot (Nat.pow 43 1)) (Tropic.spot_intro q8 q45 1 q10 43 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 19)) (Tropic.Pack.spot (Nat.pow 43 20))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 21))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 22)) (Tropic.Pack.spot (Nat.pow 43 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 10)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 43 24)) (Tropic.Pack.spot (Nat.pow 43 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 26)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 43 27)) (Tropic.Pack.spot (Nat.pow 43 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 32)) (Tropic.Pack.spot (Nat.pow 43 31))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 43 21))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 1)) (Tropic.Pack.spot (Nat.pow 43 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 33)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 34)) (Tropic.Pack.spot (Nat.pow 43 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 33))))))) (Tropic.Pack.spot (Nat.pow 43 10))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 22))) (Tropic.Pack.spot (Nat.pow 43 26)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2))) (Tropic.Pack.spot (Nat.pow 43 27))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 31))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 34))))))) q327 0
     (@Tropic.checked q8 q45 _ 43 rfl rfl) q278 :) :); have q330 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q329) :); have q331 := (Tropic.Step.cmp_link _ q48 _ _ q330 (Tropic.Step.cmp_z _ _ _ _ q234) :);
     have q332 := (Tropic.Mag.strong _ _ q9 _ _ _ (Tropic.spot_intro q8 q45 2 q25 43 rfl rfl) _ _ (Tropic.spot_intro q8 q45 0 q11 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) p) q331 :); have q333 := (Tropic.Mag.weak _ _ _ q48 _ _
     (Tropic.spot_intro q8 q45 1 q10 43 rfl rfl) _ _ (Tropic.spot_intro q8 q45 2 q25 43 rfl rfl) q330 (Tropic.Step.cmp_z _ _ _ _ q234) (Tropic.Mag.twoMark q8 q9) :); have q334 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro _ _ 0 _ 43 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 43 rfl rfl) q234 q18 _ (Tropic.Mag.plus _ _ _ _ q332 _ q333) (@Tropic.checked q8 q45 _ 43 rfl rfl) :); (Tropic.Mag.finish _ _ q334 :)
   exact Classical.byContradiction q335)

end Span

end OAI.NumberTheory.RankCircuits.Square
