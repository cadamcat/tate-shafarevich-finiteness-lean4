-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.Rich.Plots
public import OAI.NumberTheory.RankCircuits.Flags.Covered

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Arena
open NSA Growth
set_option synthInstance.maxSize 4096
variable {g : Scale} {A : Arena g}

class BoxStock (A : Arena g) : Prop where
  box {P : Probe} (v : P → A.Obj) (b : g.R) : Legal v → 0 ≤ b →
    Minted (fun i => {X : (v i).Pt // X.box b})

variable [A.BoxStock] {I : NSA.Obj}

/-- Minting boxes, in families. -/
theorem minted_box [Testable I] (v : I → A.Obj) (a : I → g.R)
    (lv : Legal v) (la : Legal a) (p : ∀ i, 0 ≤ a i) :
    Minted (fun i => {X : (v i).Pt // X.box (a i)}) := by
  obtain ⟨b,hb⟩ : ∃ b, ∀ i, a i ≤ b := by
    by_cases h : Nonempty I
    · obtain ⟨m,_,b⟩ := (Covered.internal I I h).max (fun _ i => a i) (by exact fun I_1 => plot_fun fun J r x a_1 => plot_fun fun J_1 r x a_2 => Plot.app (la J_1) ‹Plot x›)
      exact ⟨_, b h.some⟩
    exact ⟨0,fun i => (h ⟨i⟩).elim⟩
  apply Minted.of_probe
  intro P r
  exact (BoxStock.box (fun i => v (r i)) (max b 0) (by exact fun I_1 => plot_fun fun J r_1 x a => Plot.app (lv J) (Plot.app (legal_ieval_const r J) ‹Plot x›))
    (le_max_right ..)).retract (fun i X => ⟨_, X.1.clip_box (p (r i))⟩)
    (fun i X => ⟨_,X.2.mono ((hb _).trans (le_max_left ..))⟩) (by (set_option backward.isDefEq.respectTransparency false in
                                                                   rename_i qi1
                                                                   exact fun (q1 : NSA.Obj) (q2 : Obj.El q1 → Obj.El P.obj) (q3 : IsInternal q2) (q4 : (j : Obj.El q1) → { X : A.Pt (v (ieval r (q2 j))) // Pt.box X (max b (OfNat.ofNat
                                                                     (nat_lit 0))) }) (q5 : Richly q4) => have q10 := (fun (q6 : Obj.El q1) (q7 : Obj.El q1) (q8 : ieval r (q2 q6) ≍ ieval r (q2 q7)) => @Eq.ndrec (Obj.El I) (ieval r (q2 q6))
                                                                     (fun a' => a (ieval r (q2 q6)) ≍ a a') (@HEq.refl (Scale.R g) (a (ieval r (q2 q6)))) (ieval r (q2 q7)) (eq_of_heq q8) :); have q13 := (fun (q12 : Obj.El q1) =>
                                                                     @ieval._proof_1 P.obj I r (q2 q12) :); have q14 := (@RichMeta.boxed_read _ _ _ _ _ _ q13 (@RichMeta.internal_push q1 _ _ _ _ q2 (@isInternal_const q1 _ _)
                                                                     (@IsInternal.boxed q1 _ q2 q3)) :); have q15 := (@Boxed.petit _ _ (fun (q11 : Obj.El q1) => qi1) (fun i => ieval r (q2 i)) q14 (@Knotted.const q1 NSA.Obj I) :);
                                                                     have q16 := (RichMeta.Knot.plug (OnKernel.all q10) (Petit.knotted q15) :); have q25 := (fun (q17 : Probe) => have q23 := (fun (q18 : Probe) (q19 : Obj.El
                                                                     (Arr q18.obj q17.obj)) (q20 : Obj.El q18.obj → Obj.El q1) (q21 : Plot q20) => have q22 := (Plot.app (@legal_ieval_const P.obj I r q18) (Plot.app
                                                                     (IsInternal.legal q3 q18) q21) :); (Plot.app (la q18) q22 :) :); (@plot_fun q17 (fun i => Obj.El q1) (fun i x => Scale.R g) (internalSpace Dyn) (Space.witness
                                                                     (internalSpace Dyn)) (fun i => instLawElInternalSpaceDyn q1) (fun i x => Scale.instLawRWitnessInternalSpaceDyn g) (fun i i_1 => a (ieval r (q2 i_1))) q23 :) :);
                                                                     have q26 := (Pt.rich_clip (Richly.subtype_val q5) (Petit.of_knotted q16 q25) :); have q29 := (fun (q27 : Obj.El q1) => @Pt.clip_box _ A (v (ieval r (q2 q27)))
                                                                     ((q4 q27).val) _ (p (ieval r (q2 q27))) :); (@Richly.subtype _ _ _ _ _ _ (fun i X => Pt.box X (a (ieval r (q2 i)))) _ q26 q29 :))) (by 
                                                                            (set_option backward.isDefEq.respectTransparency false in
                                                                             have q8 := @le_max_left (Scale.R g) Scale.instLinearOrderR b 0
                                                                             exact fun (q1 : NSA.Obj) (q2 : Obj.El q1 → Obj.El P.obj) (q3 : IsInternal q2) (q4 : (j : Obj.El q1) → { X : A.Pt (v (ieval r (q2 j))) // Pt.box X (a (ieval r
                                                                               (q2 j))) }) (q5 : Richly q4) => have q10 := (fun (q6 : Obj.El q1) => have q7 := (@Subtype.property (A.Pt (v (ieval r (q2 q6)))) (fun X => Pt.box X (a (ieval r
                                                                               (q2 q6)))) (q4 q6) :); (Pt.box.mono q7 (LE.le.trans (hb (ieval r (q2 q6))) q8) :) :);
                                                                               (@Richly.subtype _ _ _ _ _ _ (fun i X => Pt.box X (max b 0)) _ (Richly.subtype_val q5) q10 :)))
    (fun i X => Subtype.ext X.2.clip)

theorem minted_box_petit (v : I → A.Obj) (a : I → g.R)
    (hv : Petit v) (ha : Petit a) (p : ∀ i, 0 ≤ a i) :
    Minted (fun i => {X : (v i).Pt // X.box (a i)}) := by
  (suffices q0 : ∀ (P : Probe) (r : Obj.El (Arr P.obj I)) (f : Obj.El (Arr I P.obj)), Minted fun (i : Obj.El I) => { X : A.Pt (v (ieval r (ieval f i))) // Pt.box X (a (ieval r (ieval f i))) } from (by
      set_option backward.isDefEq.respectTransparency false in
      have q3 := OnKernel.all (fun (q1 : Obj.El I) (q2 : Obj.El I) => trivial)
      have q4 := OnKernel.and (Petit.knotted hv) (OnKernel.and (Petit.knotted ha) q3)
      have q26 := fun (q5 : Probe) (q6 : ∃ (u : Obj.El (Arr q5.obj I)) (r : Obj.El (Arr I q5.obj)), ∀ (i : Obj.El I), v (ieval u (ieval r i)) ≍ v i ∧ a (ieval u (ieval r i)) ≍ a i ∧ True) => have q24 := (fun (q7 : Obj.El (Arr q5.obj I))
        (q8 : ∃ r, ∀ (i : Obj.El I), v (ieval q7 (ieval r i)) ≍ v i ∧ a (ieval q7 (ieval r i)) ≍ a i ∧ True) => have q22 := (fun (q9 : Obj.El (Arr I q5.obj)) (q10 : ∀ (i : Obj.El I), v (ieval q7 (ieval q9 i)) ≍ v i ∧ a (ieval q7
        (ieval q9 i)) ≍ a i ∧ True) => have q16 := (fun (q11 : Obj.El I → Scale.R g) (q12 : Obj.El I → Scale.R g) (q13 : q11 = q12) => have q14 := (@HEq.refl Prop (Minted fun (i : Obj.El I) =>
        { X : A.Pt (v (ieval q7 (ieval q9 i))) // Pt.box X (q11 i) }) :); (@Eq.ndrec (Obj.El I → Scale.R g) q11 (fun (a' : Obj.El I → Scale.R g) => (Minted fun (i : Obj.El I) =>
        { X : A.Pt (v (ieval q7 (ieval q9 i))) // Pt.box X (q11 i) }) ≍ Minted fun (i : Obj.El I) => { X : A.Pt (v (ieval q7 (ieval q9 i))) // Pt.box X (a' i) }) q14 q12 q13 :) :); have q18 := (hoistAux (fun (q17 : Obj.El I) => And.left
        (q10 q17)) :); have q20 := (fun (q19 : Obj.El I) => And.left (And.right (q10 q19)) :); have q21 := (@Eq.ndrec (Obj.El I → A.Obj) (fun i => v (ieval q7 (ieval q9 i))) (fun (v' : Obj.El I → A.Obj) =>
        ∀ (a a' : Obj.El I → Scale.R g), a = a' → (Minted fun (i : Obj.El I) => { X : A.Pt (v (ieval q7 (ieval q9 i))) // Pt.box X (a i) }) ≍ Minted fun (i : Obj.El I) => { X : A.Pt (v' i) // Pt.box X (a' i) }) q16 v (eq_of_heq q18)
        (fun i => a (ieval q7 (ieval q9 i))) a (eq_of_heq (hoistAux q20)) :); (Eq.mp (eq_of_heq q21) (q0 q5 q7 q9) :) :); (@Exists.casesOn _ _ (fun (x : ∃ (r : Obj.El (Arr I q5.obj)), ∀ (i : Obj.El I), v (ieval q7 (ieval r i)) ≍ v i ∧ a
        (ieval q7 (ieval r i)) ≍ a i ∧ True) => Minted fun (i : Obj.El I) => { X : A.Pt (v i) // Pt.box X (a i) }) q8 q22 :) :);
        (@Exists.casesOn _ _ (fun (x : ∃ (u : Obj.El (Arr q5.obj I)) (r : Obj.El (Arr I q5.obj)), ∀ (i : Obj.El I), v (ieval u (ieval r i)) ≍ v i ∧ a (ieval u (ieval r i)) ≍ a i ∧ True) => Minted fun (i : Obj.El I) =>
           { X : A.Pt (v i) // Pt.box X (a i) }) q6 q24 :)
      exact @Exists.casesOn _ _ (fun (x : ∃ (P : Probe) (u : Obj.El (Arr P.obj I)) (r : Obj.El (Arr I P.obj)), ∀ (i : Obj.El I), v (ieval u (ieval r i)) ≍ v i ∧ a (ieval u (ieval r i)) ≍ a i ∧ True) => Minted fun (i : Obj.El I) =>
        { X : A.Pt (v i) // Pt.box X (a i) }) (OnKernel.factor q4) q26); intro P r f)
  exact (minted_box (fun i => v (r i)) (fun i => a (r i)) (by (set_option backward.isDefEq.respectTransparency false in
                                                               exact fun (q1 : Probe) => have q7 := (fun (q2 : Probe) (q3 : Obj.El (Arr q2.obj q1.obj)) (q4 : Obj.El q2.obj → Obj.El P.obj) (q5 : Plot q4) => Plot.app (Petit.legal hv q2)
                                                                 (Plot.app (@legal_ieval_const P.obj I r q2) q5) :); (@plot_fun q1 (fun i => Obj.El P.obj) (fun i x => A.Obj) (internalSpace Dyn) A.objSpace (fun i =>
                                                                                                                        instLawElInternalSpaceDyn P.obj) (fun i x => A.lawObj) (fun i i_1 => v (ieval r i_1)) q7 :))) (by 
                                                                        (set_option backward.isDefEq.respectTransparency false in
                                                                         exact fun (q1 : Probe) => have q7 := (fun (q2 : Probe) (q3 : Obj.El (Arr q2.obj q1.obj)) (q4 : Obj.El q2.obj → Obj.El P.obj) (q5 : Plot q4) => Plot.app
                                                                           (Petit.legal ha q2) (Plot.app (@legal_ieval_const P.obj I r q2) q5) :);
                                                                           (@plot_fun q1 (fun i => Obj.El P.obj) (fun i x => Scale.R g) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (fun i => instLawElInternalSpaceDyn P.obj)
                                                                              (fun i x => Scale.instLawRWitnessInternalSpaceDyn g) (fun i i_1 => a (ieval r i_1)) q7 :)))
    (fun _ => p _)).pull (hf := by (set_option backward.isDefEq.respectTransparency false in
                         have q45 := fun (q1 : ShelfModel.Stage) => have q43 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
                           (Type u_1)) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q41 := (fun (q4 : ShelfModel.Sample → Type 3) (q5 : Rep q1 P.obj q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
                           (GermKit.U.standard (Type 3)) _ P.obj _ q4 q6 q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q40 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q2 (q9.run i) → q4
                           (q9.run i)) (q11 : Rep q9.stage f q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage)
                           (Rep.reidx q3 q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => q4 (q9.run i)) q12 (Rep.reidx q5 q9) :); have q14 := (Transfer.Prog.rep_readType _
                           (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q34 := (fun (q15 : Obj.El (Arr I P.obj)) (q16 : Reidx q9.stage) (q17 : (i : ShelfModel.Sample) → q2 (q9.run (q16.run i)) → q4 (q9.run (q16.run i)))
                           (q18 : Rep q16.stage q15 q17) => have q32 := (fun (q19 : Obj.El I) (q20 : Reidx q16.stage) (q21 : (i : ShelfModel.Sample) → q2 (q9.run (q16.run (q20.run i)))) (q22 : Rep q20.stage q19 q21) =>
                           have q23 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q9.run (q16.run (q20.run i)))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx
                           (Rep.reidx q3 q9) q16) q20) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => q4 (q9.run (q16.run (q20.run i)))) q23 (Rep.reidx (Rep.reidx
                           (Rep.reidx q5 q9) q16) q20) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I P.obj) _ f _ (fun i => q10 (q16.run (q20.run i))) q24 (Rep.reidx (Rep.reidx q11 q16) q20) :);
                           have q26 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q19 _ q21 q25 q22 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I P.obj f q19) _ q26 :);
                           have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I P.obj) _ q15 _ (fun i => q17 (q20.run i)) q24 (@Rep.reidx _ _ _ q15 q17 q18 q20) :); have q29 := (Transfer.Prog.models_push _ (fun ρ =>
                           ρ.1.1.2) I _ q19 _ q21 q28 q22 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I P.obj q15 q19) _ q29 :); (Transfer.tr_eq _ _ (ieval f q19) (ieval q15 q19) _ _ q27 q30 :) :);
                           (Transfer.tr_all _ _ (fun i => ieval f i = ieval q15 i) (fun i i_1 => q10 (q16.run i) i_1 = q17 i i_1) (Rep.reidx (Rep.reidx q3 q9) q16) q32 :) :); have q35 := (@Transfer.tr_ex q9.stage (Arr I P.obj) (fun i => q2
                           (q9.run i) → q4 (q9.run i)) (fun g => ∀ (i : Obj.El I), ieval f i = ieval g i) (fun i g => ∀ (i_1 : q2 (q9.run i)), q10 i i_1 = g i_1) q14 q34 :); have q38 := (fun (q36 : ShelfModel.Sample) => @AutoInt.solve (q2
                           (q9.run q36)) (q4 (q9.run q36)) (q10 q36) :); (Transfer.doneBase q9.stage _ (Transfer.finish _ _ q35 q38) :) :); (Transfer.discharge _ _ (Arr I P.obj) _ _ q8 q40 :) :); (Transfer.dischargeFixed _ _ _ _ _
                           (@Transfer.tr_std q1 (Type 4) (Type 3)) q41 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q43 :)
                         exact AutoInt.of_spec (Transfer.doneClose _ _ q45))) f

theorem stocked_box [Testable I] (v : I → A.Obj) (a : I → g.R)
    (lv : Legal v) (la : Legal a) (p : ∀ i, 0 ≤ a i) :
    Stocked (fun i => {X : (v i).Pt // X.box (a i)}) :=
  (minted_box v a lv la p).stocked

end OAI.NumberTheory.RankCircuits.Arena
