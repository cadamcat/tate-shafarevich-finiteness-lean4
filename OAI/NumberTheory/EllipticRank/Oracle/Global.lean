-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Oracle.Defs
public import OAI.NumberTheory.EllipticRank.Oracle.AutoInt

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Growth

variable {G : Scale} {I J : Obj}
variable {f g : I → G.R}

/-!
## Global families

A uniform version of `Legal`. Internal lifts even on large domains.
-/

theorem Legal.global [Testable I] (hf : Legal f) : Global f :=
  hf.approxRes

namespace Global

theorem congr (hf : Global f) (h : ∀ i, f i = g i) : Global g :=
  funext h ▸ hf

theorem of_approx (r : I → ℝˢ)
    (h : ∀ i, r i =ₐ[G.v] (f i).val)
    (hr : IsInternal r) : Global f :=
  let ⟨r,e⟩ := hr
  ⟨r,e ▸ h⟩

theorem res {r : I → ℝˢ} (hm : ∀ i, G.Mod (r i))
    (hr : IsInternal r) :
    Global (fun i => G.res (r i)) :=
  of_approx r (fun i => Scale.res_approx (hm i)) hr

theorem legal (hf : Global f) : Legal f :=
  let ⟨_,hr⟩ := hf
  legal_of_approx _ (by (rename_i p4_1; exact fun I_1 => legal_ieval_const p4_1 I_1)) hr

theorem const (x : G.R) : Global (fun _ : I => x) :=
  of_approx (hr := by (set_option backward.isDefEq.respectTransparency false in
            have q34 := fun (q1 : ShelfModel.Stage) => have q32 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ q2
              (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q6 (@Transfer.tr_std q1 Type ℝ) :); have q8 := (Transfer.Prog.rep_readType _
              (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q30 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 (Scale.R.val x) q4) => have q25 := (fun (q9 : Obj.El (Arr I (fixed ℝ))) (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → q2
              (q10.run i) → ℝ) (q12 : Rep q10.stage q9 q11) => have q23 := (fun (q13 : Obj.El I) (q14 : Reidx q10.stage) (q15 : (i : ShelfModel.Sample) → q2 (q10.run (q14.run i))) (q16 : Rep q14.stage q13 q15) =>
              have q17 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q10.run (q14.run i))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx q3 q10) q14) :);
              have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q17 (@Transfer.tr_std q14.stage Type ℝ) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I
              (fixed ℝ)) _ q9 _ (fun i => q11 (q14.run i)) q18 (Rep.reidx q12 q14) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q13 _ q15 q19 q16 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I
              (fixed ℝ) q9 q13) _ q20 :); (Transfer.tr_eq _ _ _ (ieval q9 q13) _ _ (Rep.reidx (Rep.reidx q5 q10) q14) q21 :) :); (Transfer.tr_all _ _ (fun i => Scale.R.val x = ieval q9 i) (fun i i_1 => q4 (q10.run i) = q11 i i_1)
              (Rep.reidx q3 q10) q23 :) :); have q26 := (@Transfer.tr_ex q1 (Arr I (fixed ℝ)) (fun i => q2 i → ℝ) (fun g => ∀ (i : Obj.El I), Scale.R.val x = ieval g i) (fun i g => ∀ (i_1 : q2 i), q4 i = g i_1) q8 q25 :); have q28 := (fun
              (q27 : ShelfModel.Sample) => @AutoInt.solve (q2 q27) ℝ (fun i => q4 q27) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q26 q28) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q30 :) :);
              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q32 :)
            exact AutoInt.of_spec (Transfer.doneClose _ _ q34))) (fun _ => x.val) (fun _ => by (set_option backward.isDefEq.respectTransparency false in
                                                                                                have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                                                have q4 := Tropic.Op.subRow q3 (Scale.R.val x) (Scale.R.val x)
                                                                                                have q5 := Tropic.spot_intro q3 ({ base := 5, env := Tropic.fork q3 0 (fun h => Scale.R.val x - Scale.R.val x) fun h => Scale.R.val x }) 0
                                                                                                  (Scale.R.val x - Scale.R.val x) 5 rfl rfl
                                                                                                have q6 := Tropic.spot_intro q3 ({ base := 5, env := Tropic.fork q3 0 (fun h => Scale.R.val x - Scale.R.val x) fun h => Scale.R.val x }) 1
                                                                                                  (Scale.R.val x) 5 rfl rfl
                                                                                                have q7 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q6 q4)
                                                                                                have q8 := Tropic.Lin.ofZero _ _ false (Scale.R.val x - Scale.R.val x) _ q7
                                                                                                let q10 := Tropic.Step.one q3
                                                                                                have q14 := fun (q12 : Tropic.Good q3 false false q10) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q12)
                                                                                                have q17 := fun (q1 : ¬AlmostEq (Scale.v G) (Scale.R.val x) (Scale.R.val x)) => have q11 := (fun (q9 : ¬Tropic.Cmp q3 (Scale.v G) q10
                                                                                                  (Scale.R.val x - Scale.R.val x)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q9) :); have q15 := (Tropic.Step.cmp_link _ _ _ _
                                                                                                  (Classical.byContradiction q11) q14 :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 0 _ 5 rfl rfl) _ q8 0
                                                                                                                                             (@Tropic.checked q3 _ _ 5 rfl rfl) q15 :)
                                                                                                exact Classical.byContradiction q17))

theorem pull (hf : Global f) (u : J → I) (hu : IsInternal u) :
    Global (fun j => f (u j)) := by
  obtain ⟨u,rfl⟩ := hu
  obtain ⟨r,h⟩ := hf
  exact of_approx (hr := by (set_option backward.isDefEq.respectTransparency false in
                  let q7 := fixed ℝ
                  have q61 := fun (q1 : ShelfModel.Stage) => have q59 := (fun (q2 : ShelfModel.Sample → Type u_2) (q3 : Rep q1 J q2) => have q57 := (fun (q4 : ShelfModel.Sample → Type u_1) (q5 : Rep q1 I q4) =>
                    have q6 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type)
                    (GermKit.U.standard Type) _ q7 _ (fun i => ℝ) q6 (@Transfer.tr_std q1 Type ℝ) :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q56 := (fun (q10 : Reidx q1)
                    (q11 : (i : ShelfModel.Sample) → q4 (q10.run i) → ℝ) (q12 : Rep q10.stage r q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ (fun i => q2 (q10.run i))
                    (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q3 q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q4 (q10.run i)) q13 (Rep.reidx q5 q10) :);
                    have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q14 :); have q55 := (fun (q16 : Reidx q10.stage) (q17 : (i : ShelfModel.Sample) → q2 (q10.run (q16.run i)) → q4 (q10.run (q16.run i)))
                    (q18 : Rep q16.stage u q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ (fun i => q2 (q10.run (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx
                    (Rep.reidx q3 q10) q16) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q7 _ (fun i => ℝ) q19 (@Transfer.tr_std q16.stage Type ℝ) :); have q21 := (Transfer.Prog.rep_readType _
                    (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :); have q49 := (fun (q22 : Obj.El (Arr J q7)) (q23 : Reidx q16.stage) (q24 : (i : ShelfModel.Sample) → q2 (q10.run (q16.run (q23.run i))) → ℝ) (q25 : Rep q23.stage q22 q24) =>
                    have q47 := (fun (q26 : Obj.El J) (q27 : Reidx q23.stage) (q28 : (i : ShelfModel.Sample) → q2 (q10.run (q16.run (q23.run (q27.run i))))) (q29 : Rep q27.stage q26 q28) => have q30 := (Rep.reidx (Rep.reidx (Rep.reidx
                    (Rep.reidx q5 q10) q16) q23) q27 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q4 (q10.run (q16.run (q23.run (q27.run i)))))
                    (@Transfer.Prog.models_empty q27.stage) q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q7 _ (fun i => ℝ) q31 (@Transfer.tr_std q27.stage Type ℝ) :);
                    have q33 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I q7) _ r _ (fun i => q11 (q16.run (q23.run (q27.run i)))) q32 (@Rep.reidx _ _ _ r _ (@Rep.reidx _ _ _ r _
                    (@Rep.reidx _ _ _ r q11 q12 q16) q23) q27) :); have q34 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q16) q23) q27 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard
                    (Type u_2)) _ J _ (fun i => q2 (q10.run (q16.run (q23.run (q27.run i))))) (@Transfer.Prog.models_empty q27.stage) q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _
                    (fun i => q4 (q10.run (q16.run (q23.run (q27.run i))))) q35 q30 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr J I) _ u _ (fun i => q17 (q23.run (q27.run i))) q36 (Rep.reidx
                    (@Rep.reidx _ _ _ u q17 q18 q23) q27) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ q26 _ q28 q37 q29 :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J I u q26) _ q38 :);
                    have q40 := (@Transfer.Prog.models_push q27.stage ((ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) I (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u_1) × Type) (fun ρ => ρ.1.2 → ρ.2)
                    (Arr I q7) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) q7) r)
                    (ieval u q26) (fun i => ⟨⟨⟨PUnit.unit, q4 (q10.run (q16.run (q23.run (q27.run i))))⟩, ℝ⟩, q11 (q16.run (q23.run (q27.run i)))⟩) (fun i => q17 (q23.run (q27.run i)) (q28 i)) q33 q39 :);
                    have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q7 r (ieval u q26)) _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q7 _ (fun i => ℝ) q35
                    (@Transfer.tr_std q27.stage Type ℝ) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr J q7) _ q22 _ (fun i => q24 (q27.run i)) q42 (Rep.reidx q25 q27) :); have q44 := (Transfer.Prog.models_push _
                    (fun ρ => ρ.1.1.2) J _ q26 _ q28 q43 q29 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J q7 q22 q26) _ q44 :); (Transfer.tr_eq _ _ (ieval r (ieval u q26)) (ieval q22 q26) _ _ q41 q45 :) :);
                    (Transfer.tr_all _ _ (fun i => ieval r (ieval u i) = ieval q22 i) (fun i i_1 => q11 (q16.run (q23.run i)) (q17 (q23.run i) i_1) = q24 i i_1) (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q16) q23) q47 :) :);
                    have q50 := (@Transfer.tr_ex q16.stage (Arr J q7) (fun i => q2 (q10.run (q16.run i)) → ℝ) (fun g => ∀ (i : Obj.El J), ieval r (ieval u i) = ieval g i) (fun i g => ∀ (i_1 : q2 (q10.run (q16.run i))), q11 (q16.run i)
                    (q17 i i_1) = g i_1) q21 q49 :); have q53 := (fun (q51 : ShelfModel.Sample) => @AutoInt.solve (q2 (q10.run (q16.run q51))) ℝ (fun i => q11 (q16.run q51) (q17 q51 i)) :); (Transfer.doneBase q16.stage _
                    (Transfer.finish _ _ q50 q53) :) :); (Transfer.discharge _ _ (Arr J I) _ _ q15 q55 :) :); (Transfer.discharge _ _ (Arr I q7) _ _ q9 q56 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1))
                    (Type u_1)) q57 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_2 + 1)) (Type u_2)) q59 :)
                  exact AutoInt.of_spec (Transfer.doneClose _ _ q61))) (fun j => r (u j)) (fun _ => h _)

theorem add (hf : Global f) (hg : Global g) : Global (fun i => f i + g i) := by
  obtain ⟨r,hr⟩ := hf
  obtain ⟨s,hs⟩ := hg
  refine of_approx (hr := by (set_option backward.isDefEq.respectTransparency false in
                   let q5 := fixed ℝ
                   let q11 := Arr I q5
                   have q58 := fun (q1 : ShelfModel.Stage) => have q56 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ q2
                     (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _ (fun i => ℝ) q4 (@Transfer.tr_std q1 Type ℝ) :); have q7 := (Transfer.Prog.rep_readType _
                     (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :); have q55 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → q2 (q8.run i) → ℝ) (q10 : Rep q8.stage r q9) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type u_1)
                     (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _
                     (fun i => ℝ) q12 (@Transfer.tr_std q8.stage Type ℝ) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q54 := (fun (q15 : Reidx q8.stage) (q16 : (i : ShelfModel.Sample) → q2 (q8.run
                     (q15.run i)) → ℝ) (q17 : Rep q15.stage s q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q8.run (q15.run i)))
                     (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q8) q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _ (fun i => ℝ) q18
                     (@Transfer.tr_std q15.stage Type ℝ) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q19 :); have q48 := (fun (q21 : Obj.El q11) (q22 : Reidx q15.stage) (q23 : (i : ShelfModel.Sample) → q2
                     (q8.run (q15.run (q22.run i))) → ℝ) (q24 : Rep q22.stage q21 q23) => have q46 := (fun (q25 : Obj.El I) (q26 : Reidx q22.stage) (q27 : (i : ShelfModel.Sample) → q2 (q8.run (q15.run (q22.run (q26.run i)))))
                     (q28 : Rep q26.stage q25 q27) => have q29 := (@instAddHy._proof_1 ℝ Real.instAdd (ieval r q25) (ieval s q25) :); have q30 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q15) q22) q26 :);
                     have q31 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q8.run (q15.run (q22.run (q26.run i))))) (@Transfer.Prog.models_empty q26.stage) q30 :);
                     have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _ (fun i => ℝ) q31 (@Transfer.tr_std q26.stage Type ℝ) :); have q33 := (Rep.reidx (Rep.reidx (Rep.reidx q10 q15) q22) q26 :);
                     have q34 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ r _ (fun i => q9 (q15.run (q22.run (q26.run i)))) q32 q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q25 _ q27 q34 q28 :);
                     have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q5 r q25) _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ (ieval r q25) _ (fun i => q9 (q15.run (q22.run (q26.run i))) (q27 i))
                     (@Transfer.Prog.models_empty q26.stage) q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ s _ (fun i => q16 (q22.run (q26.run i))) q32 (@Rep.reidx _ q11 _ s _
                     (@Rep.reidx _ q11 _ s q16 q17 q22) q26) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q25 _ q27 q38 q28 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q5 s q25) _ q39 :);
                     have q41 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ (ieval s q25) _ (fun i => q16 (q22.run (q26.run i)) (q27 i)) q37 q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ q21 _ (fun i =>
                     q23 (q26.run i)) q32 (@Rep.reidx _ q11 _ q21 q23 q24 q26) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q25 _ q27 q42 q28 :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _
                     (@ieval._proof_1 I q5 q21 q25) _ q43 :); (Transfer.tr_eq _ _ _ (ieval q21 q25) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q29 _ q41) q44 :) :); (Transfer.tr_all _ _ (fun i => ieval r i + ieval s i = ieval q21 i)
                     (fun i i_1 => q9 (q15.run (q22.run i)) i_1 + q16 (q22.run i) i_1 = q23 i i_1) (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q15) q22) q46 :) :); have q49 := (@Transfer.tr_ex q15.stage q11 (fun i => q2 (q8.run
                     (q15.run i)) → ℝ) (fun g => ∀ (i : Obj.El I), ieval r i + ieval s i = ieval g i) (fun i g => ∀ (i_1 : q2 (q8.run (q15.run i))), q9 (q15.run i) i_1 + q16 i i_1 = g i_1) q20 q48 :); have q52 := (fun
                     (q50 : ShelfModel.Sample) => @AutoInt.solve (q2 (q8.run (q15.run q50))) ℝ (fun i => q9 (q15.run q50) i + q16 q50 i) :); (Transfer.doneBase q15.stage _ (Transfer.finish _ _ q49 q52) :) :);
                     (Transfer.discharge _ _ q11 _ _ q14 q54 :) :); (Transfer.discharge _ _ q11 _ _ q7 q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q56 :)
                   exact AutoInt.of_spec (Transfer.doneClose _ _ q58))) (fun i => r i + s i) (fun i => ?_)
  rw [Scale.R.val_add]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := ieval r i + ieval s i
   let q3 := Scale.R.val (f i) + Scale.R.val (g i)
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Tropic.Step.one q5
   let q7 := ieval s i - Scale.R.val (g i)
   have q8 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q7) (@Iff.refl _) (hs i)
   let q10 := Tropic.Step.two q5
   let q11 := q2 - q3
   let q12 := ieval r i - Scale.R.val (f i)
   let q13 : (Tropic.Basis q5) := { base := 19, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => q6) (Tropic.fork q5 2 (fun h => q11) (Tropic.fork q5 3 (fun h => ieval r i) fun h => ieval s i)))
                                      (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => q2) fun h => Scale.R.val (f i)) (Tropic.fork q5 7 (fun h => Scale.R.val (g i)) (Tropic.fork q5 8 (fun h => q3) fun h => q12))) }
   have q14 := Tropic.spot_intro q5 q13 3 (ieval r i) 19 rfl rfl
   have q15 := Tropic.spot_intro q5 q13 4 (ieval s i) 19 rfl rfl
   have q16 := Tropic.Lin.radd _ _ _ _ q14 _ _ q15 _ _ (Tropic.spot_intro q5 q13 5 q2 19 rfl rfl) (@Eq.refl (Obj.El (fixed ℝ)) q2)
   have q17 := Tropic.spot_intro q5 q13 6 (Scale.R.val (f i)) 19 rfl rfl
   have q18 := Tropic.spot_intro q5 q13 7 (Scale.R.val (g i)) 19 rfl rfl
   have q19 := Tropic.Lin.radd _ _ _ _ q17 _ _ q18 _ _ (Tropic.spot_intro q5 q13 8 q3 19 rfl rfl) (@Eq.refl (Obj.El (fixed ℝ)) q3)
   have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q16) _ q19
   have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q13 2 q11 19 rfl rfl) _ _ (Tropic.spot_intro q5 q13 8 q3 19 rfl rfl) _ _ (Tropic.spot_intro q5 q13 5 q2 19 rfl rfl) (Tropic.Op.subRow q5 q2 q3)
   have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 q12 _ (@Tropic.spot_intro q5 q13 9 q12 19 rfl rfl) _ _ q17 _ _ q14 (@Tropic.Op.subRow q5 _ _))) _ (@Tropic.Lin.rzNeg q5 q13 _
     (@Tropic.Lin.radd q5 q13 q7 _ (@Tropic.spot_intro q5 q13 0 q7 19 rfl rfl) _ _ q18 _ _ q15 (@Tropic.Op.subRow q5 _ _)))
   have q23 := Tropic.Lin.rzPlus _ _ _ q20 _ (Tropic.Lin.rzPlus _ _ _ q21 _ q22)
   have q25 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q12) (@Iff.refl _) (hr i)
   have q31 := Tropic.checked q5 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))) 19 rfl rfl
   have q42 := fun (q1 : ¬AlmostEq (Scale.v G) q2 q3) => have q27 := (fun (q26 : ¬Tropic.Cmp q5 (Scale.v G) q6 q11) => q1 (@Iff.mpr _ _ (@Iff.refl _) q26) :); have q28 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q27)
     (Tropic.Step.cmp_z _ _ _ _ q8) :); have q29 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 1 q6 19 rfl rfl) _ _ (Tropic.spot_intro q5 q13 2 q11 19 rfl rfl) (Classical.byContradiction q27) (Tropic.Step.cmp_z _ _ _ _ q8)
     (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q33 := (fun (q24 : Tropic.Cmp q5 q10 q11 q12) => have q30 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 2 q11 19 rfl rfl) _ _ (Tropic.spot_intro q5 q13 9 q12 19 rfl rfl) q24 q28
     (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q13 9 q12 19 rfl rfl) _ _ (Tropic.spot_intro q5 q13 1 q6 19 rfl rfl) q25 (Tropic.Step.cmp_link _ _ _ _ q24 q28) _
     (Tropic.Mag.plus _ _ _ _ q29 _ q30) q31 :); (Tropic.Mag.finish _ _ q32 :) :); have q34 := (Tropic.Lin.ofSmall q5 q13 false q11 false q12 (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.spot_intro q5 q13 9 q12 19 rfl rfl) q33 :);
     have q39 := (fun (q9 : ¬Tropic.Cmp q5 q10 q11 q7) => have q35 := (Tropic.Lin.ofSmall q5 q13 false q11 false q7 (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.spot_intro q5 q13 0 q7 19 rfl rfl) q9 :);
     have q36 := (Tropic.Lin.plus q5 q13 false q11 (Tropic.Pack.spot (Nat.pow 19 9)) q34 (Tropic.Pack.spot (Nat.pow 19 0)) q35 :); have q37 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q11 _ q23) _ q36 :);
     (Tropic.Lin.finish q5 q13 false q11 false (Tropic.Pack.spot (Nat.pow 19 2)) (@Tropic.spot_intro q5 _ 2 q11 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 7)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot
     (Nat.pow 19 0)))) q37 0 (@Tropic.checked q5 q13 _ 19 rfl rfl) q28 :) :); have q40 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q39) q28 :); have q41 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro _ _ 0 _ 19 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 19 rfl rfl) q8 q40 _ (@Tropic.Mag.plus q5 q13 _ _ q29 _ (@Tropic.Mag.weak q5 q13 _ q10 q11 _ (Tropic.spot_intro q5 q13 2 q11 19 rfl rfl) q7 _
     (Tropic.spot_intro q5 q13 0 q7 19 rfl rfl) (Classical.byContradiction q39) q28 (Tropic.Mag.twoMark q5 (Scale.v G)))) (@Tropic.checked q5 q13 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q41 :)
   exact Classical.byContradiction q42)

theorem sub (hf : Global f) (hg : Global g) : Global (fun i => f i - g i) := by
  obtain ⟨r,hr⟩ := hf
  obtain ⟨s,hs⟩ := hg
  refine of_approx (hr := by (set_option backward.isDefEq.respectTransparency false in
                   let q5 := fixed ℝ
                   let q11 := Arr I q5
                   have q58 := fun (q1 : ShelfModel.Stage) => have q56 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ q2
                     (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _ (fun i => ℝ) q4 (@Transfer.tr_std q1 Type ℝ) :); have q7 := (Transfer.Prog.rep_readType _
                     (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :); have q55 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → q2 (q8.run i) → ℝ) (q10 : Rep q8.stage r q9) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type u_1)
                     (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _
                     (fun i => ℝ) q12 (@Transfer.tr_std q8.stage Type ℝ) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q54 := (fun (q15 : Reidx q8.stage) (q16 : (i : ShelfModel.Sample) → q2 (q8.run
                     (q15.run i)) → ℝ) (q17 : Rep q15.stage s q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q8.run (q15.run i)))
                     (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q8) q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _ (fun i => ℝ) q18
                     (@Transfer.tr_std q15.stage Type ℝ) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q19 :); have q48 := (fun (q21 : Obj.El q11) (q22 : Reidx q15.stage) (q23 : (i : ShelfModel.Sample) → q2
                     (q8.run (q15.run (q22.run i))) → ℝ) (q24 : Rep q22.stage q21 q23) => have q46 := (fun (q25 : Obj.El I) (q26 : Reidx q22.stage) (q27 : (i : ShelfModel.Sample) → q2 (q8.run (q15.run (q22.run (q26.run i)))))
                     (q28 : Rep q26.stage q25 q27) => have q29 := (@instSubHy._proof_1 ℝ Real.instSub (ieval r q25) (ieval s q25) :); have q30 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q15) q22) q26 :);
                     have q31 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q8.run (q15.run (q22.run (q26.run i))))) (@Transfer.Prog.models_empty q26.stage) q30 :);
                     have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _ (fun i => ℝ) q31 (@Transfer.tr_std q26.stage Type ℝ) :); have q33 := (Rep.reidx (Rep.reidx (Rep.reidx q10 q15) q22) q26 :);
                     have q34 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ r _ (fun i => q9 (q15.run (q22.run (q26.run i)))) q32 q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q25 _ q27 q34 q28 :);
                     have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q5 r q25) _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ (ieval r q25) _ (fun i => q9 (q15.run (q22.run (q26.run i))) (q27 i))
                     (@Transfer.Prog.models_empty q26.stage) q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ s _ (fun i => q16 (q22.run (q26.run i))) q32 (@Rep.reidx _ q11 _ s _
                     (@Rep.reidx _ q11 _ s q16 q17 q22) q26) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q25 _ q27 q38 q28 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q5 s q25) _ q39 :);
                     have q41 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ (ieval s q25) _ (fun i => q16 (q22.run (q26.run i)) (q27 i)) q37 q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ q21 _ (fun i =>
                     q23 (q26.run i)) q32 (@Rep.reidx _ q11 _ q21 q23 q24 q26) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q25 _ q27 q42 q28 :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _
                     (@ieval._proof_1 I q5 q21 q25) _ q43 :); (Transfer.tr_eq _ _ _ (ieval q21 q25) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q29 _ q41) q44 :) :); (Transfer.tr_all _ _ (fun i => ieval r i - ieval s i = ieval q21 i)
                     (fun i i_1 => q9 (q15.run (q22.run i)) i_1 - q16 (q22.run i) i_1 = q23 i i_1) (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q15) q22) q46 :) :); have q49 := (@Transfer.tr_ex q15.stage q11 (fun i => q2 (q8.run
                     (q15.run i)) → ℝ) (fun g => ∀ (i : Obj.El I), ieval r i - ieval s i = ieval g i) (fun i g => ∀ (i_1 : q2 (q8.run (q15.run i))), q9 (q15.run i) i_1 - q16 i i_1 = g i_1) q20 q48 :); have q52 := (fun
                     (q50 : ShelfModel.Sample) => @AutoInt.solve (q2 (q8.run (q15.run q50))) ℝ (fun i => q9 (q15.run q50) i - q16 q50 i) :); (Transfer.doneBase q15.stage _ (Transfer.finish _ _ q49 q52) :) :);
                     (Transfer.discharge _ _ q11 _ _ q14 q54 :) :); (Transfer.discharge _ _ q11 _ _ q7 q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q56 :)
                   exact AutoInt.of_spec (Transfer.doneClose _ _ q58))) (fun i => r i - s i) (fun i => ?_)
  rw [Scale.R.val_sub]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := ieval r i - ieval s i
   let q3 := Scale.R.val (f i) - Scale.R.val (g i)
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Tropic.Step.one q5
   let q7 := ieval s i - Scale.R.val (g i)
   have q8 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q7) (@Iff.refl _) (hs i)
   let q10 := Tropic.Step.two q5
   let q11 := q2 - q3
   let q12 := ieval r i - Scale.R.val (f i)
   let q13 : (Tropic.Basis q5) := { base := 19, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => q6) (Tropic.fork q5 2 (fun h => q11) (Tropic.fork q5 3 (fun h => q2) fun h => ieval s i))) (Tropic.fork q5 6
     (Tropic.fork q5 5 (fun h => ieval r i) fun h => q3) (Tropic.fork q5 7 (fun h => Scale.R.val (g i)) (Tropic.fork q5 8 (fun h => Scale.R.val (f i)) fun h => q12))) }
   have q14 := Tropic.spot_intro q5 q13 4 (ieval s i) 19 rfl rfl
   have q15 := Tropic.spot_intro q5 q13 5 (ieval r i) 19 rfl rfl
   have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q13 3 q2 19 rfl rfl) _ _ q14 _ _ q15 (Tropic.Op.subRow q5 (ieval r i) (ieval s i))
   have q17 := Tropic.spot_intro q5 q13 7 (Scale.R.val (g i)) 19 rfl rfl
   have q18 := Tropic.spot_intro q5 q13 8 (Scale.R.val (f i)) 19 rfl rfl
   have q19 := Tropic.Op.subRow q5 (Scale.R.val (f i)) (Scale.R.val (g i))
   have q20 := Tropic.Lin.radd q5 q13 q3 (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.spot_intro q5 q13 6 q3 19 rfl rfl) (Scale.R.val (g i)) (Tropic.Pack.spot (Nat.pow 19 7)) q17 (Scale.R.val (f i)) (Tropic.Pack.spot (Nat.pow 19 8)) q18 q19
   have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q16) _ q20
   have q22 := Tropic.Op.subRow q5 (ieval r i) (Scale.R.val (f i))
   have q23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q13 9 q12 19 rfl rfl) _ _ q18 _ _ q15 q22
   have q24 := Tropic.Lin.rzPlus _ _ _ q23 _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 q7 _ (@Tropic.spot_intro q5 q13 0 q7 19 rfl rfl) _ _ q17 _ _ q14 (@Tropic.Op.subRow q5 _ _)))
   have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 q11 _ (@Tropic.spot_intro q5 q13 2 q11 19 rfl rfl) q3 _ (Tropic.spot_intro q5 q13 6 q3 19 rfl rfl) q2 _ (Tropic.spot_intro q5 q13 3 q2 19 rfl rfl)
     (@Tropic.Op.subRow q5 q2 q3))) _ q24
   have q26 := Tropic.Lin.ofZero _ _ false q11 _ (Tropic.Lin.rzPlus _ _ _ q21 _ q25)
   have q28 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q12) (@Iff.refl _) (hr i)
   have q34 := Tropic.checked q5 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))) 19 rfl rfl
   have q44 := fun (q1 : ¬AlmostEq (Scale.v G) q2 q3) => have q30 := (fun (q29 : ¬Tropic.Cmp q5 (Scale.v G) q6 q11) => q1 (@Iff.mpr _ _ (@Iff.refl _) q29) :); have q31 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30)
     (Tropic.Step.cmp_z _ _ _ _ q8) :); have q32 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 1 q6 19 rfl rfl) _ _ (Tropic.spot_intro q5 q13 2 q11 19 rfl rfl) (Classical.byContradiction q30) (Tropic.Step.cmp_z _ _ _ _ q8)
     (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q36 := (fun (q27 : Tropic.Cmp q5 q10 q11 q12) => have q33 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 2 q11 19 rfl rfl) _ _ (Tropic.spot_intro q5 q13 9 q12 19 rfl rfl) q27 q31
     (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q13 9 q12 19 rfl rfl) _ _ (Tropic.spot_intro q5 q13 1 q6 19 rfl rfl) q28 (Tropic.Step.cmp_link _ _ _ _ q27 q31) _
     (Tropic.Mag.plus _ _ _ _ q32 _ q33) q34 :); (Tropic.Mag.finish _ _ q35 :) :); have q37 := (Tropic.Lin.ofSmall q5 q13 false q11 true q12 (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.spot_intro q5 q13 9 q12 19 rfl rfl) q36 :);
     have q41 := (fun (q9 : ¬Tropic.Cmp q5 q10 q11 q7) => have q38 := (Tropic.Lin.ofSmall q5 q13 false q11 false q7 (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.spot_intro q5 q13 0 q7 19 rfl rfl) q9 :);
     have q39 := (Tropic.Lin.plus q5 q13 false q11 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) q37 (Tropic.Pack.spot (Nat.pow 19 0)) q38 :); (Tropic.Lin.finish q5 q13 false q11 true (Tropic.Pack.spot (Nat.pow 19 2))
     (@Tropic.spot_intro q5 _ 2 q11 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 4)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot
     (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Lin.plus _ _ _ _ _ q26 _ q39) 0
     (@Tropic.checked q5 q13 _ 19 rfl rfl) q31 :) :); have q42 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q41) q31 :); have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 19 rfl rfl) _ _
     (@Tropic.spot_intro _ _ 1 _ 19 rfl rfl) q8 q42 _ (@Tropic.Mag.plus q5 q13 _ _ q32 _ (@Tropic.Mag.weak q5 q13 _ q10 q11 _ (Tropic.spot_intro q5 q13 2 q11 19 rfl rfl) q7 _ (Tropic.spot_intro q5 q13 0 q7 19 rfl rfl)
     (Classical.byContradiction q41) q31 (Tropic.Mag.twoMark q5 (Scale.v G)))) (@Tropic.checked q5 q13 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q43 :)
   exact Classical.byContradiction q44)

theorem max (hf : Global f) (hg : Global g) : Global (fun i => max (f i) (g i)) := by
  obtain ⟨r,hr⟩ := hf
  obtain ⟨s,hs⟩ := hg
  refine of_approx (hr := by (set_option backward.isDefEq.respectTransparency false in
                   let q5 := fixed ℝ
                   let q11 := Arr I q5
                   have q58 := fun (q1 : ShelfModel.Stage) => have q56 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ q2
                     (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _ (fun i => ℝ) q4 (@Transfer.tr_std q1 Type ℝ) :); have q7 := (Transfer.Prog.rep_readType _
                     (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :); have q55 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → q2 (q8.run i) → ℝ) (q10 : Rep q8.stage r q9) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type u_1)
                     (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _
                     (fun i => ℝ) q12 (@Transfer.tr_std q8.stage Type ℝ) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q54 := (fun (q15 : Reidx q8.stage) (q16 : (i : ShelfModel.Sample) → q2 (q8.run
                     (q15.run i)) → ℝ) (q17 : Rep q15.stage s q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q8.run (q15.run i)))
                     (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q8) q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _ (fun i => ℝ) q18
                     (@Transfer.tr_std q15.stage Type ℝ) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q19 :); have q48 := (fun (q21 : Obj.El q11) (q22 : Reidx q15.stage) (q23 : (i : ShelfModel.Sample) → q2
                     (q8.run (q15.run (q22.run i))) → ℝ) (q24 : Rep q22.stage q21 q23) => have q46 := (fun (q25 : Obj.El I) (q26 : Reidx q22.stage) (q27 : (i : ShelfModel.Sample) → q2 (q8.run (q15.run (q22.run (q26.run i)))))
                     (q28 : Rep q26.stage q25 q27) => have q29 := (@instMaxHy._proof_1 ℝ Real.instMax (ieval r q25) (ieval s q25) :); have q30 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q15) q22) q26 :);
                     have q31 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q8.run (q15.run (q22.run (q26.run i))))) (@Transfer.Prog.models_empty q26.stage) q30 :);
                     have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _ (fun i => ℝ) q31 (@Transfer.tr_std q26.stage Type ℝ) :); have q33 := (Rep.reidx (Rep.reidx (Rep.reidx q10 q15) q22) q26 :);
                     have q34 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ r _ (fun i => q9 (q15.run (q22.run (q26.run i)))) q32 q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q25 _ q27 q34 q28 :);
                     have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q5 r q25) _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ (ieval r q25) _ (fun i => q9 (q15.run (q22.run (q26.run i))) (q27 i))
                     (@Transfer.Prog.models_empty q26.stage) q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ s _ (fun i => q16 (q22.run (q26.run i))) q32 (@Rep.reidx _ q11 _ s _
                     (@Rep.reidx _ q11 _ s q16 q17 q22) q26) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q25 _ q27 q38 q28 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q5 s q25) _ q39 :);
                     have q41 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ (ieval s q25) _ (fun i => q16 (q22.run (q26.run i)) (q27 i)) q37 q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ q21 _ (fun i =>
                     q23 (q26.run i)) q32 (@Rep.reidx _ q11 _ q21 q23 q24 q26) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q25 _ q27 q42 q28 :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _
                     (@ieval._proof_1 I q5 q21 q25) _ q43 :); (Transfer.tr_eq _ _ _ (ieval q21 q25) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q29 _ q41) q44 :) :); (Transfer.tr_all _ _ (fun i => Max.max (ieval r i) (ieval s i) = ieval q21 i)
                     (fun i i_1 => Max.max (q9 (q15.run (q22.run i)) i_1) (q16 (q22.run i) i_1) = q23 i i_1) (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q15) q22) q46 :) :); have q49 := (@Transfer.tr_ex q15.stage q11 (fun i => q2 (q8.run
                     (q15.run i)) → ℝ) (fun g => ∀ (i : Obj.El I), Max.max (ieval r i) (ieval s i) = ieval g i) (fun i g => ∀ (i_1 : q2 (q8.run (q15.run i))), Max.max (q9 (q15.run i) i_1) (q16 i i_1) = g i_1) q20 q48 :); have q52 := (fun
                     (q50 : ShelfModel.Sample) => @AutoInt.solve (q2 (q8.run (q15.run q50))) ℝ (fun i => Max.max (q9 (q15.run q50) i) (q16 q50 i)) :); (Transfer.doneBase q15.stage _ (Transfer.finish _ _ q49 q52) :) :);
                     (Transfer.discharge _ _ q11 _ _ q14 q54 :) :); (Transfer.discharge _ _ q11 _ _ q7 q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q56 :)
                   exact AutoInt.of_spec (Transfer.doneClose _ _ q58))) (fun i => Max.max (r i) (s i)) (fun i => ?_)
  rw [Scale.R.val_max]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := ieval r i
   let q3 := ieval s i
   let q4 := Max.max q2 q3
   let q5 := Scale.R.val (f i)
   let q6 := Scale.R.val (g i)
   let q7 := Max.max q5 q6
   have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q9 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
   let q10 := Tropic.Step.one q9
   let q11 := q2 - q5
   have q12 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v G) q10 q11) (@Iff.refl _) (hr i)
   let q14 := Tropic.Step.two q9
   let q15 := Tropic.Op.sub q9 q7 q6
   let q16 := q4 - q7
   let q17 := Tropic.Op.sub q9 q4 q2
   let q18 := Tropic.Op.sub q9 q4 q3
   let q19 := Tropic.Op.sub q9 q7 q5
   let q20 := q3 - q6
   let q21 : (Tropic.Basis q9) := { base := 25, env := Tropic.fork q9 6 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q11) (Tropic.fork q9 1 (fun h => q10) fun h => q16)) (Tropic.fork q9 4 (Tropic.fork q9 3 (fun h => q15) fun h => q17)
                                      (Tropic.fork q9 5 (fun h => q2) fun h => q4))) (Tropic.fork q9 9 (Tropic.fork q9 7 (fun h => q18) (Tropic.fork q9 8 (fun h => q3) fun h => q19)) (Tropic.fork q9 11 (Tropic.fork q9 10 (fun h => q5)
     fun h => q7) (Tropic.fork q9 12 (fun h => q6) fun h => q20))) }
   have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q21 4 q17 25 rfl rfl) _ _ (Tropic.spot_intro q9 q21 5 q2 25 rfl rfl) _ _ (Tropic.spot_intro q9 q21 6 q4 25 rfl rfl) (Tropic.Op.subRow q9 q4 q2)
   have q23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q21 7 q18 25 rfl rfl) _ _ (Tropic.spot_intro q9 q21 8 q3 25 rfl rfl) _ _ (Tropic.spot_intro q9 q21 6 q4 25 rfl rfl) (Tropic.Op.subRow q9 q4 q3)
   have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q21 9 q19 25 rfl rfl) _ _ (Tropic.spot_intro q9 q21 10 q5 25 rfl rfl) _ _ (Tropic.spot_intro q9 q21 11 q7 25 rfl rfl) (Tropic.Op.subRow q9 q7 q5)
   have q25 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q22) _ (Tropic.Lin.rzPlus _ _ _ q23 _ q24)
   have q26 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q21 13 q20 25 rfl rfl) _ _ (Tropic.spot_intro q9 q21 12 q6 25 rfl rfl) _ _ (Tropic.spot_intro q9 q21 8 q3 25 rfl rfl) (Tropic.Op.subRow q9 q3 q6)
   have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q21 _ (@Tropic.Lin.radd q9 q21 q11 _ (@Tropic.spot_intro q9 q21 0 q11 25 rfl rfl) q5 _ (Tropic.spot_intro q9 q21 10 q5 25 rfl rfl) q2 _ (Tropic.spot_intro q9 q21 5 q2 25 rfl rfl)
     (@Tropic.Op.subRow q9 q2 q5))) _ q26
   have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q21 _ (@Tropic.Lin.radd q9 q21 q15 _ (@Tropic.spot_intro q9 q21 3 q15 25 rfl rfl) q6 _ (@Tropic.spot_intro q9 q21 12 q6 25 rfl rfl) q7 _
     (Tropic.spot_intro q9 q21 11 q7 25 rfl rfl) (@Tropic.Op.subRow q9 q7 q6))) _ q27
   have q29 := Tropic.Lin.ofZero _ _ true q15 _ (Tropic.Lin.rzPlus _ _ _ q25 _ q28)
   have q30 := Tropic.Lin.ofGood _ _ true q15 false _ _ (Tropic.spot_intro q9 q21 4 q17 25 rfl rfl) (Tropic.Op.maxX q9 q2 q3)
   have q32 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q21 2 q16 25 rfl rfl) _ _ (Tropic.spot_intro q9 q21 11 q7 25 rfl rfl) _ _ (Tropic.spot_intro q9 q21 6 q4 25 rfl rfl) (Tropic.Op.subRow q9 q4 q7)
   have q33 := Tropic.Lin.rzPlus _ _ _ q32 _ (@Tropic.Lin.rzNeg q9 q21 _ (@Tropic.Lin.radd q9 q21 q11 _ (@Tropic.spot_intro q9 q21 0 q11 25 rfl rfl) q5 _ (Tropic.spot_intro q9 q21 10 q5 25 rfl rfl) q2 _
     (Tropic.spot_intro q9 q21 5 q2 25 rfl rfl) (@Tropic.Op.subRow q9 q2 q5)))
   have q34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q9 q21 _ (Tropic.Lin.rzNeg _ _ _ q22) _ q24) _ q33
   have q39 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q9 q21 _ (@Tropic.Lin.rzNeg q9 q21 _ q23) _ (@Tropic.Lin.radd q9 q21 q15 _ (@Tropic.spot_intro q9 q21 3 q15 25 rfl rfl) q6 _ (Tropic.spot_intro q9 q21 12 q6 25 rfl rfl) q7 _
     (Tropic.spot_intro q9 q21 11 q7 25 rfl rfl) (@Tropic.Op.subRow q9 q7 q6))) _ (@Tropic.Lin.rzPlus q9 q21 _ q32 _ (@Tropic.Lin.rzNeg q9 q21 _ q26))
   have q42 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v G) q10 q20) (@Iff.refl _) (hs i)
   have q49 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q21 3 q15 25 rfl rfl) _ _ (Tropic.spot_intro q9 q21 12 q6 25 rfl rfl) _ _ (Tropic.spot_intro q9 q21 11 q7 25 rfl rfl) (Tropic.Op.subRow q9 q7 q6)
   have q50 := Tropic.Lin.rzPlus _ _ _ q49 _ (@Tropic.Lin.rzPlus q9 q21 _ (@Tropic.Lin.radd q9 q21 q11 _ (@Tropic.spot_intro q9 q21 0 q11 25 rfl rfl) q5 _ (Tropic.spot_intro q9 q21 10 q5 25 rfl rfl) q2 _
     (Tropic.spot_intro q9 q21 5 q2 25 rfl rfl) (@Tropic.Op.subRow q9 q2 q5)) _ (@Tropic.Lin.rzNeg q9 q21 _ q26))
   have q51 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q9 q21 _ q22 _ (@Tropic.Lin.rzPlus q9 q21 _ (@Tropic.Lin.rzNeg q9 q21 _ q23) _ (@Tropic.Lin.rzNeg q9 q21 _ q24))) _ q50
   have q57 := Tropic.Lin.ofGood _ _ true q18 false _ _ (Tropic.spot_intro q9 q21 9 q19 25 rfl rfl) (Tropic.Op.maxX q9 q5 q6)
   have q131 := fun (q1 : ¬AlmostEq (Scale.v G) q4 q7) => have q44 := (fun (q43 : ¬Tropic.Cmp q9 (Scale.v G) q10 q16) => q1 (@Iff.mpr _ _ (@Iff.refl _) q43) :); have q45 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q44)
     (Tropic.Step.cmp_z _ _ _ _ q42) :); have q47 := (fun (q41 : Tropic.Cmp q9 q14 q16 q20) => have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q21 13 q20 25 rfl rfl) _ _ (Tropic.spot_intro q9 q21 1 q10 25 rfl rfl) q42
     (Tropic.Step.cmp_link _ _ _ _ q41 q45) _ (@Tropic.Mag.plus q9 q21 _ _ (@Tropic.Mag.weak q9 q21 _ _ q10 _ (Tropic.spot_intro q9 q21 1 q10 25 rfl rfl) q16 _ (Tropic.spot_intro q9 q21 2 q16 25 rfl rfl) (Classical.byContradiction q44)
     (Tropic.Step.cmp_z _ _ _ _ q42) (@Tropic.Mag.rootMark q9 _)) _ (@Tropic.Mag.weak q9 q21 _ q14 q16 _ (Tropic.spot_intro q9 q21 2 q16 25 rfl rfl) q20 _ (Tropic.spot_intro q9 q21 13 q20 25 rfl rfl) q41 q45 (@Tropic.Mag.twoMark q9 _)))
     (@Tropic.checked q9 q21 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q46 :) :); have q65 := (fun (q63 : Tropic.Cmp q9 q14 q16 q11) => have q64 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q21 0 q11 25 rfl rfl) _ _
     (Tropic.spot_intro q9 q21 1 q10 25 rfl rfl) q12 (Tropic.Step.cmp_link _ _ _ _ q63 q45) _ (@Tropic.Mag.plus q9 q21 _ _ (@Tropic.Mag.weak q9 q21 _ _ q10 _ (Tropic.spot_intro q9 q21 1 q10 25 rfl rfl) q16 _
     (Tropic.spot_intro q9 q21 2 q16 25 rfl rfl) (Classical.byContradiction q44) (Tropic.Step.cmp_z _ _ _ _ q42) (@Tropic.Mag.rootMark q9 _)) _ (@Tropic.Mag.weak q9 q21 _ q14 q16 _ (Tropic.spot_intro q9 q21 2 q16 25 rfl rfl) q11 _
     (Tropic.spot_intro q9 q21 0 q11 25 rfl rfl) q63 q45 (@Tropic.Mag.twoMark q9 _))) (@Tropic.checked q9 q21 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q64 :) :); have q66 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q9 q21 0 q11 25 rfl rfl) q65 :); have q91 := (fun (q40 : Tropic.Cmp q9 q14 q16 q18) => have q54 := (fun (q52 : ¬Tropic.Good q9 false false q17) => Tropic.Step.cmp_link _ _ _ _ q40 q45
     (Tropic.Op.maxComp q9 q2 q3 q52) :); have q55 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q54) :); have q56 := (Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q9 q21 4 q17 25 rfl rfl) q55 :);
     have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))) q56 (Tropic.Pack.spot (Nat.pow 25 9)) q57 :); have q59 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q18 _ q51) _ q58 :);
     have q68 := (Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q9 q21 4 q17 25 rfl rfl) (Classical.byContradiction q54) :); have q69 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q16 _ q34) (Tropic.Pack.spot
     (Nat.pow 25 4)) q68 :); have q71 := (fun (q61 : Tropic.Good q9 false false q19) => have q62 := (Tropic.Lin.ofGood _ _ false q16 true _ _ (Tropic.spot_intro q9 q21 9 q19 25 rfl rfl) q61 :); have q67 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))) q62 (Tropic.Pack.spot (Nat.pow 25 0)) q66 :); (Tropic.Lin.finish q9 q21 false q16 false (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.spot_intro q9 q21 2 q16 25 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot
     (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))))))) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.spot (Nat.pow 25 0))))
     (Tropic.Lin.plus _ _ _ _ _ q69 _ q67) 0 (@Tropic.checked q9 q21 _ 25 rfl rfl) q45 :) :); have q73 := (fun (q60 : Tropic.Cmp q9 q14 q18 q15) => Tropic.Step.cmp_link _ _ _ _ q60 (Tropic.Step.cmp_link _ _ _ _ q40 q45)
     (Tropic.Op.maxComp q9 q5 q6 q71) :); have q74 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q21 3 q15 25 rfl rfl) q73 :); have q78 := (fun (q75 : Tropic.Promo q9 true q18 q11) =>
     have q76 := (Tropic.Step.cmp_link _ q14 _ _ (Tropic.Step.promo_cmp _ _ _ _ q75) (Tropic.Step.cmp_link _ _ _ _ q40 q45) :); have q77 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q21 0 q11 25 rfl rfl) _ _
     (Tropic.spot_intro q9 q21 2 q16 25 rfl rfl) q65 q76 _ (@Tropic.Mag.plus q9 q21 q14 _ (@Tropic.Mag.weak q9 q21 q14 q14 q16 _ (Tropic.spot_intro q9 q21 2 q16 25 rfl rfl) q18 _ (Tropic.spot_intro q9 q21 7 q18 25 rfl rfl) q40 q45
     (@Tropic.Mag.rootMark q9 q14)) _ (@Tropic.Mag.weak q9 q21 q14 q14 q18 _ (Tropic.spot_intro q9 q21 7 q18 25 rfl rfl) q11 _ (Tropic.spot_intro q9 q21 0 q11 25 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q75)
     (Tropic.Step.cmp_link _ _ _ _ q40 q45) (@Tropic.Mag.rootMark q9 q14))) (@Tropic.checked q9 q21 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q77 :) :); have q79 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q9 q21 0 q11 25 rfl rfl) q78 :); have q85 := (fun (q83 : Tropic.Good q9 true true q18) => have q84 := (Tropic.Step.sign_zero _ _ (Tropic.Op.maxY q9 q2 q3) q83 :); (Tropic.Step.cmp_link _ _ _ _ q40 q45 q84 :) :);
     have q87 := (fun (q48 : ¬Tropic.Promo q9 false q18 q20) => have q80 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q21 13 q20 25 rfl rfl) q48 :); have q81 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 0))) q79 (Tropic.Pack.spot (Nat.pow 25 13)) q80 :); have q82 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))) q74 _ q81 :); (Tropic.Lin.finish q9 q21 true q18 true (Tropic.Pack.spot
     (Nat.pow 25 7)) (Tropic.spot_intro q9 q21 7 q18 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.spot
     (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11)))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 13)) (Tropic.Pack.spot
     (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.spot (Nat.pow 25 9)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.spot (Nat.pow 25 13))))) (Tropic.Lin.plus _ _ _ _ _ q59 _ q82) 0 (@Tropic.checked q9 q21 _ 25 rfl rfl) q85 :) :);
     have q88 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q87) :); have q89 := (Tropic.Step.cmp_link _ q14 _ _ q88 (Tropic.Step.cmp_link _ _ _ _ q40 q45) :); have q90 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q9 q21 13 q20 25 rfl rfl) _ _ (Tropic.spot_intro q9 q21 2 q16 25 rfl rfl) q47 q89 _ (@Tropic.Mag.plus q9 q21 q14 _ (@Tropic.Mag.weak q9 q21 q14 q14 q16 _ (Tropic.spot_intro q9 q21 2 q16 25 rfl rfl) q18 _
     (Tropic.spot_intro q9 q21 7 q18 25 rfl rfl) q40 q45 (@Tropic.Mag.rootMark q9 q14)) _ (@Tropic.Mag.weak q9 q21 q14 q14 q18 _ (Tropic.spot_intro q9 q21 7 q18 25 rfl rfl) q20 _ (Tropic.spot_intro q9 q21 13 q20 25 rfl rfl) q88
     (Tropic.Step.cmp_link _ _ _ _ q40 q45) (@Tropic.Mag.rootMark q9 q14))) (@Tropic.checked q9 q21 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q90 :) :); have q92 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q9 q21 7 q18 25 rfl rfl) q91 :); have q93 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q16 _ q39) (Tropic.Pack.spot (Nat.pow 25 7)) q92 :); have q95 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q9 q21 13 q20 25 rfl rfl) q47 :); have q98 := (fun (q38 : ¬Tropic.Cmp q9 q14 q16 q15) => have q94 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q9 q21 3 q15 25 rfl rfl) q38 :);
     have q96 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))) q94 (Tropic.Pack.spot (Nat.pow 25 13)) q95 :); (Tropic.Lin.finish q9 q21 false q16 false (Tropic.Pack.spot (Nat.pow 25 2))
     (Tropic.spot_intro q9 q21 2 q16 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot
     (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 25 13)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))))))) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3)))
     (Tropic.Pack.spot (Nat.pow 25 13)))) (Tropic.Lin.plus _ _ _ _ _ q93 _ q96) 0 (@Tropic.checked q9 q21 _ 25 rfl rfl) q45 :) :); have q100 := (fun (q37 : ¬Tropic.Good q9 false false q19) => Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q98) q45 (Tropic.Op.maxComp q9 q5 q6 q37) :); have q101 := (Tropic.Lin.ofGood _ _ false q16 true _ _ (Tropic.spot_intro q9 q21 9 q19 25 rfl rfl) (Classical.byContradiction q100) :);
     have q102 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))) q101 (Tropic.Pack.spot (Nat.pow 25 0)) q66 :); have q104 := (fun (q31 : Tropic.Good q9 false false q17) =>
     have q35 := (Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q9 q21 4 q17 25 rfl rfl) q31 :); have q36 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q16 _ q34) (Tropic.Pack.spot (Nat.pow 25 4)) q35 :);
     (Tropic.Lin.finish q9 q21 false q16 false (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.spot_intro q9 q21 2 q16 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot
     (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))))))) (Tropic.Pack.spot (Nat.pow 25 4)))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Lin.plus _ _ _ _ _ q36 _ q102) 0 (@Tropic.checked q9 q21 _ 25 rfl rfl) q45 :) :);
     have q105 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp q9 q2 q3 q104) :); have q106 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q9 q21 7 q18 25 rfl rfl) q105 :); have q107 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 25 4)) q30 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))) q106 :); have q108 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q100) :); have q109 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _
     (Tropic.spot_intro q9 q21 9 q19 25 rfl rfl) q108 :); have q112 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q98) q45 :); have q114 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q21 1 q10 25 rfl rfl) _ _
     (Tropic.spot_intro q9 q21 2 q16 25 rfl rfl) (Classical.byContradiction q44) (Tropic.Step.cmp_z _ _ _ _ q42) (Tropic.Mag.rootMark q9 (Scale.v G)) :); have q117 := (fun (q111 : Tropic.Promo q9 true q15 q20) =>
     have q113 := (Tropic.Step.cmp_link _ q14 _ _ (Tropic.Step.promo_cmp _ _ _ _ q111) q112 :); have q115 := (Tropic.Mag.plus _ _ _ _ q114 _ (@Tropic.Mag.plus q9 q21 _ _ (@Tropic.Mag.weak q9 q21 _ q14 q16 _
     (Tropic.spot_intro q9 q21 2 q16 25 rfl rfl) q15 _ (Tropic.spot_intro q9 q21 3 q15 25 rfl rfl) (Classical.byContradiction q98) q45 (@Tropic.Mag.twoMark q9 _)) _ (@Tropic.Mag.weak q9 q21 _ q14 q15 _
     (Tropic.spot_intro q9 q21 3 q15 25 rfl rfl) q20 _ (Tropic.spot_intro q9 q21 13 q20 25 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q111) q112 (@Tropic.Mag.twoMark q9 _))) :); have q116 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q9 q21 13 q20 25 rfl rfl) _ _ (Tropic.spot_intro q9 q21 1 q10 25 rfl rfl) q42 q113 _ q115 (@Tropic.checked q9 q21 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q116 :) :); have q118 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q9 q21 13 q20 25 rfl rfl) q117 :); have q125 := (fun (q122 : Tropic.Good q9 true true q15) => have q123 := (Tropic.Step.sign_zero _ _ (Tropic.Op.maxY q9 q5 q6) q122 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q98) q45 q123 :) :); have q127 := (fun (q13 : ¬Tropic.Cmp q9 q14 q15 q11) => have q110 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q9 q21 0 q11 25 rfl rfl) q13 :);
     have q119 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 0)) q110 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 13))) q118 :); have q120 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 9))) q109 _ q119 :); have q121 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q29 _ q107) _ q120 :); (Tropic.Lin.finish q9 q21 true q15 true (Tropic.Pack.spot (Nat.pow 25 3))
     (@Tropic.spot_intro q9 _ 3 q15 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.spot
     (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 13)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 8))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 13)))))) q121 0 (@Tropic.checked q9 q21 _ 25 rfl rfl) q125 :) :); have q128 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q127) q112 :);
     have q129 := (Tropic.Mag.plus _ _ _ _ q114 _ (@Tropic.Mag.plus q9 q21 _ _ (@Tropic.Mag.weak q9 q21 _ q14 q16 _ (Tropic.spot_intro q9 q21 2 q16 25 rfl rfl) q15 _ (Tropic.spot_intro q9 q21 3 q15 25 rfl rfl)
     (Classical.byContradiction q98) q45 (@Tropic.Mag.twoMark q9 _)) _ (@Tropic.Mag.weak q9 q21 _ q14 q15 _ (Tropic.spot_intro q9 q21 3 q15 25 rfl rfl) q11 _ (Tropic.spot_intro q9 q21 0 q11 25 rfl rfl) (Classical.byContradiction q127) q112
     (@Tropic.Mag.twoMark q9 _))) :); have q130 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 25 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 25 rfl rfl) q12 q128 _ q129 (@Tropic.checked q9 q21 _ 25 rfl rfl) :);
     (Tropic.Mag.finish _ _ q130 :)
   exact Classical.byContradiction q131)

set_option maxHeartbeats 4000000 in
theorem min (hf : Global f) (hg : Global g) : Global (fun i => min (f i) (g i)) := by
  obtain ⟨r,hr⟩ := hf
  obtain ⟨s,hs⟩ := hg
  refine of_approx (hr := by (set_option backward.isDefEq.respectTransparency false in
                   let q5 := fixed ℝ
                   let q11 := Arr I q5
                   have q58 := fun (q1 : ShelfModel.Stage) => have q56 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ q2
                     (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _ (fun i => ℝ) q4 (@Transfer.tr_std q1 Type ℝ) :); have q7 := (Transfer.Prog.rep_readType _
                     (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :); have q55 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → q2 (q8.run i) → ℝ) (q10 : Rep q8.stage r q9) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type u_1)
                     (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _
                     (fun i => ℝ) q12 (@Transfer.tr_std q8.stage Type ℝ) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q54 := (fun (q15 : Reidx q8.stage) (q16 : (i : ShelfModel.Sample) → q2 (q8.run
                     (q15.run i)) → ℝ) (q17 : Rep q15.stage s q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q8.run (q15.run i)))
                     (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q8) q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _ (fun i => ℝ) q18
                     (@Transfer.tr_std q15.stage Type ℝ) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q19 :); have q48 := (fun (q21 : Obj.El q11) (q22 : Reidx q15.stage) (q23 : (i : ShelfModel.Sample) → q2
                     (q8.run (q15.run (q22.run i))) → ℝ) (q24 : Rep q22.stage q21 q23) => have q46 := (fun (q25 : Obj.El I) (q26 : Reidx q22.stage) (q27 : (i : ShelfModel.Sample) → q2 (q8.run (q15.run (q22.run (q26.run i)))))
                     (q28 : Rep q26.stage q25 q27) => have q29 := (@instMinHy._proof_1 ℝ Real.instMin (ieval r q25) (ieval s q25) :); have q30 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q15) q22) q26 :);
                     have q31 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q8.run (q15.run (q22.run (q26.run i))))) (@Transfer.Prog.models_empty q26.stage) q30 :);
                     have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _ (fun i => ℝ) q31 (@Transfer.tr_std q26.stage Type ℝ) :); have q33 := (Rep.reidx (Rep.reidx (Rep.reidx q10 q15) q22) q26 :);
                     have q34 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ r _ (fun i => q9 (q15.run (q22.run (q26.run i)))) q32 q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q25 _ q27 q34 q28 :);
                     have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q5 r q25) _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ (ieval r q25) _ (fun i => q9 (q15.run (q22.run (q26.run i))) (q27 i))
                     (@Transfer.Prog.models_empty q26.stage) q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ s _ (fun i => q16 (q22.run (q26.run i))) q32 (@Rep.reidx _ q11 _ s _
                     (@Rep.reidx _ q11 _ s q16 q17 q22) q26) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q25 _ q27 q38 q28 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q5 s q25) _ q39 :);
                     have q41 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ (ieval s q25) _ (fun i => q16 (q22.run (q26.run i)) (q27 i)) q37 q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ q21 _ (fun i =>
                     q23 (q26.run i)) q32 (@Rep.reidx _ q11 _ q21 q23 q24 q26) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q25 _ q27 q42 q28 :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _
                     (@ieval._proof_1 I q5 q21 q25) _ q43 :); (Transfer.tr_eq _ _ _ (ieval q21 q25) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q29 _ q41) q44 :) :); (Transfer.tr_all _ _ (fun i => Min.min (ieval r i) (ieval s i) = ieval q21 i)
                     (fun i i_1 => Min.min (q9 (q15.run (q22.run i)) i_1) (q16 (q22.run i) i_1) = q23 i i_1) (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q15) q22) q46 :) :); have q49 := (@Transfer.tr_ex q15.stage q11 (fun i => q2 (q8.run
                     (q15.run i)) → ℝ) (fun g => ∀ (i : Obj.El I), Min.min (ieval r i) (ieval s i) = ieval g i) (fun i g => ∀ (i_1 : q2 (q8.run (q15.run i))), Min.min (q9 (q15.run i) i_1) (q16 i i_1) = g i_1) q20 q48 :); have q52 := (fun
                     (q50 : ShelfModel.Sample) => @AutoInt.solve (q2 (q8.run (q15.run q50))) ℝ (fun i => Min.min (q9 (q15.run q50) i) (q16 q50 i)) :); (Transfer.doneBase q15.stage _ (Transfer.finish _ _ q49 q52) :) :);
                     (Transfer.discharge _ _ q11 _ _ q14 q54 :) :); (Transfer.discharge _ _ q11 _ _ q7 q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q56 :)
                   exact AutoInt.of_spec (Transfer.doneClose _ _ q58))) (fun i => Min.min (r i) (s i)) (fun i => ?_)
  rw [Scale.R.val_min]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := ieval r i
   let q3 := ieval s i
   let q4 := Min.min q2 q3
   let q5 := Scale.R.val (f i)
   let q6 := Scale.R.val (g i)
   let q7 := Min.min q5 q6
   have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q9 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
   let q10 := Tropic.Step.one q9
   let q11 := q2 - q5
   have q12 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v G) q10 q11) (@Iff.refl _) (hr i)
   let q14 := Tropic.Step.two q9
   let q15 := Tropic.Op.sub q9 q6 q7
   let q16 := q4 - q7
   let q17 := Tropic.Op.sub q9 q2 q4
   let q18 := Tropic.Op.sub q9 q3 q4
   let q19 := Tropic.Op.sub q9 q5 q7
   let q20 := q3 - q6
   let q21 : (Tropic.Basis q9) := { base := 25, env := Tropic.fork q9 6 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q11) (Tropic.fork q9 1 (fun h => q10) fun h => q16)) (Tropic.fork q9 4 (Tropic.fork q9 3 (fun h => q15) fun h => q17)
                                      (Tropic.fork q9 5 (fun h => q4) fun h => q2))) (Tropic.fork q9 9 (Tropic.fork q9 7 (fun h => q18) (Tropic.fork q9 8 (fun h => q3) fun h => q19)) (Tropic.fork q9 11 (Tropic.fork q9 10 (fun h => q7)
     fun h => q5) (Tropic.fork q9 12 (fun h => q6) fun h => q20))) }
   have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q21 4 q17 25 rfl rfl) _ _ (Tropic.spot_intro q9 q21 5 q4 25 rfl rfl) _ _ (Tropic.spot_intro q9 q21 6 q2 25 rfl rfl) (Tropic.Op.subRow q9 q2 q4)
   have q23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q21 7 q18 25 rfl rfl) _ _ (Tropic.spot_intro q9 q21 5 q4 25 rfl rfl) _ _ (Tropic.spot_intro q9 q21 8 q3 25 rfl rfl) (Tropic.Op.subRow q9 q3 q4)
   have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q21 9 q19 25 rfl rfl) _ _ (Tropic.spot_intro q9 q21 10 q7 25 rfl rfl) _ _ (Tropic.spot_intro q9 q21 11 q5 25 rfl rfl) (Tropic.Op.subRow q9 q5 q7)
   have q25 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q22) _ (Tropic.Lin.rzPlus _ _ _ q23 _ q24)
   have q26 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q21 0 q11 25 rfl rfl) _ _ (Tropic.spot_intro q9 q21 11 q5 25 rfl rfl) _ _ (Tropic.spot_intro q9 q21 6 q2 25 rfl rfl) (Tropic.Op.subRow q9 q2 q5)
   have q27 := Tropic.Lin.rzPlus _ _ _ q26 _ (@Tropic.Lin.rzNeg q9 q21 _ (@Tropic.Lin.radd q9 q21 q20 _ (@Tropic.spot_intro q9 q21 13 q20 25 rfl rfl) q6 _ (@Tropic.spot_intro q9 q21 12 q6 25 rfl rfl) q3 _
     (Tropic.spot_intro q9 q21 8 q3 25 rfl rfl) (@Tropic.Op.subRow q9 q3 q6)))
   have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q21 _ (@Tropic.Lin.radd q9 q21 q15 _ (@Tropic.spot_intro q9 q21 3 q15 25 rfl rfl) q7 _ (Tropic.spot_intro q9 q21 10 q7 25 rfl rfl) q6 _
     (@Tropic.spot_intro q9 q21 12 q6 25 rfl rfl) (@Tropic.Op.subRow q9 q6 q7))) _ q27
   have q29 := Tropic.Lin.ofZero _ _ true q15 _ (Tropic.Lin.rzPlus _ _ _ q25 _ q28)
   have q30 := Tropic.Lin.ofGood _ _ true q15 false _ _ (Tropic.spot_intro q9 q21 4 q17 25 rfl rfl) (Tropic.Op.minX q9 q2 q3)
   have q32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q9 q21 _ q22 _ (@Tropic.Lin.rzNeg q9 q21 _ q24)) _ (@Tropic.Lin.rzPlus q9 q21 _ (@Tropic.Lin.radd q9 q21 q16 _ (Tropic.spot_intro q9 q21 2 q16 25 rfl rfl) q7 _
     (Tropic.spot_intro q9 q21 10 q7 25 rfl rfl) q4 _ (Tropic.spot_intro q9 q21 5 q4 25 rfl rfl) (@Tropic.Op.subRow q9 q4 q7)) _ (@Tropic.Lin.rzNeg q9 q21 _ q26))
   have q37 := Tropic.Lin.rzPlus _ _ _ q23 _ (@Tropic.Lin.rzNeg q9 q21 _ (@Tropic.Lin.radd q9 q21 q15 _ (@Tropic.spot_intro q9 q21 3 q15 25 rfl rfl) q7 _ (Tropic.spot_intro q9 q21 10 q7 25 rfl rfl) q6 _
     (@Tropic.spot_intro q9 q21 12 q6 25 rfl rfl) (@Tropic.Op.subRow q9 q6 q7)))
   have q38 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q21 2 q16 25 rfl rfl) _ _ (Tropic.spot_intro q9 q21 10 q7 25 rfl rfl) _ _ (Tropic.spot_intro q9 q21 5 q4 25 rfl rfl) (Tropic.Op.subRow q9 q4 q7)
   have q39 := Tropic.Lin.rzPlus _ _ _ q38 _ (@Tropic.Lin.rzNeg q9 q21 _ (@Tropic.Lin.radd q9 q21 q20 _ (@Tropic.spot_intro q9 q21 13 q20 25 rfl rfl) q6 _ (@Tropic.spot_intro q9 q21 12 q6 25 rfl rfl) q3 _
     (Tropic.spot_intro q9 q21 8 q3 25 rfl rfl) (@Tropic.Op.subRow q9 q3 q6)))
   have q40 := Tropic.Lin.ofZero _ _ false q16 _ (Tropic.Lin.rzPlus _ _ _ q37 _ q39)
   have q43 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v G) q10 q20) (@Iff.refl _) (hs i)
   have q50 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q21 3 q15 25 rfl rfl) _ _ (Tropic.spot_intro q9 q21 10 q7 25 rfl rfl) _ _ (Tropic.spot_intro q9 q21 12 q6 25 rfl rfl) (Tropic.Op.subRow q9 q6 q7)
   have q51 := Tropic.Lin.rzPlus _ _ _ q50 _ (@Tropic.Lin.rzPlus q9 q21 _ (@Tropic.Lin.rzNeg q9 q21 _ q26) _ (@Tropic.Lin.radd q9 q21 q20 _ (Tropic.spot_intro q9 q21 13 q20 25 rfl rfl) q6 _ (Tropic.spot_intro q9 q21 12 q6 25 rfl rfl) q3 _
     (Tropic.spot_intro q9 q21 8 q3 25 rfl rfl) (@Tropic.Op.subRow q9 q3 q6)))
   have q52 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q9 q21 _ q22 _ (@Tropic.Lin.rzPlus q9 q21 _ (@Tropic.Lin.rzNeg q9 q21 _ q23) _ (@Tropic.Lin.rzNeg q9 q21 _ q24))) _ q51
   have q58 := Tropic.Lin.ofGood _ _ true q18 false _ _ (Tropic.spot_intro q9 q21 9 q19 25 rfl rfl) (Tropic.Op.minX q9 q5 q6)
   have q132 := fun (q1 : ¬AlmostEq (Scale.v G) q4 q7) => have q45 := (fun (q44 : ¬Tropic.Cmp q9 (Scale.v G) q10 q16) => q1 (@Iff.mpr _ _ (@Iff.refl _) q44) :); have q46 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q45)
     (Tropic.Step.cmp_z _ _ _ _ q43) :); have q48 := (fun (q42 : Tropic.Cmp q9 q14 q16 q20) => have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q21 13 q20 25 rfl rfl) _ _ (Tropic.spot_intro q9 q21 1 q10 25 rfl rfl) q43
     (Tropic.Step.cmp_link _ _ _ _ q42 q46) _ (@Tropic.Mag.plus q9 q21 _ _ (@Tropic.Mag.weak q9 q21 _ _ q10 _ (Tropic.spot_intro q9 q21 1 q10 25 rfl rfl) q16 _ (Tropic.spot_intro q9 q21 2 q16 25 rfl rfl) (Classical.byContradiction q45)
     (Tropic.Step.cmp_z _ _ _ _ q43) (@Tropic.Mag.rootMark q9 _)) _ (@Tropic.Mag.weak q9 q21 _ q14 q16 _ (Tropic.spot_intro q9 q21 2 q16 25 rfl rfl) q20 _ (Tropic.spot_intro q9 q21 13 q20 25 rfl rfl) q42 q46 (@Tropic.Mag.twoMark q9 _)))
     (@Tropic.checked q9 q21 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q47 :) :); have q66 := (fun (q64 : Tropic.Cmp q9 q14 q16 q11) => have q65 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q21 0 q11 25 rfl rfl) _ _
     (Tropic.spot_intro q9 q21 1 q10 25 rfl rfl) q12 (Tropic.Step.cmp_link _ _ _ _ q64 q46) _ (@Tropic.Mag.plus q9 q21 _ _ (@Tropic.Mag.weak q9 q21 _ _ q10 _ (Tropic.spot_intro q9 q21 1 q10 25 rfl rfl) q16 _
     (Tropic.spot_intro q9 q21 2 q16 25 rfl rfl) (Classical.byContradiction q45) (Tropic.Step.cmp_z _ _ _ _ q43) (@Tropic.Mag.rootMark q9 _)) _ (@Tropic.Mag.weak q9 q21 _ q14 q16 _ (Tropic.spot_intro q9 q21 2 q16 25 rfl rfl) q11 _
     (Tropic.spot_intro q9 q21 0 q11 25 rfl rfl) q64 q46 (@Tropic.Mag.twoMark q9 _))) (@Tropic.checked q9 q21 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q65 :) :); have q67 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q9 q21 0 q11 25 rfl rfl) q66 :); have q92 := (fun (q41 : Tropic.Cmp q9 q14 q16 q18) => have q55 := (fun (q53 : ¬Tropic.Good q9 false false q17) => Tropic.Step.cmp_link _ _ _ _ q41 q46
     (Tropic.Op.minComp q9 q2 q3 q53) :); have q56 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q55) :); have q57 := (Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q9 q21 4 q17 25 rfl rfl) q56 :);
     have q59 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))) q57 (Tropic.Pack.spot (Nat.pow 25 9)) q58 :); have q60 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q18 _ q52) _ q59 :);
     have q69 := (Tropic.Lin.ofGood _ _ false q16 true _ _ (Tropic.spot_intro q9 q21 4 q17 25 rfl rfl) (Classical.byContradiction q55) :); have q70 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q16 _ q32) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 4))) q69 :); have q72 := (fun (q62 : Tropic.Good q9 false false q19) => have q63 := (Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q9 q21 9 q19 25 rfl rfl) q62 :);
     have q68 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 9)) q63 (Tropic.Pack.spot (Nat.pow 25 0)) q67 :); (Tropic.Lin.finish q9 q21 false q16 false (Tropic.Pack.spot (Nat.pow 25 2))
     (Tropic.spot_intro q9 q21 2 q16 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.spot (Nat.pow 25 5)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9))
     (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Lin.plus _ _ _ _ _ q70 _ q68) 0 (@Tropic.checked q9 q21 _ 25 rfl rfl) q46 :) :); have q74 := (fun (q61 : Tropic.Cmp q9 q14 q18 q15) => Tropic.Step.cmp_link _ _ _ _ q61
     (Tropic.Step.cmp_link _ _ _ _ q41 q46) (Tropic.Op.minComp q9 q5 q6 q72) :); have q75 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q21 3 q15 25 rfl rfl) q74 :); have q79 := (fun
     (q76 : Tropic.Promo q9 false q18 q11) => have q77 := (Tropic.Step.cmp_link _ q14 _ _ (Tropic.Step.promo_cmp _ _ _ _ q76) (Tropic.Step.cmp_link _ _ _ _ q41 q46) :); have q78 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q9 q21 0 q11 25 rfl rfl) _ _ (Tropic.spot_intro q9 q21 2 q16 25 rfl rfl) q66 q77 _ (@Tropic.Mag.plus q9 q21 q14 _ (@Tropic.Mag.weak q9 q21 q14 q14 q16 _ (Tropic.spot_intro q9 q21 2 q16 25 rfl rfl) q18 _
     (Tropic.spot_intro q9 q21 7 q18 25 rfl rfl) q41 q46 (@Tropic.Mag.rootMark q9 q14)) _ (@Tropic.Mag.weak q9 q21 q14 q14 q18 _ (Tropic.spot_intro q9 q21 7 q18 25 rfl rfl) q11 _ (Tropic.spot_intro q9 q21 0 q11 25 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q76) (Tropic.Step.cmp_link _ _ _ _ q41 q46) (@Tropic.Mag.rootMark q9 q14))) (@Tropic.checked q9 q21 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q78 :) :); have q80 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q9 q21 0 q11 25 rfl rfl) q79 :); have q86 := (fun (q84 : Tropic.Good q9 true true q18) => have q85 := (Tropic.Step.sign_zero _ _ (Tropic.Op.minY q9 q2 q3) q84 :); (Tropic.Step.cmp_link _ _ _ _ q41 q46 q85 :) :);
     have q88 := (fun (q49 : ¬Tropic.Promo q9 true q18 q20) => have q81 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q21 13 q20 25 rfl rfl) q49 :); have q82 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 0)) q80
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 13))) q81 :); have q83 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))) q75 _ q82 :); (Tropic.Lin.finish q9 q21 true q18 true (Tropic.Pack.spot
     (Nat.pow 25 7)) (Tropic.spot_intro q9 q21 7 q18 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.spot
     (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 8))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11)))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 13)) (Tropic.Pack.spot
     (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.spot (Nat.pow 25 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 3))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 13)))))) (Tropic.Lin.plus _ _ _ _ _ q60 _ q83) 0 (@Tropic.checked q9 q21 _ 25 rfl rfl) q86 :) :);
     have q89 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q88) :); have q90 := (Tropic.Step.cmp_link _ q14 _ _ q89 (Tropic.Step.cmp_link _ _ _ _ q41 q46) :); have q91 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q9 q21 13 q20 25 rfl rfl) _ _ (Tropic.spot_intro q9 q21 2 q16 25 rfl rfl) q48 q90 _ (@Tropic.Mag.plus q9 q21 q14 _ (@Tropic.Mag.weak q9 q21 q14 q14 q16 _ (Tropic.spot_intro q9 q21 2 q16 25 rfl rfl) q18 _
     (Tropic.spot_intro q9 q21 7 q18 25 rfl rfl) q41 q46 (@Tropic.Mag.rootMark q9 q14)) _ (@Tropic.Mag.weak q9 q21 q14 q14 q18 _ (Tropic.spot_intro q9 q21 7 q18 25 rfl rfl) q20 _ (Tropic.spot_intro q9 q21 13 q20 25 rfl rfl) q89
     (Tropic.Step.cmp_link _ _ _ _ q41 q46) (@Tropic.Mag.rootMark q9 q14))) (@Tropic.checked q9 q21 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q91 :) :); have q93 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q9 q21 7 q18 25 rfl rfl) q92 :); have q94 := (Tropic.Lin.plus _ _ _ _ _ q40 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))) q93 :); have q96 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q9 q21 13 q20 25 rfl rfl) q48 :); have q99 := (fun (q36 : ¬Tropic.Cmp q9 q14 q16 q15) => have q95 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q21 3 q15 25 rfl rfl) q36 :);
     have q97 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 3)) q95 (Tropic.Pack.spot (Nat.pow 25 13)) q96 :); (Tropic.Lin.finish q9 q21 false q16 false (Tropic.Pack.spot (Nat.pow 25 2))
     (Tropic.spot_intro q9 q21 2 q16 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 5)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 25 13)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3))
     (Tropic.Pack.spot (Nat.pow 25 13)))) (Tropic.Lin.plus _ _ _ _ _ q94 _ q97) 0 (@Tropic.checked q9 q21 _ 25 rfl rfl) q46 :) :); have q101 := (fun (q35 : ¬Tropic.Good q9 false false q19) => Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q99) q46 (Tropic.Op.minComp q9 q5 q6 q35) :); have q102 := (Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q9 q21 9 q19 25 rfl rfl) (Classical.byContradiction q101) :);
     have q103 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 9)) q102 (Tropic.Pack.spot (Nat.pow 25 0)) q67 :); have q105 := (fun (q31 : Tropic.Good q9 false false q17) => have q33 := (Tropic.Lin.ofGood _ _ false q16 true _ _
     (Tropic.spot_intro q9 q21 4 q17 25 rfl rfl) q31 :); have q34 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q16 _ q32) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))) q33 :); (Tropic.Lin.finish q9 q21 false q16 false
     (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.spot_intro q9 q21 2 q16 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4))
     (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 11)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Lin.plus _ _ _ _ _ q34 _ q103) 0 (@Tropic.checked q9 q21 _ 25 rfl rfl) q46 :) :); have q106 := (Tropic.Step.of_zero _ _ true
     (Tropic.Op.minComp q9 q2 q3 q105) :); have q107 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q9 q21 7 q18 25 rfl rfl) q106 :); have q108 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 4)) q30 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 7))) q107 :); have q109 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q101) :); have q110 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q9 q21 9 q19 25 rfl rfl) q109 :);
     have q113 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q99) q46 :); have q115 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q21 1 q10 25 rfl rfl) _ _ (Tropic.spot_intro q9 q21 2 q16 25 rfl rfl)
     (Classical.byContradiction q45) (Tropic.Step.cmp_z _ _ _ _ q43) (Tropic.Mag.rootMark q9 (Scale.v G)) :); have q118 := (fun (q112 : Tropic.Promo q9 false q15 q20) => have q114 := (Tropic.Step.cmp_link _ q14 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q112) q113 :); have q116 := (Tropic.Mag.plus _ _ _ _ q115 _ (@Tropic.Mag.plus q9 q21 _ _ (@Tropic.Mag.weak q9 q21 _ q14 q16 _ (Tropic.spot_intro q9 q21 2 q16 25 rfl rfl) q15 _
     (Tropic.spot_intro q9 q21 3 q15 25 rfl rfl) (Classical.byContradiction q99) q46 (@Tropic.Mag.twoMark q9 _)) _ (@Tropic.Mag.weak q9 q21 _ q14 q15 _ (Tropic.spot_intro q9 q21 3 q15 25 rfl rfl) q20 _
     (Tropic.spot_intro q9 q21 13 q20 25 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q112) q113 (@Tropic.Mag.twoMark q9 _))) :); have q117 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q21 13 q20 25 rfl rfl) _ _
     (Tropic.spot_intro q9 q21 1 q10 25 rfl rfl) q43 q114 _ q116 (@Tropic.checked q9 q21 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q117 :) :); have q119 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q9 q21 13 q20 25 rfl rfl) q118 :); have q126 := (fun (q123 : Tropic.Good q9 true true q15) => have q124 := (Tropic.Step.sign_zero _ _ (Tropic.Op.minY q9 q5 q6) q123 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q99) q46 q124 :) :); have q128 := (fun (q13 : ¬Tropic.Cmp q9 q14 q15 q11) => have q111 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q21 0 q11 25 rfl rfl) q13 :);
     have q120 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) q111 (Tropic.Pack.spot (Nat.pow 25 13)) q119 :); have q121 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 9))) q110 _ q120 :); have q122 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q29 _ q108) _ q121 :); (Tropic.Lin.finish q9 q21 true q15 true (Tropic.Pack.spot (Nat.pow 25 3))
     (@Tropic.spot_intro q9 _ 3 q15 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.spot
     (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0))
     (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 13)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 8)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.spot (Nat.pow 25 13))))) q122 0 (@Tropic.checked q9 q21 _ 25 rfl rfl) q126 :) :); have q129 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q128) q113 :);
     have q130 := (Tropic.Mag.plus _ _ _ _ q115 _ (@Tropic.Mag.plus q9 q21 _ _ (@Tropic.Mag.weak q9 q21 _ q14 q16 _ (Tropic.spot_intro q9 q21 2 q16 25 rfl rfl) q15 _ (Tropic.spot_intro q9 q21 3 q15 25 rfl rfl)
     (Classical.byContradiction q99) q46 (@Tropic.Mag.twoMark q9 _)) _ (@Tropic.Mag.weak q9 q21 _ q14 q15 _ (Tropic.spot_intro q9 q21 3 q15 25 rfl rfl) q11 _ (Tropic.spot_intro q9 q21 0 q11 25 rfl rfl) (Classical.byContradiction q128) q113
     (@Tropic.Mag.twoMark q9 _))) :); have q131 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 25 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 25 rfl rfl) q12 q129 _ q130 (@Tropic.checked q9 q21 _ 25 rfl rfl) :);
     (Tropic.Mag.finish _ _ q131 :)
   exact Classical.byContradiction q132)

theorem mul (hf : Global f) (hg : Global g) : Global (fun i => f i * g i) := by
  obtain ⟨r,hr⟩ := hf
  obtain ⟨s,hs⟩ := hg
  refine of_approx (hr := by (set_option backward.isDefEq.respectTransparency false in
                   let q5 := fixed ℝ
                   let q11 := Arr I q5
                   have q58 := fun (q1 : ShelfModel.Stage) => have q56 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ q2
                     (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _ (fun i => ℝ) q4 (@Transfer.tr_std q1 Type ℝ) :); have q7 := (Transfer.Prog.rep_readType _
                     (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :); have q55 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → q2 (q8.run i) → ℝ) (q10 : Rep q8.stage r q9) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type u_1)
                     (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _
                     (fun i => ℝ) q12 (@Transfer.tr_std q8.stage Type ℝ) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q54 := (fun (q15 : Reidx q8.stage) (q16 : (i : ShelfModel.Sample) → q2 (q8.run
                     (q15.run i)) → ℝ) (q17 : Rep q15.stage s q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q8.run (q15.run i)))
                     (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q8) q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _ (fun i => ℝ) q18
                     (@Transfer.tr_std q15.stage Type ℝ) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q19 :); have q48 := (fun (q21 : Obj.El q11) (q22 : Reidx q15.stage) (q23 : (i : ShelfModel.Sample) → q2
                     (q8.run (q15.run (q22.run i))) → ℝ) (q24 : Rep q22.stage q21 q23) => have q46 := (fun (q25 : Obj.El I) (q26 : Reidx q22.stage) (q27 : (i : ShelfModel.Sample) → q2 (q8.run (q15.run (q22.run (q26.run i)))))
                     (q28 : Rep q26.stage q25 q27) => have q29 := (@instMulHy._proof_1 ℝ Real.instMul (ieval r q25) (ieval s q25) :); have q30 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q15) q22) q26 :);
                     have q31 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q8.run (q15.run (q22.run (q26.run i))))) (@Transfer.Prog.models_empty q26.stage) q30 :);
                     have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _ (fun i => ℝ) q31 (@Transfer.tr_std q26.stage Type ℝ) :); have q33 := (Rep.reidx (Rep.reidx (Rep.reidx q10 q15) q22) q26 :);
                     have q34 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ r _ (fun i => q9 (q15.run (q22.run (q26.run i)))) q32 q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q25 _ q27 q34 q28 :);
                     have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q5 r q25) _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ (ieval r q25) _ (fun i => q9 (q15.run (q22.run (q26.run i))) (q27 i))
                     (@Transfer.Prog.models_empty q26.stage) q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ s _ (fun i => q16 (q22.run (q26.run i))) q32 (@Rep.reidx _ q11 _ s _
                     (@Rep.reidx _ q11 _ s q16 q17 q22) q26) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q25 _ q27 q38 q28 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q5 s q25) _ q39 :);
                     have q41 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ (ieval s q25) _ (fun i => q16 (q22.run (q26.run i)) (q27 i)) q37 q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ q21 _ (fun i =>
                     q23 (q26.run i)) q32 (@Rep.reidx _ q11 _ q21 q23 q24 q26) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q25 _ q27 q42 q28 :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _
                     (@ieval._proof_1 I q5 q21 q25) _ q43 :); (Transfer.tr_eq _ _ _ (ieval q21 q25) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q29 _ q41) q44 :) :); (Transfer.tr_all _ _ (fun i => ieval r i * ieval s i = ieval q21 i)
                     (fun i i_1 => q9 (q15.run (q22.run i)) i_1 * q16 (q22.run i) i_1 = q23 i i_1) (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q15) q22) q46 :) :); have q49 := (@Transfer.tr_ex q15.stage q11 (fun i => q2 (q8.run
                     (q15.run i)) → ℝ) (fun g => ∀ (i : Obj.El I), ieval r i * ieval s i = ieval g i) (fun i g => ∀ (i_1 : q2 (q8.run (q15.run i))), q9 (q15.run i) i_1 * q16 i i_1 = g i_1) q20 q48 :); have q52 := (fun
                     (q50 : ShelfModel.Sample) => @AutoInt.solve (q2 (q8.run (q15.run q50))) ℝ (fun i => q9 (q15.run q50) i * q16 q50 i) :); (Transfer.doneBase q15.stage _ (Transfer.finish _ _ q49 q52) :) :);
                     (Transfer.discharge _ _ q11 _ _ q14 q54 :) :); (Transfer.discharge _ _ q11 _ _ q7 q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q56 :)
                   exact AutoInt.of_spec (Transfer.doneClose _ _ q58))) (fun i => r i * s i) (fun i => ?_)
  rw [Scale.R.val_mul]
  exact (hr i).mul (hs i) (by (set_option backward.isDefEq.respectTransparency false in
                               let q2 := ieval r i
                               have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                               let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                               let q5 := Tropic.Step.one q4
                               have q6 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q5 (q2 - Scale.R.val (f i))) (@Iff.refl _) (hr i)
                               let q8 := Tropic.Step.two q4
                               have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q2 - Scale.R.val (f i)) fun h => Scale.R.val (f i)) }) 2
                                 (q2 - Scale.R.val (f i)) 7 rfl rfl
                               have q10 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q2 - Scale.R.val (f i)) fun h => Scale.R.val (f i)) }) 3
                                 (Scale.R.val (f i)) 7 rfl rfl
                               have q11 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q2 - Scale.R.val (f i)) fun h => Scale.R.val
                                 (f i)) }) 1 q2 7 rfl rfl
                               have q12 := Tropic.Lin.radd _ _ _ _ q9 _ _ q10 _ _ q11 (Tropic.Op.subRow q4 q2 (Scale.R.val (f i)))
                               have q13 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzNeg _ _ _ q12)
                               have q22 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q2 - Scale.R.val (f i)) fun h => Scale.R.val
                                 (f i)) }) 0 q5 7 rfl rfl
                               have q25 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q2 - Scale.R.val (f i)) fun h => Scale.R.val (f i)) })
                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                               have q27 := fun (q1 : ¬Grow (Scale.v G) q2 1) => have q17 := (fun (q14 : Tropic.Cmp q4 q8 q2 (Scale.R.val (f i))) => have q15 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 _ _ _ _ _ q10 q5 _
                                 (@Tropic.spot_intro q4 _ 0 q5 7 rfl rfl) (@Scale.R.mod G _) (@Tropic.Step.cmp_link q4 q8 q2 _ q14 (@Tropic.Step.cmp_z q4 _ q2 q5 q1)) (@Tropic.Mag.rootMark q4 _)) _
                                 (@Tropic.Mag.weak q4 _ _ q8 q2 _ q11 _ _ q10 q14 (@Tropic.Step.cmp_z q4 _ q2 q5 q1) (@Tropic.Mag.twoMark q4 _)) :); have q16 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                 (@Tropic.spot_intro q4 _ 0 q5 7 rfl rfl) _ _ q11 q1 (Tropic.Step.cmp_z _ _ _ _ q6) _ q15 (@Tropic.checked q4 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q16 :) :); have q20 := (fun (q7 : ¬Tropic.Cmp q4 q8 q2
                                 (q2 - Scale.R.val (f i))) => have q18 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q10 q17) (Tropic.Pack.spot (Nat.pow 7 2))
                                 (Tropic.Lin.ofSmall _ _ false _ false _ _ q9 q7) :); (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro q4 _ 1 q2 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q13 _ q18) 0 (@Tropic.checked q4 _ _ 7 rfl rfl)
                                 (Tropic.Step.cmp_z q4 (Scale.v G) q2 q5 q1) :) :); have q21 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q20) (Tropic.Step.cmp_z q4 (Scale.v G) q2 q5 q1) :); have q23 := (Tropic.Mag.strong _ _
                                 (Scale.v G) _ _ _ q9 _ _ q22 q6 q21 :); have q24 := (Tropic.Mag.plus _ _ _ _ q23 _ (@Tropic.Mag.weak q4 _ _ q8 q2 _ q11 _ _ q9 (Classical.byContradiction q20) (Tropic.Step.cmp_z q4 (Scale.v G) q2 q5 q1)
                                 (@Tropic.Mag.twoMark q4 _)) :); have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _ q11 q1 (Tropic.Step.cmp_z _ _ _ _ q6) _ q24 q25 :); (Tropic.Mag.finish _ _ q26 :)
                               exact Classical.byContradiction q27)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                          let q2 := ieval s i
                                                                          have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                          let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                          let q5 := Tropic.Step.one q4
                                                                          have q6 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q5 (q2 - Scale.R.val (g i))) (@Iff.refl _) (hs i)
                                                                          let q8 := Tropic.Step.two q4
                                                                          have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q2 - Scale.R.val (g i))
                                                                            fun h => Scale.R.val (g i)) }) 2 (q2 - Scale.R.val (g i)) 7 rfl rfl
                                                                          have q10 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q2 - Scale.R.val
                                                                            (g i)) fun h => Scale.R.val (g i)) }) 3 (Scale.R.val (g i)) 7 rfl rfl
                                                                          have q11 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q2 - Scale.R.val
                                                                            (g i)) fun h => Scale.R.val (g i)) }) 1 q2 7 rfl rfl
                                                                          have q12 := Tropic.Lin.radd _ _ _ _ q9 _ _ q10 _ _ q11 (Tropic.Op.subRow q4 q2 (Scale.R.val (g i)))
                                                                          have q13 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzNeg _ _ _ q12)
                                                                          have q22 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q2 - Scale.R.val
                                                                            (g i)) fun h => Scale.R.val (g i)) }) 0 q5 7 rfl rfl
                                                                          have q25 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q2 - Scale.R.val (g i))
                                                                            fun h => Scale.R.val (g i)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))
                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                            (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                                                          have q27 := fun (q1 : ¬Grow (Scale.v G) q2 1) => have q17 := (fun (q14 : Tropic.Cmp q4 q8 q2 (Scale.R.val (g i))) => have q15 := (Tropic.Mag.plus _ _ _ _
                                                                            (@Tropic.Mag.weak q4 _ _ _ _ _ q10 q5 _ (@Tropic.spot_intro q4 _ 0 q5 7 rfl rfl) (@Scale.R.mod G _) (@Tropic.Step.cmp_link q4 q8 q2 _ q14
                                                                            (@Tropic.Step.cmp_z q4 _ q2 q5 q1)) (@Tropic.Mag.rootMark q4 _)) _ (@Tropic.Mag.weak q4 _ _ q8 q2 _ q11 _ _ q10 q14 (@Tropic.Step.cmp_z q4 _ q2 q5 q1)
                                                                            (@Tropic.Mag.twoMark q4 _)) :); have q16 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 q5 7 rfl rfl) _ _ q11 q1
                                                                            (Tropic.Step.cmp_z _ _ _ _ q6) _ q15 (@Tropic.checked q4 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q16 :) :); have q20 := (fun (q7 : ¬Tropic.Cmp q4 q8 q2
                                                                            (q2 - Scale.R.val (g i))) => have q18 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q10 q17)
                                                                            (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q9 q7) :); (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro q4 _ 1 q2 7 rfl rfl) _
                                                                            (Tropic.Lin.plus _ _ _ _ _ q13 _ q18) 0 (@Tropic.checked q4 _ _ 7 rfl rfl) (Tropic.Step.cmp_z q4 (Scale.v G) q2 q5 q1) :) :);
                                                                            have q21 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q20) (Tropic.Step.cmp_z q4 (Scale.v G) q2 q5 q1) :); have q23 := (Tropic.Mag.strong _ _
                                                                            (Scale.v G) _ _ _ q9 _ _ q22 q6 q21 :); have q24 := (Tropic.Mag.plus _ _ _ _ q23 _ (@Tropic.Mag.weak q4 _ _ q8 q2 _ q11 _ _ q9 (Classical.byContradiction q20)
                                                                            (Tropic.Step.cmp_z q4 (Scale.v G) q2 q5 q1) (@Tropic.Mag.twoMark q4 _)) :); have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _ q11 q1
                                                                            (Tropic.Step.cmp_z _ _ _ _ q6) _ q24 q25 :); (Tropic.Mag.finish _ _ q26 :)
                                                                          exact Classical.byContradiction q27))

theorem neg (hf : Global f) : Global (fun i => -f i) :=
  ((const 0).sub hf).congr fun _ => zero_sub _

theorem abs (hf : Global f) : Global (fun i => |f i|) :=
  hf.max hf.neg

theorem pow (hf : Global f) (n : ℕ) : Global (fun i => f i ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact const _
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

theorem div_const (hf : Global f) (x : G.R) : Global (fun i => f i / x) := by
  simp only [div_eq_mul_inv]
  exact hf.mul (const _)

/-- Write as residue of a moderate internal family. -/
theorem lift (hf : Global f) :
    ∃ r : I ⟶ᵢ ℝˢ, (∀ i, G.Mod (r i)) ∧ f = fun i => G.res (r i) :=
  let ⟨r,h⟩ := hf
  ⟨r,(fun i => by (set_option backward.isDefEq.respectTransparency false in
                   let q2 := ieval r i
                   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                   let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                   let q5 := Tropic.Step.one q4
                   have q6 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q5 (q2 - Scale.R.val (f i))) (@Iff.refl _) (h i)
                   let q8 := Tropic.Step.two q4
                   have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q2 - Scale.R.val (f i)) fun h => Scale.R.val (f i)) }) 2 (q2 - Scale.R.val
                     (f i)) 7 rfl rfl
                   have q10 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q2 - Scale.R.val (f i)) fun h => Scale.R.val (f i)) }) 3 (Scale.R.val
                     (f i)) 7 rfl rfl
                   have q11 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q2 - Scale.R.val (f i)) fun h => Scale.R.val (f i)) }) 1 q2 7 rfl rfl
                   have q12 := Tropic.Lin.radd _ _ _ _ q9 _ _ q10 _ _ q11 (Tropic.Op.subRow q4 q2 (Scale.R.val (f i)))
                   have q13 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzNeg _ _ _ q12)
                   have q22 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q2 - Scale.R.val (f i)) fun h => Scale.R.val (f i)) }) 0 q5 7 rfl rfl
                   have q25 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q2 - Scale.R.val (f i)) fun h => Scale.R.val (f i)) }) (Tropic.Pack.plus
                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                     (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                   have q27 := fun (q1 : ¬Scale.Mod G q2) => have q17 := (fun (q14 : Tropic.Cmp q4 q8 q2 (Scale.R.val (f i))) => have q15 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 _ _ _ _ _ q10 q5 _
                     (@Tropic.spot_intro q4 _ 0 q5 7 rfl rfl) (@Scale.R.mod G _) (@Tropic.Step.cmp_link q4 q8 q2 _ q14 (@Tropic.Step.cmp_z q4 _ q2 q5 q1)) (@Tropic.Mag.rootMark q4 _)) _ (@Tropic.Mag.weak q4 _ _ q8 q2 _ q11 _ _ q10 q14
                     (@Tropic.Step.cmp_z q4 _ q2 q5 q1) (@Tropic.Mag.twoMark q4 _)) :); have q16 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 q5 7 rfl rfl) _ _ q11 q1 (Tropic.Step.cmp_z _ _ _ _ q6) _ q15
                     (@Tropic.checked q4 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q16 :) :); have q20 := (fun (q7 : ¬Tropic.Cmp q4 q8 q2 (q2 - Scale.R.val (f i))) => have q18 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 3))
                     (Tropic.Lin.ofSmall _ _ false _ false _ _ q10 q17) (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q9 q7) :); (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro q4 _ 1 q2 7 rfl rfl) _
                     (Tropic.Lin.plus _ _ _ _ _ q13 _ q18) 0 (@Tropic.checked q4 _ _ 7 rfl rfl) (Tropic.Step.cmp_z q4 (Scale.v G) q2 q5 q1) :) :); have q21 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q20)
                     (Tropic.Step.cmp_z q4 (Scale.v G) q2 q5 q1) :); have q23 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ q9 _ _ q22 q6 q21 :); have q24 := (Tropic.Mag.plus _ _ _ _ q23 _ (@Tropic.Mag.weak q4 _ _ q8 q2 _ q11 _ _ q9
                     (Classical.byContradiction q20) (Tropic.Step.cmp_z q4 (Scale.v G) q2 q5 q1) (@Tropic.Mag.twoMark q4 _)) :); have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _ q11 q1 (Tropic.Step.cmp_z _ _ _ _ q6) _ q24 q25 :);
                     (Tropic.Mag.finish _ _ q26 :)
                   exact Classical.byContradiction q27)),funext fun i => (Scale.res_eq (h i)).symm⟩

set_option maxHeartbeats 4000000 in
theorem sqrt (hf : Global f) : Global (fun i => (f i).sqrt) := by
  obtain ⟨r,h,rfl⟩ := hf.lift
  have m (i : I) : G.Mod (hsqrt (r i)) := by (set_option backward.isDefEq.respectTransparency false in
                                              let q2 := ieval r i
                                              let q3 := hsqrt q2
                                              let q4 := q3 ^ 2
                                              have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                              let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                              let q7 := Tropic.Step.zero q6
                                              let q8 := Tropic.Step.one q6
                                              let q9 : (Tropic.Basis q6) := { base := 13, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Op.sub q6 (Max.max q2 0) q7) fun h => q7) (Tropic.fork q6 2 (fun h =>
                                                                                Max.max q2 0) fun h => Tropic.Op.sub q6 q4 (Max.max q2 0))) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q4) fun h => Tropic.Op.sub q6 (Max.max q2 0) q2)
                                                (Tropic.fork q6 6 (fun h => q2) (Tropic.fork q6 7 (fun h => q8) fun h => q3))) }
                                              have q10 := Tropic.spot_intro q6 q9 0 (Tropic.Op.sub q6 (Max.max q2 0) q7) 13 rfl rfl
                                              have q11 := Tropic.spot_intro q6 q9 2 (Max.max q2 0) 13 rfl rfl
                                              have q12 := Tropic.Lin.radd _ _ _ _ q10 _ _ (Tropic.spot_intro q6 q9 1 q7 13 rfl rfl) _ _ q11 (Tropic.Op.subRow q6 (Max.max q2 0) q7)
                                              have q13 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q6 q9 3 _ 13 rfl rfl) _ _ q11 _ _ (Tropic.spot_intro q6 q9 4 q4 13 rfl rfl) (Tropic.Op.subRow q6 q4 (Max.max q2 0))
                                              have q14 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q12 _ q13)
                                              have q15 := Tropic.Step.of_zero _ _ true (@Eq.refl (Obj.El (fixed ℝ)) q7)
                                              have q16 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ (Tropic.spot_intro q6 q9 1 q7 13 rfl rfl) q15
                                              have q17 := Tropic.Lin.plus _ _ _ _ _ q14 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))) q16
                                              let q19 := Tropic.Step.two q6
                                              have q20 := Tropic.Lin.ofZero _ _ true q4 _ (@Tropic.Lin.rzPlus q6 q9 _ (@Tropic.Lin.radd q6 q9 _ _ (@Tropic.spot_intro q6 q9 5 _ 13 rfl rfl) q2 _
                                                (@Tropic.spot_intro q6 q9 6 q2 13 rfl rfl) _ _ q11 (@Tropic.Op.subRow q6 _ q2)) _ q13)
                                              have q24 := fun (q22 : Tropic.Good q6 false false q8) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q22)
                                              have q38 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q4 _) (@And.right _ _ (@trop_hsqrt q2)))
                                              have q39 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ (@Tropic.spot_intro q6 q9 3 _ 13 rfl rfl) q38
                                              have q51 := fun (q1 : ¬Scale.Mod G q3) => have q27 := (fun (q25 : Tropic.Good q6 false false q4) => Tropic.Step.cmp_z q6 (Scale.v G) q3 q8 q1 (@Iff.mp _ _
                                                (@Tropic.Step.pow_zero_link q6 q3 q4 1 rfl) q25) :); have q30 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ (@Tropic.Mag.negUnit q6 q9 _ (@Tropic.Mag.ofPow q6 q9 q3 _
                                                (Tropic.spot_intro q6 q9 8 q3 13 rfl rfl) q4 _ (Tropic.spot_intro q6 q9 4 q4 13 rfl rfl) 2 rfl (@Tropic.Step.cmp_z q6 _ q3 q8 q1))) :); have q35 := (fun (q21 : Tropic.Promo q6 true q4 q2) =>
                                                have q28 := (Tropic.Step.cmp_link _ q19 _ _ (Tropic.Step.promo_cmp _ _ _ _ q21) q27 :); have q29 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q9 6 q2 13 rfl rfl) _ _
                                                (Tropic.spot_intro q6 q9 7 q8 13 rfl rfl) (h i) q28 (Tropic.Mag.rootMark q6 (Scale.v G)) :); have q31 := (Tropic.Mag.weak _ _ _ q19 _ _ (Tropic.spot_intro q6 q9 4 q4 13 rfl rfl) _ _
                                                (Tropic.spot_intro q6 q9 6 q2 13 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q21) q27 (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q32 := (Tropic.Mag.plus _ _ _ _ q29 _
                                                (Tropic.Mag.plus _ _ _ _ q30 _ q31) :); have q33 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q9 _ _ (@Tropic.Mag.ofUnit q6 q9 _ _ (@Tropic.Mag.ofOne q6 q9 _
                                                (Tropic.spot_intro q6 q9 7 q8 13 rfl rfl))) _ (@Tropic.Mag.strong q6 q9 _ _ q8 _ (Tropic.spot_intro q6 q9 7 q8 13 rfl rfl) q3 _ (Tropic.spot_intro q6 q9 8 q3 13 rfl rfl) q1 q24)) _ q32 :);
                                                have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q9 7 q8 13 rfl rfl) _ _ (Tropic.spot_intro q6 q9 8 q3 13 rfl rfl) q1 q24 _ q33 (@Tropic.checked q6 q9 _ 13 rfl rfl) :);
                                                (Tropic.Mag.finish _ _ q34 :) :); have q36 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q9 6 q2 13 rfl rfl) q35 :); have q37 := (Tropic.Lin.plus _ _ _ _ _ q20 (Tropic.Pack.swap
                                                (Tropic.Pack.spot (Nat.pow 13 6))) q36 :); have q44 := (fun (q42 : Tropic.Good q6 true true q4) => Tropic.Step.cmp_z q6 (Scale.v G) q3 q8 q1 (@Iff.mp _ _
                                                (@Tropic.Step.pow_zero_link q6 q3 q4 1 rfl) (@Tropic.Step.sign_zero q6 q4 (@Tropic.Step.pow_even q6 q3 q4 1 rfl) q42)) :); have q46 := (fun (q18 : ¬Tropic.Cmp q6 q19 q4 (Tropic.Op.sub q6
                                                (Max.max q2 0) q2)) => have q40 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q6 q9 5 _ 13 rfl rfl) q18 :); have q41 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                (Tropic.Pack.spot (Nat.pow 13 5))) q40 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) q39 :); (Tropic.Lin.finish q6 q9 true q4 true (Tropic.Pack.spot (Nat.pow 13 4))
                                                (Tropic.spot_intro q6 q9 4 q4 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot
                                                (Nat.pow 13 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 2)))
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))) (Tropic.Lin.plus _ _ _ _ _ q37 _ q41) 0 (@Tropic.checked q6 q9 _ 13 rfl rfl) q44 :) :); have q47 := (Tropic.Step.cmp_link _ _ _ _
                                                (Classical.byContradiction q46) q27 :); have q48 := (Tropic.Step.of_zero _ (Tropic.Op.sub q6 (Max.max q2 0) q7) true (Tropic.Op.maxComp q6 q2 q7 q47) :); have q49 := (Tropic.Lin.plus _ _ _ _
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q10 q48) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) q39 :);
                                                (Tropic.Lin.finish q6 q9 true q4 true (Tropic.Pack.spot (Nat.pow 13 4)) (@Tropic.spot_intro _ _ 4 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))
                                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))) (Tropic.Lin.plus _ _ _ _ _ q17 _ q49) 0
                                                   (@Tropic.checked q6 q9 _ 13 rfl rfl) q44 :)
                                              exact Classical.byContradiction q51)
  exact (res (hr := by (set_option backward.isDefEq.respectTransparency false in
             let q10 := Arr I (fixed ℝ)
             have q44 := fun (q1 : ShelfModel.Stage) => have q42 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ q2
               (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q4 (@Transfer.tr_std q1 Type ℝ) :); have q6 := (Transfer.Prog.rep_readType _
               (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q41 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → ℝ) (q9 : Rep q7.stage r q8) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type u_1)
               (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _
               (fun i => ℝ) q11 (@Transfer.tr_std q7.stage Type ℝ) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q12 :); have q35 := (fun (q14 : Obj.El q10) (q15 : Reidx q7.stage)
               (q16 : (i : ShelfModel.Sample) → q2 (q7.run (q15.run i)) → ℝ) (q17 : Rep q15.stage q14 q16) => have q33 := (fun (q18 : Obj.El I) (q19 : Reidx q15.stage) (q20 : (i : ShelfModel.Sample) → q2 (q7.run (q15.run (q19.run i))))
               (q21 : Rep q19.stage q18 q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q7.run (q15.run (q19.run i)))) (@Transfer.Prog.models_empty q19.stage)
               (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q15) q19) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q22 (@Transfer.tr_std q19.stage Type ℝ) :);
               have q24 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q10 _ r _ (fun i => q8 (q15.run (q19.run i))) q23 (Rep.reidx (Rep.reidx q9 q15) q19) :); have q25 := (Transfer.Prog.models_push _ (fun ρ =>
               ρ.1.1.2) I _ q18 _ q20 q24 q21 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed ℝ) r q18) _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (ieval r q18) _ (fun i => q8
               (q15.run (q19.run i)) (q20 i)) (@Transfer.Prog.models_empty q19.stage) q26 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (hsqrt._proof_1 (ieval r q18)) _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ =>
               ρ.1.2 → ρ.2) q10 _ q14 _ (fun i => q16 (q19.run i)) q23 (Rep.reidx q17 q19) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q18 _ q20 q29 q21 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _
               (@ieval._proof_1 I (fixed ℝ) q14 q18) _ q30 :); (Transfer.tr_eq _ _ (hsqrt (ieval r q18)) (ieval q14 q18) _ _ q28 q31 :) :); (Transfer.tr_all _ _ (fun i => hsqrt (ieval r i) = ieval q14 i) (fun i i_1 => √(q8
               (q15.run i) i_1) = q16 i i_1) (Rep.reidx (Rep.reidx q3 q7) q15) q33 :) :); have q36 := (@Transfer.tr_ex q7.stage q10 (fun i => q2 (q7.run i) → ℝ) (fun g => ∀ (i : Obj.El I), hsqrt (ieval r i) = ieval g i) (fun i g =>
               ∀ (i_1 : q2 (q7.run i)), √(q8 i i_1) = g i_1) q13 q35 :); have q39 := (fun (q37 : ShelfModel.Sample) => @AutoInt.solve (q2 (q7.run q37)) ℝ (fun i => √(q8 q37 i)) :); (Transfer.doneBase q7.stage _
               (Transfer.finish _ _ q36 q39) :) :); (Transfer.discharge _ _ q10 _ _ q6 q41 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q42 :)
             exact AutoInt.of_spec (Transfer.doneClose _ _ q44))) m).congr fun i => Scale.res_sqrt (h i)

set_option maxHeartbeats 4000000 in
theorem inv (hf : Global f) (hne : ∀ i, f i ≠ 0) : Global (fun i => (f i)⁻¹) := by
  obtain ⟨r,h,rfl⟩ := hf.lift
  have n (i : I) : ¬ G.Tiny (r i) :=
    fun t => hne i (Scale.res_eq (by rw [Scale.R.val_zero]; (set_option backward.isDefEq.respectTransparency false in
                                                             have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                             let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                             let q5 := ieval r i - 0
                                                             have q6 := Tropic.Op.subRow q4 (ieval r i) (Tropic.Step.zero q4)
                                                             have q7 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => ieval r i) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => q5) fun h =>
                                                               Tropic.Step.zero q4) }) 2 q5 7 rfl rfl
                                                             have q8 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => ieval r i) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => q5) fun h =>
                                                               Tropic.Step.zero q4) }) 3 (Tropic.Step.zero q4) 7 rfl rfl
                                                             have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => ieval r i) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => q5) fun h =>
                                                               Tropic.Step.zero q4) }) 0 (ieval r i) 7 rfl rfl
                                                             have q10 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q7 _ _ q8 _ _ q9 q6)
                                                             have q15 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) (Tropic.Step.one q4) (ieval r i)) (Iff.refl (¬Grow (Scale.v G) 1 (ieval r i))) t
                                                             have q20 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => ieval r i) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => q5) fun h =>
                                                               Tropic.Step.zero q4) }) 1 (Tropic.Step.one q4) 7 rfl rfl
                                                             have q22 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => ieval r i) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => q5) fun h =>
                                                               Tropic.Step.zero q4) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus
                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap
                                                               (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
                                                             have q24 := fun (q1 : ¬AlmostEq (Scale.v G) (ieval r i) 0) => have q14 := (fun (q13 : ¬Tropic.Cmp q4 (Scale.v G) (Tropic.Step.one q4) q5) => q1 (@Iff.mpr _ _
                                                               (@Iff.refl _) q13) :); have q16 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q14) (Tropic.Step.cmp_z _ _ _ _ q15) :); have q18 := (fun (q2 : ¬Tropic.Cmp q4
                                                               (Tropic.Step.two q4) q5 (ieval r i)) => have q11 := (Tropic.Lin.plus q4
                                                               ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => ieval r i) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => q5) fun h =>
                                                               Tropic.Step.zero q4) }) false q5 (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Lin.ofGood _ _ false q5 false _ _ q8 rfl) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))
                                                               (Tropic.Lin.ofSmall _ _ false _ true _ _ q9 q2) :); have q12 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q5 _ q10) _ q11 :); (Tropic.Lin.finish _ _ _ _ true _
                                                               (@Tropic.spot_intro q4 _ 2 q5 7 rfl rfl) _ q12 0 (@Tropic.checked q4 _ _ 7 rfl rfl) q16 :) :); have q19 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q18) q16 :);
                                                               have q21 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 _ _ _ _ _ q20 q5 _ q7 (Classical.byContradiction q14) (Tropic.Step.cmp_z _ _ _ _ q15) (@Tropic.Mag.rootMark q4 _)) _
                                                               (@Tropic.Mag.weak q4 _ _ _ q5 _ q7 _ _ q9 (Classical.byContradiction q18) q16 (@Tropic.Mag.twoMark q4 _)) :);
                                                               have q23 := (Tropic.Mag.forceOut _ _ _ _ _ _ q9 _ _ q20 q15 q19 _ q21 q22 :); (Tropic.Mag.finish _ _ q23 :)
                                                             exact Classical.byContradiction q24)))
  have m (i : I) : G.Mod (r i)⁻¹ := by (set_option backward.isDefEq.respectTransparency false in
                                        let q2 := ieval r i
                                        have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                        let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                        let q6 := Tropic.Step.one q5
                                        have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                        have q9 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2⁻¹) fun h => q2) }) 0 q6 9 rfl rfl
                                        have q10 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.ofOne _ _ _ q9)
                                        have q12 := Tropic.Step.inv_good q5 q2 (q2⁻¹) rfl false false
                                        have q15 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2⁻¹) fun h => q2) }) 2 q2 9 rfl rfl
                                        have q16 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2⁻¹) fun h => q2) }) 1 (q2⁻¹) 9 rfl rfl
                                        have q21 := fun (q19 : ¬Tropic.Cmp q5 (Scale.v G) q6 q2) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 q2) (Iff.refl (¬Scale.Tiny G q2)) (n i) (@Iff.mpr _ _ (@Iff.refl _) q19)
                                        have q22 := Tropic.Mag.weak _ _ _ _ _ _ q9 _ _ q15 (Classical.byContradiction q21) q8 (Tropic.Mag.rootMark q5 (Scale.v G))
                                        have q24 := Tropic.checked q5 ({ base := 9, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2⁻¹) fun h => q2) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1))
                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9 0)) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot
                                          (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))))) 9 rfl rfl
                                        have q26 := fun (q1 : ¬Scale.Mod G q2⁻¹) => have q14 := (fun (q11 : Tropic.Good q5 false false q2) => Tropic.Step.cmp_z q5 (Scale.v G) (q2⁻¹) q6 q1 (Iff.mpr q12 q11) :);
                                          have q17 := (Tropic.Mag.ofInv _ _ _ _ q15 _ _ q16 (@Eq.refl (Obj.El (fixed ℝ)) (q2⁻¹)) q14 :); have q18 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q17) :);
                                          have q23 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q10 2) _ (Tropic.Mag.plus _ _ _ _ q18 _ q22) :); have q25 := (Tropic.Mag.forceOut _ _ _ _ _ _ q9 _ _ q16 q1 q8 _ q23 q24 :);
                                          (Tropic.Mag.finish _ _ q25 :)
                                        exact Classical.byContradiction q26)
  exact (res (hr := by (set_option backward.isDefEq.respectTransparency false in
             let q10 := Arr I (fixed ℝ)
             have q43 := fun (q1 : ShelfModel.Stage) => have q41 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ q2
               (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q4 (@Transfer.tr_std q1 Type ℝ) :); have q6 := (Transfer.Prog.rep_readType _
               (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q40 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → ℝ) (q9 : Rep q7.stage r q8) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type u_1)
               (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _
               (fun i => ℝ) q11 (@Transfer.tr_std q7.stage Type ℝ) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q12 :); have q34 := (fun (q14 : Obj.El q10) (q15 : Reidx q7.stage)
               (q16 : (i : ShelfModel.Sample) → q2 (q7.run (q15.run i)) → ℝ) (q17 : Rep q15.stage q14 q16) => have q32 := (fun (q18 : Obj.El I) (q19 : Reidx q15.stage) (q20 : (i : ShelfModel.Sample) → q2 (q7.run (q15.run (q19.run i))))
               (q21 : Rep q19.stage q18 q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q7.run (q15.run (q19.run i)))) (@Transfer.Prog.models_empty q19.stage)
               (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q15) q19) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q22 (@Transfer.tr_std q19.stage Type ℝ) :);
               have q24 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q10 _ r _ (fun i => q8 (q15.run (q19.run i))) q23 (Rep.reidx (Rep.reidx q9 q15) q19) :); have q25 := (Transfer.Prog.models_push _ (fun ρ =>
               ρ.1.1.2) I _ q18 _ q20 q24 q21 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed ℝ) r q18) _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (ieval r q18) _ (fun i => q8
               (q15.run (q19.run i)) (q20 i)) (@Transfer.Prog.models_empty q19.stage) q26 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@instInvHy._proof_1 ℝ Real.instInv (ieval r q18)) _ q27 :);
               have q29 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q10 _ q14 _ (fun i => q16 (q19.run i)) q23 (Rep.reidx q17 q19) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q18 _ q20 q29 q21 :);
               have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed ℝ) q14 q18) _ q30 :); (Transfer.tr_eq _ _ _ (ieval q14 q18) _ _ q28 q31 :) :); (Transfer.tr_all _ _ (fun i => (ieval r i)⁻¹ = ieval q14 i) (fun i i_1 =>
               (q8 (q15.run i) i_1)⁻¹ = q16 i i_1) (Rep.reidx (Rep.reidx q3 q7) q15) q32 :) :); have q35 := (@Transfer.tr_ex q7.stage q10 (fun i => q2 (q7.run i) → ℝ) (fun g => ∀ (i : Obj.El I), (ieval r i)⁻¹ = ieval g i) (fun i g =>
               ∀ (i_1 : q2 (q7.run i)), (q8 i i_1)⁻¹ = g i_1) q13 q34 :); have q38 := (fun (q36 : ShelfModel.Sample) => @AutoInt.solve (q2 (q7.run q36)) ℝ (fun i => (q8 q36 i)⁻¹) :); (Transfer.doneBase q7.stage _
               (Transfer.finish _ _ q35 q38) :) :); (Transfer.discharge _ _ q10 _ _ q6 q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q41 :)
             exact AutoInt.of_spec (Transfer.doneClose _ _ q43))) m).congr fun i => Scale.res_inv (h i) (n i)

theorem div (hf : Global f) (hg : Global g) (hne : ∀ i, g i ≠ 0) :
    Global (fun i => f i / g i) := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv hne)

set_option maxHeartbeats 4000000 in
/-- Choose nonnegative representatives. -/
theorem lift_nonneg (hf : Global f) (nn : ∀ i, 0 ≤ f i) :
    ∃ r : I ⟶ᵢ ℝˢ, (∀ i, 0 ≤ r i) ∧ (∀ i, r i =ₐ[G.v] (f i).val) := by
  obtain ⟨s,h⟩ := hf
  obtain ⟨r,e⟩ : IsInternal (fun i => Max.max 0 (s i)) := by (set_option backward.isDefEq.respectTransparency false in
                                                              let q10 := Arr I (fixed ℝ)
                                                              have q45 := fun (q1 : ShelfModel.Stage) => have q43 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type u_1)
                                                                (GermKit.U.standard (Type u_1)) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _
                                                                (fun i => ℝ) q4 (@Transfer.tr_std q1 Type ℝ) :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q42 := (fun (q7 : Reidx q1)
                                                                (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → ℝ) (q9 : Rep q7.stage s q8) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
                                                                (Type u_1)) _ I _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q11 (@Transfer.tr_std q7.stage Type ℝ) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q12 :);
                                                                have q36 := (fun (q14 : Obj.El q10) (q15 : Reidx q7.stage) (q16 : (i : ShelfModel.Sample) → q2 (q7.run (q15.run i)) → ℝ) (q17 : Rep q15.stage q14 q16) => have q34 := (fun
                                                                (q18 : Obj.El I) (q19 : Reidx q15.stage) (q20 : (i : ShelfModel.Sample) → q2 (q7.run (q15.run (q19.run i)))) (q21 : Rep q19.stage q18 q20) =>
                                                                have q22 := (@instMaxHy._proof_1 ℝ Real.instMax 0 (ieval s q18) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0)
                                                                (@Transfer.Prog.models_empty q19.stage) (@Transfer.tr_std q19.stage ℝ 0) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _
                                                                (fun i => q2 (q7.run (q15.run (q19.run i)))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q15) q19) :);
                                                                have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q24 (@Transfer.tr_std q19.stage Type ℝ) :);
                                                                have q26 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q10 _ s _ (fun i => q8 (q15.run (q19.run i))) q25 (Rep.reidx (Rep.reidx q9 q15) q19) :);
                                                                have q27 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q18 _ q20 q26 q21 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I
                                                                (fixed ℝ) s q18) _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (ieval s q18) _ (fun i => q8 (q15.run (q19.run i)) (q20 i)) q23 q28 :);
                                                                have q30 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q10 _ q14 _ (fun i => q16 (q19.run i)) q25 (Rep.reidx q17 q19) :); have q31 := (Transfer.Prog.models_push _
                                                                (fun ρ => ρ.1.1.2) I _ q18 _ q20 q30 q21 :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed ℝ) q14 q18) _ q31 :); (Transfer.tr_eq _ _ _
                                                                (ieval q14 q18) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q22 _ q29) q32 :) :); (Transfer.tr_all _ _ (fun i => Max.max 0 (ieval s i) = ieval q14 i) (fun i i_1 => Max.max 0 (q8
                                                                (q15.run i) i_1) = q16 i i_1) (Rep.reidx (Rep.reidx q3 q7) q15) q34 :) :); have q37 := (@Transfer.tr_ex q7.stage q10 (fun i => q2 (q7.run i) → ℝ) (fun g =>
                                                                ∀ (i : Obj.El I), Max.max 0 (ieval s i) = ieval g i) (fun i g => ∀ (i_1 : q2 (q7.run i)), Max.max 0 (q8 i i_1) = g i_1) q13 q36 :); have q40 := (fun
                                                                (q38 : ShelfModel.Sample) => @AutoInt.solve (q2 (q7.run q38)) ℝ (fun i => Max.max 0 (q8 q38 i)) :); (Transfer.doneBase q7.stage _ (Transfer.finish _ _ q37 q40) :) :);
                                                                (Transfer.discharge _ _ q10 _ _ q6 q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q43 :)
                                                              exact AutoInt.of_spec (Transfer.doneClose _ _ q45))
  refine ⟨r,?_⟩
  rw [← e]
  refine ⟨(fun _ => le_max_left ..),fun i => ?_⟩
  have : (0 : ℝˢ) ≤ (f i).val := nn i
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := ieval s i
   let q3 := Max.max 0 q2
   let q4 := Scale.R.val (f i)
   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
   let q8 := Tropic.Step.two q7
   let q9 := q3 - q4
   let q10 := q2 - q4
   let q11 := Tropic.Step.one q7
   have q12 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q11 q10) (@Iff.refl _) (h i)
   let q16 := Tropic.Step.zero q7
   let q17 := Tropic.Op.sub q7 q3 q16
   let q18 := Tropic.Op.sub q7 q3 q2
   let q19 : (Tropic.Basis q7) := { base := 15, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q10) fun h => q9) (Tropic.fork q7 2 (fun h => q4) fun h => q11)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q17)
     fun h => q16) (Tropic.fork q7 6 (fun h => q3) (Tropic.fork q7 7 (fun h => q18) fun h => q2))) }
   have q22 := Tropic.checked q7 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))) 15 rfl rfl
   have q26 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q19 4 q17 15 rfl rfl) _ _ (Tropic.spot_intro q7 q19 5 q16 15 rfl rfl) _ _ (Tropic.spot_intro q7 q19 6 q3 15 rfl rfl) (Tropic.Op.subRow q7 q3 q16)
   have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q19 _ (@Tropic.Lin.radd q7 q19 q18 _ (Tropic.spot_intro q7 q19 7 q18 15 rfl rfl) q2 _ (@Tropic.spot_intro q7 q19 8 q2 15 rfl rfl) q3 _ (Tropic.spot_intro q7 q19 6 q3 15 rfl rfl)
     (@Tropic.Op.subRow q7 q3 q2))) _ (@Tropic.Lin.rzNeg q7 q19 _ (@Tropic.Lin.radd q7 q19 q10 _ (Tropic.spot_intro q7 q19 0 q10 15 rfl rfl) q4 _ (@Tropic.spot_intro q7 q19 2 q4 15 rfl rfl) q2 _ (@Tropic.spot_intro q7 q19 8 q2 15 rfl rfl)
     (@Tropic.Op.subRow q7 q2 q4)))
   have q28 := Tropic.Lin.ofZero _ _ true q18 _ (Tropic.Lin.rzPlus _ _ _ q26 _ q27)
   have q29 := Tropic.Step.of_zero _ _ true (@Eq.refl (Obj.El (fixed ℝ)) q16)
   have q30 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q7 q19 5 q16 15 rfl rfl) q29
   have q31 := Tropic.Lin.plus _ _ _ _ _ q28 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) q30
   have q33 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q19 7 q18 15 rfl rfl) _ _ (Tropic.spot_intro q7 q19 8 q2 15 rfl rfl) _ _ (Tropic.spot_intro q7 q19 6 q3 15 rfl rfl) (Tropic.Op.subRow q7 q3 q2)
   have q34 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q19 0 q10 15 rfl rfl) _ _ (Tropic.spot_intro q7 q19 2 q4 15 rfl rfl) _ _ (Tropic.spot_intro q7 q19 8 q2 15 rfl rfl) (Tropic.Op.subRow q7 q2 q4)
   have q35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q19 _ (@Tropic.Lin.radd q7 q19 q9 _ (Tropic.spot_intro q7 q19 1 q9 15 rfl rfl) q4 _ (@Tropic.spot_intro q7 q19 2 q4 15 rfl rfl) q3 _ (Tropic.spot_intro q7 q19 6 q3 15 rfl rfl)
     (@Tropic.Op.subRow q7 q3 q4))) _ q34
   have q36 := Tropic.Lin.ofZero _ _ false q9 _ (Tropic.Lin.rzPlus _ _ _ q33 _ q35)
   have q44 := Tropic.Lin.ofGood _ _ true q18 false _ _ (Tropic.spot_intro q7 q19 2 q4 15 rfl rfl) this
   have q60 := Tropic.checked q7 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 15 0))))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) 1))) 15 rfl rfl
   have q64 := Tropic.Lin.rzPlus _ _ _ q26 _ (@Tropic.Lin.rzNeg q7 q19 _ (@Tropic.Lin.radd q7 q19 q9 _ (Tropic.spot_intro q7 q19 1 q9 15 rfl rfl) q4 _ (Tropic.spot_intro q7 q19 2 q4 15 rfl rfl) q3 _
     (Tropic.spot_intro q7 q19 6 q3 15 rfl rfl) (@Tropic.Op.subRow q7 q3 q4)))
   have q65 := Tropic.Lin.ofGood _ _ false q9 true _ _ (Tropic.spot_intro q7 q19 5 q16 15 rfl rfl) rfl
   have q66 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q9 _ q64) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) q65
   have q78 := Tropic.Lin.ofGood _ _ true q4 false _ _ (Tropic.spot_intro q7 q19 7 q18 15 rfl rfl) (Tropic.Op.maxY q7 q16 q2)
   have q82 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ (Tropic.spot_intro q7 q19 5 q16 15 rfl rfl) q29
   have q83 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q19 _ q4 _ (Tropic.Lin.rzPlus _ _ _ q26 _ q27)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) q82
   have q91 := Tropic.checked q7 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))))) 15 rfl rfl
   have q93 := fun (q1 : ¬AlmostEq (Scale.v G) q3 q4) => have q14 := (fun (q13 : ¬Tropic.Cmp q7 (Scale.v G) q11 q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q13) :); have q15 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q14)
     (Tropic.Step.cmp_z _ _ _ _ q12) :); have q20 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 3 q11 15 rfl rfl) _ _ (Tropic.spot_intro q7 q19 1 q9 15 rfl rfl) (Classical.byContradiction q14) (Tropic.Step.cmp_z _ _ _ _ q12)
     (Tropic.Mag.rootMark q7 (Scale.v G)) :); have q24 := (fun (q5 : Tropic.Cmp q7 q8 q9 q10) => have q21 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 1 q9 15 rfl rfl) _ _ (Tropic.spot_intro q7 q19 0 q10 15 rfl rfl) q5 q15
     (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q23 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 0 q10 15 rfl rfl) _ _ (Tropic.spot_intro q7 q19 3 q11 15 rfl rfl) q12 (Tropic.Step.cmp_link _ _ _ _ q5 q15) _
     (Tropic.Mag.plus _ _ _ _ q20 _ q21) q22 :); (Tropic.Mag.finish _ _ q23 :) :); have q38 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q19 0 q10 15 rfl rfl) q24 :); have q41 := (fun
     (q32 : ¬Tropic.Good q7 false false q17) => have q37 := (Tropic.Lin.ofGood _ _ false q9 true _ _ (Tropic.spot_intro q7 q19 7 q18 15 rfl rfl) (Tropic.Op.maxComp q7 q16 q2 q32) :); have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 15 7))) q37 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q38 :); (Tropic.Lin.finish q7 q19 false q9 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q7 q19 1 q9 15 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot
     (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))))
     (Tropic.Lin.plus _ _ _ _ _ q36 _ q39) 0 (@Tropic.checked q7 q19 _ 15 rfl rfl) q15 :) :); have q42 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q41) :); have q43 := (Tropic.Lin.ofGood _ _ _ q18 _ _ _
     (Tropic.spot_intro q7 q19 4 q17 15 rfl rfl) q42 :); have q53 := (fun (q48 : Tropic.Good q7 true true q18) => have q49 := (Tropic.Step.sign_zero _ q18 (Tropic.Op.maxY q7 q16 q2) q48 :);
     have q50 := (Tropic.Lin.ofGood _ _ false q9 true _ _ (Tropic.spot_intro q7 q19 7 q18 15 rfl rfl) q49 :); have q51 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) q50 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 0))) q38 :); (Tropic.Lin.finish q7 q19 false q9 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q7 q19 1 q9 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.spot
     (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))) (Tropic.Lin.plus _ _ _ _ _ q36 _ q51) 0 (@Tropic.checked q7 q19 _ 15 rfl rfl) q15 :) :); have q55 := (fun
     (q25 : ¬Tropic.Promo q7 false q18 q10) => have q45 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q19 0 q10 15 rfl rfl) q25 :); have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 2)) q44 (Tropic.Pack.spot
     (Nat.pow 15 0)) q45 :); have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) q43 _ q46 :); (Tropic.Lin.finish q7 q19 true q18 true (Tropic.Pack.spot (Nat.pow 15 7))
     (Tropic.spot_intro q7 q19 7 q18 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 15 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 0))))) (Tropic.Lin.plus _ _ _ _ _ q31 _ q47) 0
     (@Tropic.checked q7 q19 _ 15 rfl rfl) q53 :) :); have q56 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q55) :); have q62 := (fun (q57 : Tropic.Good q7 false false q18) =>
     have q58 := (Tropic.Lin.ofGood _ _ false q9 true _ _ (Tropic.spot_intro q7 q19 7 q18 15 rfl rfl) q57 :); have q59 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) q58 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 0))) q38 :); (Tropic.Lin.finish q7 q19 false q9 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q7 q19 1 q9 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.spot
     (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))) (Tropic.Lin.plus _ _ _ _ _ q36 _ q59) 0 q60 q15 :) :); have q69 := (fun (q67 : Tropic.Cmp q7 q8 q9 q17) =>
     Tropic.Step.cmp_link _ _ _ _ q67 q15 (Classical.byContradiction q41) :); have q70 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q19 4 q17 15 rfl rfl) q69 :); have q74 := (fun (q63 : ¬Tropic.Cmp q7 q8 q9 q4) =>
     have q71 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q19 2 q4 15 rfl rfl) q63 :); have q72 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) q70 (Tropic.Pack.spot
     (Nat.pow 15 2)) q71 :); (Tropic.Lin.finish q7 q19 false q9 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q7 q19 1 q9 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.spot
     (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.spot (Nat.pow 15 2))))
     (Tropic.Lin.plus _ _ _ _ _ q66 _ q72) 0 (@Tropic.checked q7 q19 _ 15 rfl rfl) q15 :) :); have q75 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 1 q9 15 rfl rfl) _ _ (Tropic.spot_intro q7 q19 2 q4 15 rfl rfl)
     (Classical.byContradiction q74) q15 (Tropic.Mag.rootMark q7 q8) :); have q77 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _ (Tropic.spot_intro q7 q19 4 q17 15 rfl rfl) q42 :); have q86 := (fun (q84 : Tropic.Good q7 true true q4) =>
     Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q74) q15 (Tropic.Step.sign_zero q7 q4 this q84) :); have q88 := (fun (q76 : ¬Tropic.Cmp q7 q8 q4 q10) => have q79 := (Tropic.Lin.ofSmall _ _ true _ false _ _
     (Tropic.spot_intro q7 q19 0 q10 15 rfl rfl) q76 :); have q80 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 7)) q78 (Tropic.Pack.spot (Nat.pow 15 0)) q79 :); have q81 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 15 4))) q77 _ q80 :); (Tropic.Lin.finish q7 q19 true q4 true (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.spot_intro q7 q19 2 q4 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot
     (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 0))))) (Tropic.Lin.plus _ _ _ _ _ q83 _ q81) 0 (@Tropic.checked q7 q19 _ 15 rfl rfl) q86 :) :); have q89 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q74) q15 :);
     have q90 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 2 q4 15 rfl rfl) _ _ (Tropic.spot_intro q7 q19 0 q10 15 rfl rfl) (Classical.byContradiction q88) q89 (Tropic.Mag.rootMark q7 q8) :);
     have q92 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 0 q10 15 rfl rfl) _ _ (Tropic.spot_intro q7 q19 1 q9 15 rfl rfl) q24 (Tropic.Step.cmp_link _ q8 _ _ q56 q62) _ (Tropic.Mag.plus _ _ _ _ q75 _ q90) q91 :);
     (Tropic.Mag.finish _ _ q92 :)
   exact Classical.byContradiction q93)

theorem ite {p : I → Prop} [DecidablePred p] (hf : Global f) (hg : Global g)
    (hp : IsPredicate p) :
    Global (fun i => if p i then f i else g i) := by
  classical
  obtain ⟨r,hr⟩ := hf
  obtain ⟨s,hs⟩ := hg
  obtain ⟨q,hq⟩ := hp
  refine of_approx (hr := by (set_option backward.isDefEq.respectTransparency false in
                   let qq11 := fixed ℝ
                   let qq17 := Arr I qq11
                   have qq76 := fun (qq1 : ShelfModel.Stage) => have qq74 := (fun (qq2 : ShelfModel.Sample → Type u_1) (qq3 : Rep qq1 I qq2) => have qq4 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
                     (Type u_1)) _ I _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) qq4
                     (@Transfer.tr_std qq1 Type Prop) :); have qq6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq5 :); have qq73 := (fun (qq7 : Reidx qq1) (qq8 : (i : ShelfModel.Sample) → qq2 (qq7.run i) → Prop)
                     (qq9 : Rep qq7.stage q qq8) => have qq10 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => qq2 (qq7.run i)) (@Transfer.Prog.models_empty qq7.stage)
                     (Rep.reidx qq3 qq7) :); have qq12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq11 _ (fun i => ℝ) qq10 (@Transfer.tr_std qq7.stage Type ℝ) :); have qq13 := (Transfer.Prog.rep_readType _
                     (fun ρ => ρ.1.2 → ρ.2) _ _ qq12 :); have qq72 := (fun (qq14 : Reidx qq7.stage) (qq15 : (i : ShelfModel.Sample) → qq2 (qq7.run (qq14.run i)) → ℝ) (qq16 : Rep qq14.stage r qq15) =>
                     have qq18 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => qq2 (qq7.run (qq14.run i))) (@Transfer.Prog.models_empty qq14.stage) (Rep.reidx (Rep.reidx qq3 qq7) qq14) :);
                     have qq19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq11 _ (fun i => ℝ) qq18 (@Transfer.tr_std qq14.stage Type ℝ) :); have qq20 := (Transfer.Prog.rep_readType _ (fun ρ =>
                     ρ.1.2 → ρ.2) _ _ qq19 :); have qq71 := (fun (qq21 : Reidx qq14.stage) (qq22 : (i : ShelfModel.Sample) → qq2 (qq7.run (qq14.run (qq21.run i))) → ℝ) (qq23 : Rep qq21.stage s qq22) => have qq24 := (Rep.reidx (Rep.reidx
                     (Rep.reidx qq3 qq7) qq14) qq21 :); have qq25 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => qq2 (qq7.run (qq14.run (qq21.run i))))
                     (@Transfer.Prog.models_empty qq21.stage) qq24 :); have qq26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq11 _ (fun i => ℝ) qq25 (@Transfer.tr_std qq21.stage Type ℝ) :);
                     have qq27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq26 :); have qq65 := (fun (qq28 : Obj.El qq17) (qq29 : Reidx qq21.stage) (qq30 : (i : ShelfModel.Sample) → qq2 (qq7.run (qq14.run (qq21.run
                     (qq29.run i)))) → ℝ) (qq31 : Rep qq29.stage qq28 qq30) => have qq63 := (fun (qq32 : Obj.El I) (qq33 : Reidx qq29.stage) (qq34 : (i : ShelfModel.Sample) → qq2 (qq7.run (qq14.run (qq21.run (qq29.run (qq33.run i))))))
                     (qq35 : Rep qq33.stage qq32 qq34) => have qq36 := (@ite_internal qq11 (qq32 ∈ q) (Classical.propDecidable (qq32 ∈ q)) (ieval r qq32) (ieval s qq32) :); have qq37 := (@icond._proof_1 qq11 (truthData (qq32 ∈ q))
                     (ieval r qq32) (ieval s qq32) :); have qq38 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq11 _ (fun i => ℝ) (@Transfer.Prog.models_empty qq33.stage)
                     (@Transfer.tr_std qq33.stage Type ℝ) :); have qq39 := (Rep.reidx (@Rep.reidx _ _ _ q _ (@Rep.reidx _ _ _ q _ (@Rep.reidx _ _ _ q qq8 qq9 qq14) qq21) qq29) qq33 :); have qq40 := (Transfer.Prog.models_push _ (fun ρ =>
                     Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => qq2 (qq7.run (qq14.run (qq21.run (qq29.run (qq33.run i)))))) (@Transfer.Prog.models_empty qq33.stage) (@Rep.reidx _ _ _ I _ (Rep.reidx qq24 qq29) qq33) :);
                     have qq41 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) qq40 (@Transfer.tr_std qq33.stage Type Prop) :); have qq42 := (Transfer.Prog.models_push _ (fun ρ =>
                     ρ.1.2 → ρ.2) (Arr I (fixed Prop)) _ q _ (fun i => qq8 (qq14.run (qq21.run (qq29.run (qq33.run i))))) qq41 qq39 :); have qq43 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ qq32 _ qq34 qq42 qq35 :);
                     have qq44 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed Prop) q qq32) _ qq43 :); have qq45 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval q qq32) _ (fun i => qq8 (qq14.run
                     (qq21.run (qq29.run (qq33.run i)))) (qq34 i)) (@Transfer.Prog.models_empty qq33.stage) qq44 :); have qq46 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ qq45 :); have qq47 := (Transfer.Prog.models_push _ (fun ρ =>
                     Prop) (fixed Prop) _ (truthData (qq32 ∈ q)) _ (fun i => qq8 (qq14.run (qq21.run (qq29.run (qq33.run i)))) (qq34 i)) qq38 (Transfer.rep_truthData (qq32 ∈ q) _ qq46) :); have qq48 := (Transfer.Prog.models_push _ (fun ρ =>
                     Type) (GermKit.U.standard Type) _ qq11 _ (fun i => ℝ) qq40 (@Transfer.tr_std qq33.stage Type ℝ) :); have qq49 := (Rep.reidx (@Rep.reidx _ qq17 _ r _ (@Rep.reidx _ qq17 _ r qq15 qq16 qq21) qq29) qq33 :);
                     have qq50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) qq17 _ r _ (fun i => qq15 (qq21.run (qq29.run (qq33.run i)))) qq48 qq49 :); have qq51 := (Transfer.Prog.models_push _ (fun ρ =>
                     ρ.1.1.2) I _ qq32 _ qq34 qq50 qq35 :); have qq52 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I qq11 r qq32) _ qq51 :); have qq53 := (@Transfer.Prog.models_push qq33.stage ((_ : (_ : PUnit.{1}) × Type) × Prop)
                     (fun ρ => ρ.1.2) qq11 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Prop) (fixed Prop) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty qq11) (truthData (qq32 ∈ q)))
                     (ieval r qq32) (fun i => ⟨⟨PUnit.unit, ℝ⟩, qq8 (qq14.run (qq21.run (qq29.run (qq33.run i)))) (qq34 i)⟩) (fun i => qq15 (qq21.run (qq29.run (qq33.run i))) (qq34 i)) qq47 qq52 :); have qq54 := (Transfer.Prog.models_push _
                     (fun ρ => ρ.1.2 → ρ.2) qq17 _ s _ (fun i => qq22 (qq29.run (qq33.run i))) qq48 (@Rep.reidx _ qq17 _ s _ (@Rep.reidx _ qq17 _ s qq22 qq23 qq29) qq33) :); have qq55 := (Transfer.Prog.models_push _ (fun ρ =>
                     ρ.1.1.2) I _ qq32 _ qq34 qq54 qq35 :); have qq56 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I qq11 s qq32) _ qq55 :); have qq57 := (@Transfer.Prog.models_push qq33.stage
                     ((ρ : (_ : (_ : PUnit.{1}) × Type) × Prop) × ρ.1.2) (fun ρ => ρ.1.1.2) qq11 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Prop) (fun ρ => ρ.1.2) qq11 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Prop)
                     (fixed Prop) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty qq11) (truthData (qq32 ∈ q))) (ieval r qq32)) (ieval s qq32) (fun i => ⟨⟨⟨PUnit.unit, ℝ⟩, qq8 (qq14.run (qq21.run
                     (qq29.run (qq33.run i)))) (qq34 i)⟩, qq15 (qq21.run (qq29.run (qq33.run i))) (qq34 i)⟩) (fun i => qq22 (qq29.run (qq33.run i)) (qq34 i)) qq53 qq56 :); have qq58 := (Transfer.rep_rewrite _ _ _ qq36 _ _
                     (Transfer.Prog.rep_read _ _ _ _ _ qq37 _ qq57) :); have qq59 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) qq17 _ qq28 _ (fun i => qq30 (qq33.run i)) qq48 (@Rep.reidx _ qq17 _ qq28 qq30 qq31 qq33) :);
                     have qq60 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ qq32 _ qq34 qq59 qq35 :); have qq61 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I qq11 qq28 qq32) _ qq60 :); (Transfer.tr_eq _ _ _
                     (ieval qq28 qq32) _ _ qq58 qq61 :) :); (Transfer.tr_all _ _ (fun i => (if i ∈ q then ieval r i else ieval s i) = ieval qq28 i) (fun i i_1 => (if qq8 (qq14.run (qq21.run (qq29.run i))) i_1 then qq15 (qq21.run
                     (qq29.run i)) i_1 else qq22 (qq29.run i) i_1) = qq30 i i_1) (Rep.reidx qq24 qq29) qq63 :) :); have qq66 := (@Transfer.tr_ex qq21.stage qq17 (fun i => qq2 (qq7.run (qq14.run (qq21.run i))) → ℝ) (fun g =>
                     ∀ (i : Obj.El I), (if i ∈ q then ieval r i else ieval s i) = ieval g i) (fun i g => ∀ (i_1 : qq2 (qq7.run (qq14.run (qq21.run i)))), (if qq8 (qq14.run (qq21.run i)) i_1 then qq15
                     (qq21.run i) i_1 else qq22 i i_1) = g i_1) qq27 qq65 :); have qq69 := (fun (qq67 : ShelfModel.Sample) => @AutoInt.solve (qq2 (qq7.run (qq14.run (qq21.run qq67)))) ℝ (fun i => if qq8 (qq14.run
                     (qq21.run qq67)) i then qq15 (qq21.run qq67) i else qq22 qq67 i) :); (Transfer.doneBase qq21.stage _ (Transfer.finish _ _ qq66 qq69) :) :); (Transfer.discharge _ _ qq17 _ _ qq20 qq71 :) :);
                     (Transfer.discharge _ _ qq17 _ _ qq13 qq72 :) :); (Transfer.discharge _ _ (IPred I) _ _ qq6 qq73 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type (u_1 + 1)) (Type u_1)) qq74 :)
                   exact AutoInt.of_spec (Transfer.doneClose _ _ qq76))) (fun i => if i ∈ q then r i else s i) (fun i => ?_)
  simp only [← hq]
  split
  · exact hr i
  · exact hs i

end Global
end OAI.NumberTheory.RankCircuits.NSA
