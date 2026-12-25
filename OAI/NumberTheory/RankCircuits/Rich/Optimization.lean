-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.Rich.Tokens
public import OAI.NumberTheory.EllipticRank.Oracle.Maximize

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA
universe u
variable {G : Scale} {I J : Obj}

theorem Reward.which_max [Testable I] {f : I → J → G.R} (ne : Nonempty J)
    (hf : Reward (fun p : I ×ᵢ J => f (ifst p) (isnd p))) :
    ∃ t : I ⟶ᵢ J, ∀ i y, f i y ≤ f i (t i) := by
  obtain ⟨s,h⟩ := hf.maximize (hp := by (set_option backward.isDefEq.respectTransparency false in
                              let q7 := ProdObj I J
                              let q12 := ProdObj I q7
                              let q17 := Arr q12 (fixed Prop)
                              have q56 := fun (q1 : ShelfModel.Stage) => have q54 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
                                (Type u_1)) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q52 := (fun (q4 : ShelfModel.Sample → Type u_2) (q5 : Rep q1 J q4) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type u_2)
                                (GermKit.U.standard (Type u_2)) _ J _ q4 q6 q5 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type (max u_1 u_2))
                                (GermKit.U.standard (Type (max u_1 u_2))) _ q7 _ (fun i => q2 i × q4 i) q6 q9 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q10 :); have q13 := (Transfer.Prog.models_push _
                                (fun ρ => Type (max u_1 u_2)) (GermKit.U.standard (Type (max u_1 u_2))) _ q12 _ (fun i => q2 i × q2 i × q4 i) (@Transfer.Prog.models_empty q1) q11 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q13 (@Transfer.tr_std q1 Type Prop) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q14 :); have q46 := (fun
                                (q16 : Obj.El q17) (q18 : Reidx q1) (q19 : (i : ShelfModel.Sample) → q2 (q18.run i) × q2 (q18.run i) × q4 (q18.run i) → Prop) (q20 : Rep q18.stage q16 q19) => have q21 := (Transfer.Prog.models_push _
                                (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q18.run i)) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx q3 q18) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type
                                (max u_1 u_2)) (GermKit.U.standard (Type (max u_1 u_2))) _ q7 _ (fun i => q2 (q18.run i) × q4 (q18.run i)) q21 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ J _ _ q21
                                (@Rep.reidx q1 _ _ J q4 q5 q18))) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q22 :); have q44 := (fun (q24 : Obj.El q12) (q25 : Reidx q18.stage)
                                (q26 : (i : ShelfModel.Sample) → q2 (q18.run (q25.run i)) × q2 (q18.run (q25.run i)) × q4 (q18.run (q25.run i))) (q27 : Rep q25.stage q24 q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Type u_1)
                                (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q18.run (q25.run i))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx q3 q18) q25) :); have q29 := (Transfer.Prog.models_push _ (fun ρ =>
                                Type u_2) (GermKit.U.standard (Type u_2)) _ J _ (fun i => q4 (q18.run (q25.run i))) q28 (Rep.reidx (Rep.reidx q5 q18) q25) :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q29 :);
                                have q31 := (Transfer.Prog.models_push _ (fun ρ => Type (max u_1 u_2)) (GermKit.U.standard (Type (max u_1 u_2))) _ q7 _ (fun i => q2 (q18.run (q25.run i)) × q4 (q18.run (q25.run i))) q28 q30 :);
                                have q32 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 × ρ.2) q12 _ q24 _ q26 q31 q27 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 I q7 q24) _ q32 :);
                                have q34 := (@Transfer.Prog.models_push q25.stage ((_ : (_ : PUnit.{1}) × Type u_1) × Type u_2) (fun ρ => ρ.1.2 × ρ.2) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type u_2)
                                (GermKit.U.standard (Type u_2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) J) (isnd q24) (fun i => ⟨⟨PUnit.unit, q2 (q18.run (q25.run i))⟩, q4
                                (q18.run (q25.run i))⟩) (fun i => (q26 i).2) q29 q33 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 I J (isnd q24)) _ q34 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _
                                (@ifst._proof_1 I q7 q24) _ q32 :); have q37 := (Transfer.tr_eq _ _ (ifst (isnd q24)) (ifst q24) _ _ q35 q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type (max u_1 u_2)) (GermKit.U.standard
                                (Type (max u_1 u_2))) _ q12 _ (fun i => q2 (q18.run (q25.run i)) × q2 (q18.run (q25.run i)) × q4 (q18.run (q25.run i))) (@Transfer.Prog.models_empty q25.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q31) :);
                                have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q38 (@Transfer.tr_std q25.stage Type Prop) :); have q40 := (Transfer.Prog.models_push _
                                (fun ρ => ρ.1.2 → ρ.2) q17 _ q16 _ (fun i => q19 (q25.run i)) q39 (Rep.reidx q20 q25) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q12 _ q24 _ q26 q40 q27 :);
                                have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q12 (fixed Prop) q16 q24) _ q41 :); (Transfer.tr_eq _ _ _ (ieval q16 q24) _ _ (Transfer.rep_truthData _ _ q37) q42 :) :);
                                (@Transfer.tr_all q18.stage q12 (fun i => q2 (q18.run i) × q2 (q18.run i) × q4 (q18.run i)) (fun i => truthData (ifst (isnd i) = ifst i) = ieval q16 i) (fun i i_1 =>
                                (i_1.2.1 = i_1.1) = q19 i i_1) q23 q44 :) :); have q47 := (@Transfer.tr_ex q1 q17 (fun i => q2 i × q2 i × q4 i → Prop) (fun g => ∀ (i : Obj.El q12), truthData (ifst (isnd i) = ifst i) = ieval g i) (fun i g =>
                                ∀ (i_1 : q2 i × q2 i × q4 i), (i_1.2.1 = i_1.1) = g i_1) q15 q46 :); have q50 := (fun (q48 : ShelfModel.Sample) => @AutoInt.solve (q2 q48 × q2 q48 × q4 q48) Prop (fun i => i.2.1 = i.1) :);
                                (Transfer.doneBase q1 _ (Transfer.finish _ _ q47 q50) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_2 + 1)) (Type u_2)) q52 :) :);
                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q54 :)
                              exact AutoInt.of_pred (AutoInt.of_spec (Transfer.doneClose _ _ q56)))) (fun i p => ifst p = i) (fun i => ⟨ipair i ne.some,by simp⟩)
  obtain ⟨t,e⟩ : IsInternal (fun i => isnd (s i)) := by (set_option backward.isDefEq.respectTransparency false in
                                                         have q52 := fun (q1 : ShelfModel.Stage) => have q50 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type u_1)
                                                           (GermKit.U.standard (Type u_1)) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q48 := (fun (q4 : ShelfModel.Sample → Type u_2) (q5 : Rep q1 J q4) =>
                                                           have q7 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ q4 q6 q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                           ρ.1.2 × ρ.2) _ _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type (max u_1 u_2)) (GermKit.U.standard (Type (max u_1 u_2))) _ (ProdObj I J) _ (fun i =>
                                                           q2 i × q4 i) q6 q8 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :); have q46 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → q2
                                                           (q11.run i) → q2 (q11.run i) × q4 (q11.run i)) (q13 : Rep q11.stage s q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _
                                                           (fun i => q2 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q3 q11) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard
                                                           (Type u_2)) _ J _ (fun i => q4 (q11.run i)) q14 (Rep.reidx q5 q11) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :); have q40 := (fun (q17 : Obj.El
                                                           (Arr I J)) (q18 : Reidx q11.stage) (q19 : (i : ShelfModel.Sample) → q2 (q11.run (q18.run i)) → q4 (q11.run (q18.run i))) (q20 : Rep q18.stage q17 q19) => have q38 := (fun
                                                           (q21 : Obj.El I) (q22 : Reidx q18.stage) (q23 : (i : ShelfModel.Sample) → q2 (q11.run (q18.run (q22.run i)))) (q24 : Rep q22.stage q21 q23) =>
                                                           have q25 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q11.run (q18.run (q22.run i))))
                                                           (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q11) q18) q22) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard
                                                           (Type u_2)) _ J _ (fun i => q4 (q11.run (q18.run (q22.run i)))) q25 (Rep.reidx (Rep.reidx (Rep.reidx q5 q11) q18) q22) :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                           ρ.1.2 × ρ.2) _ _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type (max u_1 u_2)) (GermKit.U.standard (Type (max u_1 u_2))) _ (ProdObj I J) _ (fun i => q2 (q11.run
                                                           (q18.run (q22.run i))) × q4 (q11.run (q18.run (q22.run i)))) q25 q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (ProdObj I J)) _ s _ (fun i => q12
                                                           (q18.run (q22.run i))) q28 (@Rep.reidx _ _ _ s _ (@Rep.reidx _ _ _ s q12 q13 q18) q22) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q21 _ q23 q29 q24 :);
                                                           have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (ProdObj I J) s q21) _ q30 :); have q32 := (@Transfer.Prog.models_push q22.stage
                                                           ((_ : (_ : PUnit.{1}) × Type u_1) × Type u_2) (fun ρ => ρ.1.2 × ρ.2) (ProdObj I J) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type u_2) (GermKit.U.standard
                                                           (Type u_2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) J) (ieval s q21) (fun i => ⟨⟨PUnit.unit, q2 (q11.run (q18.run
                                                           (q22.run i)))⟩, q4 (q11.run (q18.run (q22.run i)))⟩) (fun i => q12 (q18.run (q22.run i)) (q23 i)) q26 q31 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 I J
                                                           (ieval s q21)) _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I J) _ q17 _ (fun i => q19 (q22.run i)) q26 (@Rep.reidx _ _ _ q17 q19 q20 q22) :);
                                                           have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q21 _ q23 q34 q24 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I J q17 q21) _ q35 :);
                                                           (Transfer.tr_eq _ _ (isnd (ieval s q21)) (ieval q17 q21) _ _ q33 q36 :) :); (Transfer.tr_all _ _ (fun i => isnd (ieval s i) = ieval q17 i) (fun i i_1 => (q12
                                                           (q18.run i) i_1).2 = q19 i i_1) (Rep.reidx (Rep.reidx q3 q11) q18) q38 :) :); have q41 := (@Transfer.tr_ex q11.stage (Arr I J) (fun i => q2 (q11.run i) → q4 (q11.run i)) (fun g =>
                                                           ∀ (i : Obj.El I), isnd (ieval s i) = ieval g i) (fun i g => ∀ (i_1 : q2 (q11.run i)), (q12 i i_1).2 = g i_1) q16 q40 :); have q44 := (fun (q42 : ShelfModel.Sample) => @AutoInt.solve
                                                           (q2 (q11.run q42)) (q4 (q11.run q42)) (fun i => (q12 q42 i).2) :); (Transfer.doneBase q11.stage _ (Transfer.finish _ _ q41 q44) :) :); (Transfer.discharge _ _ (Arr I
                                                           (ProdObj I J)) _ _ q10 q46 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_2 + 1)) (Type u_2)) q48 :) :);
                                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q50 :)
                                                         exact AutoInt.of_spec (Transfer.doneClose _ _ q52))
  refine ⟨t,fun i y => ?_⟩
  simpa only [ifst_ipair,isnd_ipair,(h i).1,congrFun e] using
    (h i).2 (ipair i y) (by simp)

theorem Reward.is_max {f : I → J → G.R} {g : I → G.R}
    (le : ∀ i j, f i j ≤ g i) (eq : ∀ i, ∃ j, f i j = g i)
    (hf : Reward (fun p : I ×ᵢ J => f (ifst p) (isnd p))) : Reward g :=
  hf.of_max (hp := by (set_option backward.isDefEq.respectTransparency false in
            let q7 := ProdObj I J
            let q12 := ProdObj I q7
            let q17 := Arr q12 (fixed Prop)
            have q56 := fun (q1 : ShelfModel.Stage) => have q54 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ q2
              (@Transfer.Prog.models_empty q1) q3 :); have q52 := (fun (q4 : ShelfModel.Sample → Type u_2) (q5 : Rep q1 J q4) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ q4 q6 q5 :);
              have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type (max u_1 u_2)) (GermKit.U.standard (Type (max u_1 u_2))) _ q7 _ (fun i =>
              q2 i × q4 i) q6 q9 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q10 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type (max u_1 u_2)) (GermKit.U.standard (Type (max u_1 u_2))) _ q12 _
              (fun i => q2 i × q2 i × q4 i) (@Transfer.Prog.models_empty q1) q11 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q13 (@Transfer.tr_std q1 Type Prop) :);
              have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q14 :); have q46 := (fun (q16 : Obj.El q17) (q18 : Reidx q1) (q19 : (i : ShelfModel.Sample) → q2 (q18.run i) × q2 (q18.run i) × q4 (q18.run i) → Prop)
              (q20 : Rep q18.stage q16 q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q18.run i)) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx q3 q18) :);
              have q22 := (Transfer.Prog.models_push _ (fun ρ => Type (max u_1 u_2)) (GermKit.U.standard (Type (max u_1 u_2))) _ q7 _ (fun i => q2 (q18.run i) × q4 (q18.run i)) q21 (@Transfer.Prog.rep_readType _ _ _ _ _
              (@Transfer.Prog.models_push _ _ _ _ _ J _ _ q21 (@Rep.reidx q1 _ _ J q4 q5 q18))) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q22 :); have q44 := (fun (q24 : Obj.El q12) (q25 : Reidx q18.stage)
              (q26 : (i : ShelfModel.Sample) → q2 (q18.run (q25.run i)) × q2 (q18.run (q25.run i)) × q4 (q18.run (q25.run i))) (q27 : Rep q25.stage q24 q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
              (Type u_1)) _ I _ (fun i => q2 (q18.run (q25.run i))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx q3 q18) q25) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard
              (Type u_2)) _ J _ (fun i => q4 (q18.run (q25.run i))) q28 (Rep.reidx (Rep.reidx q5 q18) q25) :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ =>
              Type (max u_1 u_2)) (GermKit.U.standard (Type (max u_1 u_2))) _ q7 _ (fun i => q2 (q18.run (q25.run i)) × q4 (q18.run (q25.run i))) q28 q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ =>
              ρ.1.2 × ρ.2) q12 _ q24 _ q26 q31 q27 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 I q7 q24) _ q32 :); have q34 := (@Transfer.Prog.models_push q25.stage ((_ : (_ : PUnit.{1}) × Type u_1) × Type u_2)
              (fun ρ => ρ.1.2 × ρ.2) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard
              (Type u_1)) Transfer.Prog.empty I) J) (isnd q24) (fun i => ⟨⟨PUnit.unit, q2 (q18.run (q25.run i))⟩, q4 (q18.run (q25.run i))⟩) (fun i => (q26 i).2) q29 q33 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 I J
              (isnd q24)) _ q34 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 I q7 q24) _ q32 :); have q37 := (Transfer.tr_eq _ _ (ifst (isnd q24)) (ifst q24) _ _ q35 q36 :); have q38 := (Transfer.Prog.models_push _
              (fun ρ => Type (max u_1 u_2)) (GermKit.U.standard (Type (max u_1 u_2))) _ q12 _ (fun i => q2 (q18.run (q25.run i)) × q2 (q18.run (q25.run i)) × q4 (q18.run (q25.run i))) (@Transfer.Prog.models_empty q25.stage)
              (@Transfer.Prog.rep_readType _ _ _ _ _ q31) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q38 (@Transfer.tr_std q25.stage Type Prop) :);
              have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q17 _ q16 _ (fun i => q19 (q25.run i)) q39 (Rep.reidx q20 q25) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q12 _ q24 _ q26 q40 q27 :);
              have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q12 (fixed Prop) q16 q24) _ q41 :); (Transfer.tr_eq _ _ _ (ieval q16 q24) _ _ (Transfer.rep_truthData _ _ q37) q42 :) :); (@Transfer.tr_all q18.stage q12 (fun i =>
              q2 (q18.run i) × q2 (q18.run i) × q4 (q18.run i)) (fun i => truthData (ifst (isnd i) = ifst i) = ieval q16 i) (fun i i_1 => (i_1.2.1 = i_1.1) = q19 i i_1) q23 q44 :) :); have q47 := (@Transfer.tr_ex q1 q17 (fun i =>
              q2 i × q2 i × q4 i → Prop) (fun g => ∀ (i : Obj.El q12), truthData (ifst (isnd i) = ifst i) = ieval g i) (fun i g => ∀ (i_1 : q2 i × q2 i × q4 i), (i_1.2.1 = i_1.1) = g i_1) q15 q46 :); have q50 := (fun
              (q48 : ShelfModel.Sample) => @AutoInt.solve (q2 q48 × q2 q48 × q4 q48) Prop (fun i => i.2.1 = i.1) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q47 q50) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type
              (u_2 + 1)) (Type u_2)) q52 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q54 :)
            exact AutoInt.of_pred (AutoInt.of_spec (Transfer.doneClose _ _ q56)))) (fun i p => ifst p = i)
    (by rintro _ _ rfl; apply le)
    (fun i => let ⟨j,e⟩ := eq i; ⟨ipair i j,by simp,by simpa⟩)

section
variable {α : I → Type u} {S : Space} [∀ i, Law (α i) S] {U : RSpace} [∀ i, RLaw (α i) U]

/-- A payoff maximizable over stocked sets, in families. -/
def RewardOn (f : ∀ i, α i → G.R) :=
  ∀ (J : Obj.{3}) (u : J → I), IsInternal u → ∀ x : (j : J) → α (u j), Richly x →
    Reward (fun j => f (u j) (x j))

def PenaltyOn (f : ∀ i, α i → G.R) :=
  ∀ (J : Obj.{3}) (u : J → I), IsInternal u → ∀ x : (j : J) → α (u j), Richly x →
    Penalty (fun j => f (u j) (x j))

/-- Can optimize even in testable families; lift payoff function
along token access, thus it is a Reward on the internal domain. -/
theorem Stocked.max [Testable I] (s : Stocked α) (f : ∀ i, α i → G.R) (hf : RewardOn f) :
    ∃ x : (i : I) → α i, Legal x ∧ ∀ i y, f i y ≤ f i (x i) := by
  obtain ⟨z⟩ := s
  obtain ⟨P,r,u,e⟩ := Testable.exists_retract (A := I)
  let g (p : P) (t : z.T) := f (r p) (z.get _ t)
  obtain ⟨t,h⟩ := Reward.which_max (f := g) z.ne
    (hf _ (fun p => r (ifst p)) (by (set_option backward.isDefEq.respectTransparency false in
                                     rename_i qi1 qi2 _
                                     let q17 := ProdObj P.obj z.T
                                     let q22 := Arr q17 I
                                     have q60 := fun (q1 : ShelfModel.Stage) => have q58 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 P.obj q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                                       (Type 3)) _ P.obj _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q56 := (fun (q4 : ShelfModel.Sample → Type 3) (q5 : Rep q1 z.T q4) => have q54 := (fun (q6 : ShelfModel.Sample → Type u_1)
                                       (q7 : Rep q1 I q6) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ q6 q8 q7 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                       ρ.1.2 → ρ.2) _ _ q9 :); have q53 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → q2 (q11.run i) → q6 (q11.run i)) (q13 : Rep q11.stage r q12) => have q14 := (Transfer.Prog.models_push _
                                       (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => q2 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q3 q11) :); have q15 := (Transfer.Prog.models_push _ (fun ρ =>
                                       Type 3) (GermKit.U.standard (Type 3)) _ z.T _ (fun i => q4 (q11.run i)) q14 (Rep.reidx q5 q11) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q15 :);
                                       have q18 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ q17 _ (fun i => q2 (q11.run i) × q4 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) q16 :);
                                       have q19 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q6 (q11.run i)) q18 (Rep.reidx q7 q11) :); have q20 := (Transfer.Prog.rep_readType _
                                       (fun ρ => ρ.1.2 → ρ.2) _ _ q19 :); have q47 := (fun (q21 : Obj.El q22) (q23 : Reidx q11.stage) (q24 : (i : ShelfModel.Sample) → q2 (q11.run (q23.run i)) × q4 (q11.run (q23.run i)) → q6 (q11.run
                                       (q23.run i))) (q25 : Rep q23.stage q21 q24) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => q2 (q11.run (q23.run i)))
                                       (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx q3 q11) q23) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ z.T _ (fun i => q4 (q11.run
                                       (q23.run i))) q26 (Rep.reidx (Rep.reidx q5 q11) q23) :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q27 :); have q45 := (fun (q29 : Obj.El q17) (q30 : Reidx q23.stage)
                                       (q31 : (i : ShelfModel.Sample) → q2 (q11.run (q23.run (q30.run i))) × q4 (q11.run (q23.run (q30.run i)))) (q32 : Rep q30.stage q29 q31) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
                                       (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => q2 (q11.run (q23.run (q30.run i)))) (@Transfer.Prog.models_empty q30.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q11) q23) q30) :);
                                       have q34 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q6 (q11.run (q23.run (q30.run i)))) q33 (Rep.reidx (Rep.reidx
                                       (Rep.reidx q7 q11) q23) q30) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr P.obj I) _ r _ (fun i => q12 (q23.run (q30.run i))) q34 (Rep.reidx (Rep.reidx q13 q23) q30) :);
                                       have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 P.obj z.T q29) _ (@Transfer.Prog.models_push _ _ _ q17 _ q29 _ q31 (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q33 (@Rep.reidx _ _ _ z.T _
                                       (Rep.reidx (Rep.reidx q5 q11) q23) q30)) q32) :); have q37 := (@Transfer.Prog.models_push q30.stage ((ρ : (_ : (_ : PUnit.{1}) × Type 3) × Type u_1) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) P.obj
                                       (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type 3) × Type u_1) (fun ρ => ρ.1.2 → ρ.2) (Arr P.obj I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type 3) (fun ρ => Type u_1) (GermKit.U.standard (Type u_1))
                                       (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty P.obj) I) r) (ifst q29) (fun i => ⟨⟨⟨PUnit.unit, q2 (q11.run (q23.run (q30.run i)))⟩, q6 (q11.run
                                       (q23.run (q30.run i)))⟩, q12 (q23.run (q30.run i))⟩) (fun i => (q31 i).1) q35 q36 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 P.obj I r (ifst q29)) _ q37 :);
                                       have q39 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ q17 _ (fun i => q2 (q11.run (q23.run (q30.run i))) × q4 (q11.run (q23.run (q30.run i))))
                                       (@Transfer.Prog.models_empty q30.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q33 (@Rep.reidx _ _ _ z.T _ (Rep.reidx (Rep.reidx q5 q11) q23) q30))) :);
                                       have q40 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q6 (q11.run (q23.run (q30.run i)))) q39 (Rep.reidx (Rep.reidx
                                       (Rep.reidx q7 q11) q23) q30) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q22 _ q21 _ (fun i => q24 (q30.run i)) q40 (@Rep.reidx _ q22 _ q21 q24 q25 q30) :);
                                       have q42 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q17 _ q29 _ q31 q41 q32 :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q17 I q21 q29) _ q42 :); (Transfer.tr_eq _ _
                                       (ieval r (ifst q29)) (ieval q21 q29) _ _ q38 q43 :) :); (@Transfer.tr_all q23.stage q17 (fun i => q2 (q11.run (q23.run i)) × q4 (q11.run (q23.run i))) (fun i => ieval r (ifst i) = ieval q21 i)
                                       (fun i i_1 => q12 (q23.run i) i_1.1 = q24 i i_1) q28 q45 :) :); have q48 := (@Transfer.tr_ex q11.stage q22 (fun i => q2 (q11.run i) × q4 (q11.run i) → q6 (q11.run i)) (fun g =>
                                       ∀ (i : Obj.El q17), ieval r (ifst i) = ieval g i) (fun i g => ∀ (i_1 : q2 (q11.run i) × q4 (q11.run i)), q12 i i_1.1 = g i_1) q20 q47 :); have q51 := (fun (q49 : ShelfModel.Sample) => @AutoInt.solve
                                       (q2 (q11.run q49) × q4 (q11.run q49)) (q6 (q11.run q49)) (fun i => q12 q49 i.1) :); (Transfer.doneBase q11.stage _ (Transfer.finish _ _ q48 q51) :) :); (Transfer.discharge _ _
                                       (Arr P.obj I) _ _ q10 q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4)
                                       (Type 3)) q56 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q58 :)
                                     exact AutoInt.of_spec (Transfer.doneClose _ _ q60))) _
      (z.rich _ _ (by (set_option backward.isDefEq.respectTransparency false in
                       rename_i qi1 qi2 _
                       let q17 := ProdObj P.obj z.T
                       let q22 := Arr q17 I
                       have q60 := fun (q1 : ShelfModel.Stage) => have q58 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 P.obj q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                         (Type 3)) _ P.obj _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q56 := (fun (q4 : ShelfModel.Sample → Type 3) (q5 : Rep q1 z.T q4) => have q54 := (fun (q6 : ShelfModel.Sample → Type u_1) (q7 : Rep q1 I q6) =>
                         have q9 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ q6 q8 q7 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :); have q53 := (fun
                         (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → q2 (q11.run i) → q6 (q11.run i)) (q13 : Rep q11.stage r q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _
                         (fun i => q2 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q3 q11) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ z.T _ (fun i => q4 (q11.run i)) q14
                         (Rep.reidx q5 q11) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q15 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ q17 _ (fun i => q2
                         (q11.run i) × q4 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) q16 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q6 (q11.run i)) q18
                         (Rep.reidx q7 q11) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q19 :); have q47 := (fun (q21 : Obj.El q22) (q23 : Reidx q11.stage) (q24 : (i : ShelfModel.Sample) → q2 (q11.run
                         (q23.run i)) × q4 (q11.run (q23.run i)) → q6 (q11.run (q23.run i))) (q25 : Rep q23.stage q21 q24) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => q2
                         (q11.run (q23.run i))) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx q3 q11) q23) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ z.T _ (fun i => q4
                         (q11.run (q23.run i))) q26 (Rep.reidx (Rep.reidx q5 q11) q23) :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q27 :); have q45 := (fun (q29 : Obj.El q17) (q30 : Reidx q23.stage)
                         (q31 : (i : ShelfModel.Sample) → q2 (q11.run (q23.run (q30.run i))) × q4 (q11.run (q23.run (q30.run i)))) (q32 : Rep q30.stage q29 q31) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
                         (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => q2 (q11.run (q23.run (q30.run i)))) (@Transfer.Prog.models_empty q30.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q11) q23) q30) :);
                         have q34 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q6 (q11.run (q23.run (q30.run i)))) q33 (Rep.reidx (Rep.reidx (Rep.reidx q7 q11) q23) q30) :);
                         have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr P.obj I) _ r _ (fun i => q12 (q23.run (q30.run i))) q34 (Rep.reidx (Rep.reidx q13 q23) q30) :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _
                         (@ifst._proof_1 P.obj z.T q29) _ (@Transfer.Prog.models_push _ _ _ q17 _ q29 _ q31 (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q33 (@Rep.reidx _ _ _ z.T _ (Rep.reidx (Rep.reidx q5 q11) q23) q30)) q32) :);
                         have q37 := (@Transfer.Prog.models_push q30.stage ((ρ : (_ : (_ : PUnit.{1}) × Type 3) × Type u_1) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) P.obj (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type 3) × Type u_1) (fun ρ =>
                         ρ.1.2 → ρ.2) (Arr P.obj I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type 3) (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard
                         (Type 3)) Transfer.Prog.empty P.obj) I) r) (ifst q29) (fun i => ⟨⟨⟨PUnit.unit, q2 (q11.run (q23.run (q30.run i)))⟩, q6 (q11.run (q23.run (q30.run i)))⟩, q12 (q23.run (q30.run i))⟩) (fun i => (q31 i).1) q35 q36 :);
                         have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 P.obj I r (ifst q29)) _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ q17 _ (fun i => q2 (q11.run
                         (q23.run (q30.run i))) × q4 (q11.run (q23.run (q30.run i)))) (@Transfer.Prog.models_empty q30.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q33 (@Rep.reidx _ _ _ z.T _
                         (Rep.reidx (Rep.reidx q5 q11) q23) q30))) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q6 (q11.run (q23.run (q30.run i)))) q39 (Rep.reidx
                         (Rep.reidx (Rep.reidx q7 q11) q23) q30) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q22 _ q21 _ (fun i => q24 (q30.run i)) q40 (@Rep.reidx _ q22 _ q21 q24 q25 q30) :);
                         have q42 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q17 _ q29 _ q31 q41 q32 :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q17 I q21 q29) _ q42 :); (Transfer.tr_eq _ _ (ieval r
                         (ifst q29)) (ieval q21 q29) _ _ q38 q43 :) :); (@Transfer.tr_all q23.stage q17 (fun i => q2 (q11.run (q23.run i)) × q4 (q11.run (q23.run i))) (fun i => ieval r (ifst i) = ieval q21 i) (fun i i_1 => q12
                         (q23.run i) i_1.1 = q24 i i_1) q28 q45 :) :); have q48 := (@Transfer.tr_ex q11.stage q22 (fun i => q2 (q11.run i) × q4 (q11.run i) → q6 (q11.run i)) (fun g => ∀ (i : Obj.El q17), ieval r (ifst i) = ieval g i)
                         (fun i g => ∀ (i_1 : q2 (q11.run i) × q4 (q11.run i)), q12 i i_1.1 = g i_1) q20 q47 :); have q51 := (fun (q49 : ShelfModel.Sample) => @AutoInt.solve (q2 (q11.run q49) × q4 (q11.run q49)) (q6 (q11.run q49)) (fun i =>
                         q12 q49 i.1) :); (Transfer.doneBase q11.stage _ (Transfer.finish _ _ q48 q51) :) :); (Transfer.discharge _ _ (Arr P.obj I) _ _ q10 q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1))
                         (Type u_1)) q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q56 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q58 :)
                       exact AutoInt.of_spec (Transfer.doneClose _ _ q60))) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                 rename_i qi1 qi2 _
                                                                                 let q6 := ProdObj P.obj z.T
                                                                                 let q14 := Arr q6 z.T
                                                                                 have q47 := fun (q1 : ShelfModel.Stage) => have q45 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 P.obj q2) => have q7 := (Transfer.Prog.models_push _
                                                                                   (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q43 := (fun (q4 : ShelfModel.Sample → Type 3)
                                                                                   (q5 : Rep q1 z.T q4) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ z.T _ q4 q7 q5 :);
                                                                                   have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                                                                                   (Type 3)) _ q6 _ (fun i => q2 i × q4 i) (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
                                                                                   (GermKit.U.standard (Type 3)) _ z.T _ q4 q10 q5 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q37 := (fun
                                                                                   (q13 : Obj.El q14) (q15 : Reidx q1) (q16 : (i : ShelfModel.Sample) → q2 (q15.run i) × q4 (q15.run i) → q4 (q15.run i)) (q17 : Rep q15.stage q13 q16) =>
                                                                                   have q18 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => q2 (q15.run i))
                                                                                   (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q3 q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                                                                                   (Type 3)) _ z.T _ (fun i => q4 (q15.run i)) q18 (Rep.reidx q5 q15) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q19 :);
                                                                                   have q35 := (fun (q21 : Obj.El q6) (q22 : Reidx q15.stage) (q23 : (i : ShelfModel.Sample) → q2 (q15.run (q22.run i)) × q4 (q15.run (q22.run i)))
                                                                                   (q24 : Rep q22.stage q21 q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => q2 (q15.run
                                                                                   (q22.run i))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx q3 q15) q22) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
                                                                                   (GermKit.U.standard (Type 3)) _ z.T _ (fun i => q4 (q15.run (q22.run i))) q25 (Rep.reidx (Rep.reidx q5 q15) q22) :); have q27 := (Transfer.Prog.models_push _
                                                                                   (fun ρ => ρ.1.2 × ρ.2) q6 _ q21 _ q23 q26 q24 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 P.obj z.T q21) _ q27 :);
                                                                                   have q29 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ q6 _ (fun i => q2 (q15.run (q22.run i)) × q4 (q15.run
                                                                                   (q22.run i))) (@Transfer.Prog.models_empty q22.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q26) :); have q30 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                   Type 3) (GermKit.U.standard (Type 3)) _ z.T _ (fun i => q4 (q15.run (q22.run i))) q29 (Rep.reidx (Rep.reidx q5 q15) q22) :);
                                                                                   have q31 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q14 _ q13 _ (fun i => q16 (q22.run i)) q30 (Rep.reidx q17 q22) :);
                                                                                   have q32 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q6 _ q21 _ q23 q31 q24 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                   (@ieval._proof_1 q6 z.T q13 q21) _ q32 :); (Transfer.tr_eq _ _ (isnd q21) (ieval q13 q21) _ _ q28 q33 :) :); (Transfer.tr_all q6 _ (fun i =>
                                                                                   isnd i = ieval q13 i) (fun i i_1 => i_1.2 = q16 i i_1) q20 q35 :) :); have q38 := (@Transfer.tr_ex q1 q14 (fun i => q2 i × q4 i → q4 i) (fun g =>
                                                                                   ∀ (i : Obj.El q6), isnd i = ieval g i) (fun i g => ∀ (i_1 : q2 i × q4 i), i_1.2 = g i_1) q12 q37 :); have q41 := (fun (q39 : ShelfModel.Sample) =>
                                                                                   @AutoInt.solve (q2 q39 × q4 q39) (q4 q39) Prod.snd :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q38 q41) :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                                   (@Transfer.tr_std q1 (Type 4) (Type 3)) q43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q45 :)
                                                                                 exact AutoInt.of_spec (Transfer.doneClose _ _ q47)))))

  have lz : Legal z.get := by
    suffices p4h : ∀ (I_1 : Probe) (x : Obj.El ↑I_1 → Obj.El I), Plot x → ∀ (x_1 : Obj.El ↑I_1 → Obj.El z.T), Plot x_1 → Plot fun i => z.get (x i) (x_1 i) from fun I_1 => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => p4h J_1 (fun j =>
      x (ieval r j)) (Plot.reindex ‹Plot x› r) x_1 ‹Plot x_1›
    refine fun J a ha b hb => (?_ : Plot fun i => z.get (a i) (b i))
    exact plot_iff_legal.mpr (z.rich _ _ ha.internal hb.internal).legal
  refine ⟨fun i => z.get i (t (u i)),by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (lz J) ‹Plot x›) (Plot.app (legal_ieval_const t J) (Plot.app (legal_ieval_const u J) ‹Plot x›)),fun i y => ?_⟩
  obtain ⟨v,rfl⟩ := z.surj i y
  have w := h (u i) v
  unfold g at w
  rwa [e] at w

theorem Stocked.min [Testable I] (s : Stocked α) (f : ∀ i, α i → G.R) (hf : PenaltyOn f) :
    ∃ x : (i : I) → α i, Legal x ∧ ∀ i y, f i (x i) ≤ f i y := by
  simpa only [neg_le_neg_iff] using s.max (fun i y => -f i y) hf
end

section
variable {I : Obj.{3}}
variable {α : I → Type u} {S : Space} [∀ i, Law (α i) S] {U : RSpace} [∀ i, RLaw (α i) U]

/-- Over a stocked type, a maximum is a Reward, even without joint argmax choices. -/
theorem Stocked.reward (s : Stocked α) (f : ∀ i, α i → G.R) {g : I → G.R}
    (le : ∀ i x, f i x ≤ g i)
    (eq : ∀ i, ∃ x, f i x = g i) (hf : RewardOn f) : Reward g := by
  obtain ⟨z⟩ := s
  refine Reward.is_max (f := fun i t => f i (z.get i t)) (fun _ _ => le _ _) (fun i => ?_)
    (hf _ _ (by (set_option backward.isDefEq.respectTransparency false in
                 rename_i qi1 qi2
                 let q6 := ProdObj I z.T
                 let q14 := Arr q6 I
                 have q47 := fun (q1 : ShelfModel.Stage) => have q45 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 I q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ q2
                   (@Transfer.Prog.models_empty q1) q3 :); have q43 := (fun (q4 : ShelfModel.Sample → Type 3) (q5 : Rep q1 z.T q4) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                   (Type 3)) _ z.T _ q4 q7 q5 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ q6 _ (fun i =>
                   q2 i × q4 i) (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ q2 q10 q3 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ =>
                   ρ.1.2 → ρ.2) _ _ q11 :); have q37 := (fun (q13 : Obj.El q14) (q15 : Reidx q1) (q16 : (i : ShelfModel.Sample) → q2 (q15.run i) × q4 (q15.run i) → q2 (q15.run i)) (q17 : Rep q15.stage q13 q16) =>
                   have q18 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ (fun i => q2 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q3 q15) :);
                   have q19 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ z.T _ (fun i => q4 (q15.run i)) q18 (Rep.reidx q5 q15) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ =>
                   ρ.1.2 × ρ.2) _ _ q19 :); have q35 := (fun (q21 : Obj.El q6) (q22 : Reidx q15.stage) (q23 : (i : ShelfModel.Sample) → q2 (q15.run (q22.run i)) × q4 (q15.run (q22.run i))) (q24 : Rep q22.stage q21 q23) =>
                   have q25 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ (fun i => q2 (q15.run (q22.run i))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx q3 q15) q22) :);
                   have q26 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ z.T _ (fun i => q4 (q15.run (q22.run i))) q25 (Rep.reidx (Rep.reidx q5 q15) q22) :); have q27 := (Transfer.Prog.models_push _
                   (fun ρ => ρ.1.2 × ρ.2) q6 _ q21 _ q23 q26 q24 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 I z.T q21) _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                   (Type 3)) _ q6 _ (fun i => q2 (q15.run (q22.run i)) × q4 (q15.run (q22.run i))) (@Transfer.Prog.models_empty q22.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q26) :); have q30 := (Transfer.Prog.models_push _ (fun ρ =>
                   Type 3) (GermKit.U.standard (Type 3)) _ I _ (fun i => q2 (q15.run (q22.run i))) q29 (Rep.reidx (Rep.reidx q3 q15) q22) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q14 _ q13 _ (fun i => q16
                   (q22.run i)) q30 (Rep.reidx q17 q22) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q6 _ q21 _ q23 q31 q24 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q6 I q13 q21) _ q32 :);
                   (Transfer.tr_eq _ _ (ifst q21) (ieval q13 q21) _ _ q28 q33 :) :); (Transfer.tr_all q6 _ (fun i => ifst i = ieval q13 i) (fun i i_1 => i_1.1 = q16 i i_1) q20 q35 :) :); have q38 := (@Transfer.tr_ex q1 q14 (fun i =>
                   q2 i × q4 i → q2 i) (fun g => ∀ (i : Obj.El q6), ifst i = ieval g i) (fun i g => ∀ (i_1 : q2 i × q4 i), i_1.1 = g i_1) q12 q37 :); have q41 := (fun (q39 : ShelfModel.Sample) => @AutoInt.solve (q2 q39 × q4 q39)
                   (q2 q39) Prod.fst :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q38 q41) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q43 :) :);
                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q45 :)
                 exact AutoInt.of_spec (Transfer.doneClose _ _ q47))) _ (z.rich _ _ (by (set_option backward.isDefEq.respectTransparency false in
                                                                                         rename_i qi1 qi2
                                                                                         let q6 := ProdObj I z.T
                                                                                         let q14 := Arr q6 I
                                                                                         have q47 := fun (q1 : ShelfModel.Stage) => have q45 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 I q2) =>
                                                                                           have q7 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                                                                           have q43 := (fun (q4 : ShelfModel.Sample → Type 3) (q5 : Rep q1 z.T q4) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
                                                                                           (GermKit.U.standard (Type 3)) _ z.T _ q4 q7 q5 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q8 :);
                                                                                           have q10 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ q6 _ (fun i => q2 i × q4 i)
                                                                                           (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ q2 q10 q3 :);
                                                                                           have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q37 := (fun (q13 : Obj.El q14) (q15 : Reidx q1)
                                                                                           (q16 : (i : ShelfModel.Sample) → q2 (q15.run i) × q4 (q15.run i) → q2 (q15.run i)) (q17 : Rep q15.stage q13 q16) =>
                                                                                           have q18 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ (fun i => q2 (q15.run i))
                                                                                           (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q3 q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                                                                                           (Type 3)) _ z.T _ (fun i => q4 (q15.run i)) q18 (Rep.reidx q5 q15) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q19 :);
                                                                                           have q35 := (fun (q21 : Obj.El q6) (q22 : Reidx q15.stage) (q23 : (i : ShelfModel.Sample) → q2 (q15.run (q22.run i)) × q4 (q15.run (q22.run i)))
                                                                                           (q24 : Rep q22.stage q21 q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ (fun i => q2 (q15.run
                                                                                           (q22.run i))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx q3 q15) q22) :); have q26 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                           Type 3) (GermKit.U.standard (Type 3)) _ z.T _ (fun i => q4 (q15.run (q22.run i))) q25 (Rep.reidx (Rep.reidx q5 q15) q22) :);
                                                                                           have q27 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 × ρ.2) q6 _ q21 _ q23 q26 q24 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                           (@ifst._proof_1 I z.T q21) _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ q6 _ (fun i => q2
                                                                                           (q15.run (q22.run i)) × q4 (q15.run (q22.run i))) (@Transfer.Prog.models_empty q22.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q26) :);
                                                                                           have q30 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ (fun i => q2 (q15.run (q22.run i))) q29 (Rep.reidx
                                                                                           (Rep.reidx q3 q15) q22) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q14 _ q13 _ (fun i => q16 (q22.run i)) q30
                                                                                           (Rep.reidx q17 q22) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q6 _ q21 _ q23 q31 q24 :);
                                                                                           have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q6 I q13 q21) _ q32 :); (Transfer.tr_eq _ _ (ifst q21)
                                                                                           (ieval q13 q21) _ _ q28 q33 :) :); (Transfer.tr_all q6 _ (fun i => ifst i = ieval q13 i) (fun i i_1 => i_1.1 = q16 i i_1) q20 q35 :) :);
                                                                                           have q38 := (@Transfer.tr_ex q1 q14 (fun i => q2 i × q4 i → q2 i) (fun g => ∀ (i : Obj.El q6), ifst i = ieval g i) (fun i g =>
                                                                                           ∀ (i_1 : q2 i × q4 i), i_1.1 = g i_1) q12 q37 :); have q41 := (fun (q39 : ShelfModel.Sample) => @AutoInt.solve (q2 q39 × q4 q39)
                                                                                           (q2 q39) Prod.fst :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q38 q41) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4)
                                                                                           (Type 3)) q43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q45 :)
                                                                                         exact AutoInt.of_spec (Transfer.doneClose _ _ q47))) (by 
                                                                         (set_option backward.isDefEq.respectTransparency false in
                                                                          rename_i qi1 qi2
                                                                          let q6 := ProdObj I z.T
                                                                          let q14 := Arr q6 z.T
                                                                          have q47 := fun (q1 : ShelfModel.Stage) => have q45 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 I q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                            Type 3) (GermKit.U.standard (Type 3)) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q43 := (fun (q4 : ShelfModel.Sample → Type 3) (q5 : Rep q1 z.T q4) =>
                                                                            have q8 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ z.T _ q4 q7 q5 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                            ρ.1.2 × ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ q6 _ (fun i => q2 i × q4 i)
                                                                            (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ z.T _ q4 q10 q5 :);
                                                                            have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q37 := (fun (q13 : Obj.El q14) (q15 : Reidx q1)
                                                                            (q16 : (i : ShelfModel.Sample) → q2 (q15.run i) × q4 (q15.run i) → q4 (q15.run i)) (q17 : Rep q15.stage q13 q16) => have q18 := (Transfer.Prog.models_push _
                                                                            (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ (fun i => q2 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q3 q15) :);
                                                                            have q19 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ z.T _ (fun i => q4 (q15.run i)) q18 (Rep.reidx q5 q15) :);
                                                                            have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q19 :); have q35 := (fun (q21 : Obj.El q6) (q22 : Reidx q15.stage)
                                                                            (q23 : (i : ShelfModel.Sample) → q2 (q15.run (q22.run i)) × q4 (q15.run (q22.run i))) (q24 : Rep q22.stage q21 q23) => have q25 := (Transfer.Prog.models_push _
                                                                            (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ (fun i => q2 (q15.run (q22.run i))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx
                                                                            (Rep.reidx q3 q15) q22) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ z.T _ (fun i => q4 (q15.run (q22.run i))) q25
                                                                            (Rep.reidx (Rep.reidx q5 q15) q22) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 × ρ.2) q6 _ q21 _ q23 q26 q24 :);
                                                                            have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 I z.T q21) _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                                                                            (Type 3)) _ q6 _ (fun i => q2 (q15.run (q22.run i)) × q4 (q15.run (q22.run i))) (@Transfer.Prog.models_empty q22.stage)
                                                                            (@Transfer.Prog.rep_readType _ _ _ _ _ q26) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ z.T _ (fun i => q4
                                                                            (q15.run (q22.run i))) q29 (Rep.reidx (Rep.reidx q5 q15) q22) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q14 _ q13 _ (fun i => q16
                                                                            (q22.run i)) q30 (Rep.reidx q17 q22) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q6 _ q21 _ q23 q31 q24 :);
                                                                            have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q6 z.T q13 q21) _ q32 :); (Transfer.tr_eq _ _ (isnd q21) (ieval q13 q21) _ _ q28 q33 :) :);
                                                                            (Transfer.tr_all q6 _ (fun i => isnd i = ieval q13 i) (fun i i_1 => i_1.2 = q16 i i_1) q20 q35 :) :); have q38 := (@Transfer.tr_ex q1 q14 (fun i =>
                                                                            q2 i × q4 i → q4 i) (fun g => ∀ (i : Obj.El q6), isnd i = ieval g i) (fun i g => ∀ (i_1 : q2 i × q4 i), i_1.2 = g i_1) q12 q37 :); have q41 := (fun
                                                                            (q39 : ShelfModel.Sample) => @AutoInt.solve (q2 q39 × q4 q39) (q4 q39) Prod.snd :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q38 q41) :) :);
                                                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q43 :) :);
                                                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q45 :)
                                                                          exact AutoInt.of_spec (Transfer.doneClose _ _ q47)))))
  exact (z.surj i).exists.mp (eq i)

theorem Stocked.penalty (s : Stocked α) (f : ∀ i, α i → G.R) {g : I → G.R}
    (le : ∀ i x, g i ≤ f i x)
    (eq : ∀ i, ∃ x, f i x = g i) (hf : PenaltyOn f) : Penalty g :=
  s.reward (fun i x => -f i x) (fun i x => neg_le_neg (le i x))
    (by simpa only [neg_inj]) hf
end

end OAI.NumberTheory.RankCircuits.NSA
