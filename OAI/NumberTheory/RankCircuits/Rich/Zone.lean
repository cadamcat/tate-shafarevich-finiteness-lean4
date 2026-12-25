-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.Rich.Wealth
public import OAI.NumberTheory.RankCircuits.Rich.Hoist

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX
open NSA
set_option synthInstance.maxSize 4096
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} [C.Wealth] {I : NSA.Obj.{3}}

namespace Zone

variable {A B : I → κ.Wire} {U V : ∀ i, C.Zone (A i)} {W : ∀ i, C.Zone (B i)}
    {f : ∀ i, κ.Arr (A i) (B i)}

theorem rich_petit (ha : Petit A) (hu : Petit U) :
    Richly U := by
  (suffices q0 : ∀ (P : Probe) (r : NSA.Obj.El (Arr P.obj I)) (g : NSA.Obj.El (Arr I P.obj)), Richly fun i => U (ieval r (ieval g i)) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q3 := fun (q1 : NSA.Obj.El I) (q2 : NSA.Obj.El I) => trivial
      have q4 := OnKernel.and (Petit.knotted hu) (OnKernel.all q3)
      have q5 := OnKernel.factor (OnKernel.and (Petit.knotted ha) q4)
      have q24 := fun (q6 : Probe) (q7 : ∃ (u : NSA.Obj.El (Arr q6.obj I)) (r : NSA.Obj.El (Arr I q6.obj)), ∀ (i : NSA.Obj.El I), A (ieval u (ieval r i)) ≍ A i ∧ U (ieval u (ieval r i)) ≍ U i ∧ True) => have q23 := (fun (q8 : NSA.Obj.El
        (Arr q6.obj I)) (q9 : ∃ r, ∀ (i : NSA.Obj.El I), A (ieval q8 (ieval r i)) ≍ A i ∧ U (ieval q8 (ieval r i)) ≍ U i ∧ True) => have q22 := (fun (q10 : NSA.Obj.El (Arr I q6.obj)) (q11 : ∀ (i : NSA.Obj.El I), A (ieval q8
        (ieval q10 i)) ≍ A i ∧ U (ieval q8 (ieval q10 i)) ≍ U i ∧ True) => have q16 := (fun (q12 : (i : NSA.Obj.El I) → C.Zone (A (ieval q8 (ieval q10 i)))) (q13 : (i : NSA.Obj.El I) → C.Zone (A (ieval q8 (ieval q10 i))))
        (q14 : q12 ≍ q13) => @Eq.ndrec ((i : NSA.Obj.El I) → C.Zone (A (ieval q8 (ieval q10 i)))) q12 (fun U' => Richly q12 ≍ Richly U') (@HEq.refl Prop (Richly q12)) q13 (@eq_of_heq _ q12 q13 q14) :); have q18 := (hoistAux (fun
        (q17 : NSA.Obj.El I) => And.left (q11 q17)) :); have q20 := (fun (q19 : NSA.Obj.El I) => And.left (And.right (q11 q19)) :); have q21 := (@Eq.ndrec (NSA.Obj.El I → κ.Wire) (fun i => A (ieval q8 (ieval q10 i))) (fun A' =>
        ∀ (U : (i : NSA.Obj.El I) → C.Zone (A (ieval q8 (ieval q10 i)))) (U' : (i : NSA.Obj.El I) → C.Zone (A' i)), U ≍ U' → Richly U ≍ Richly U') q16 A (eq_of_heq q18) (fun i => U (ieval q8 (ieval q10 i))) U (hoistAux q20) :); (Eq.mp
        (eq_of_heq q21) (q0 q6 q8 q10) :) :); (@Exists.casesOn _ _ (fun x => Richly U) q9 q22 :) :); (@Exists.casesOn _ _ (fun x => Richly U) q7 q23 :)
      exact @Exists.casesOn _ _ (fun x => Richly U) q5 q24); intro P r g)
  have h : Richly (fun j => U (r j)) :=
    rich_zone_iff.mpr ⟨by (set_option backward.isDefEq.respectTransparency false in
                           have q1 := @RichMeta.boxed_read _ _ _ _ _ _ (@ieval._proof_1 P.obj I r) (@RichMeta.internal_push _ _ _ _ _ _ (@isInternal_const _ _ _) (@IsInternal.boxed _ _ _ (@IsInternal.id _)))
                           exact Petit.pull ha _ (@Boxed.internal _ _ (ieval r) q1)), (Wealth.probe (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                         exact fun (q1 : Probe) => have q7 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj))
                                                                                                           (q4 : NSA.Obj.El q2.obj → NSA.Obj.El P.obj) (q5 : Plot q4) => Plot.app (Petit.legal ha q2) (Plot.app
                                                                                                           (@legal_ieval_const P.obj I r q2) q5) :);
                                                                                                           (@plot_fun q1 (fun i => NSA.Obj.El P.obj) (fun i x => κ.Wire) (internalSpace Dyn) (internalSpace Dyn) (fun i =>
                                                                                                              instLawElInternalSpaceDyn P.obj) (fun i x => κ.wireLaw) (fun i i_1 => A (ieval r i_1)) q7 :)))).mpr (by 
                                                                 (set_option backward.isDefEq.respectTransparency false in
                                                                  exact fun (q1 : Probe) => have q7 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El P.obj) (q5 : Plot q4) => Plot.app
                                                                    (Petit.legal hu q2) (Plot.app (@legal_ieval_const P.obj I r q2) q5) :);
                                                                    (@plot_fun q1 (fun i => NSA.Obj.El P.obj) (fun i x => C.Zone (A (ieval r x))) (internalSpace Dyn) C.zoneSpace (fun i => instLawElInternalSpaceDyn P.obj) (fun i x =>
                                                                       C.zoneLaw (A (ieval r x))) (fun i j => U (ieval r j)) q7 :)))⟩
  exact h.pull (hf := by (set_option backward.isDefEq.respectTransparency false in
               have q45 := fun (q1 : ShelfModel.Stage) => have q43 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 I q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ q2
                 (@Transfer.Prog.models_empty q1) q3 :); have q41 := (fun (q4 : ShelfModel.Sample → Type 3) (q5 : Rep q1 P.obj q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                 (Type 3)) _ P.obj _ q4 q6 q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q40 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q2 (q9.run i) → q4 (q9.run i))
                 (q11 : Rep q9.stage g q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :);
                 have q13 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => q4 (q9.run i)) q12 (Rep.reidx q5 q9) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ =>
                 ρ.1.2 → ρ.2) _ _ q13 :); have q34 := (fun (q15 : NSA.Obj.El (Arr I P.obj)) (q16 : Reidx q9.stage) (q17 : (i : ShelfModel.Sample) → q2 (q9.run (q16.run i)) → q4 (q9.run (q16.run i))) (q18 : Rep q16.stage q15 q17) =>
                 have q32 := (fun (q19 : NSA.Obj.El I) (q20 : Reidx q16.stage) (q21 : (i : ShelfModel.Sample) → q2 (q9.run (q16.run (q20.run i)))) (q22 : Rep q20.stage q19 q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
                 (GermKit.U.standard (Type 3)) _ I _ (fun i => q2 (q9.run (q16.run (q20.run i)))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q16) q20) :); have q24 := (Transfer.Prog.models_push _
                 (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => q4 (q9.run (q16.run (q20.run i)))) q23 (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q16) q20) :); have q25 := (Transfer.Prog.models_push _ (fun ρ =>
                 ρ.1.2 → ρ.2) (Arr I P.obj) _ g _ (fun i => q10 (q16.run (q20.run i))) q24 (Rep.reidx (Rep.reidx q11 q16) q20) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q19 _ q21 q25 q22 :);
                 have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I P.obj g q19) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I P.obj) _ q15 _ (fun i => q17 (q20.run i)) q24
                 (@Rep.reidx _ _ _ q15 q17 q18 q20) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q19 _ q21 q28 q22 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I P.obj q15 q19) _ q29 :);
                 (Transfer.tr_eq _ _ (ieval g q19) (ieval q15 q19) _ _ q27 q30 :) :); (Transfer.tr_all _ _ (fun i => ieval g i = ieval q15 i) (fun i i_1 => q10 (q16.run i) i_1 = q17 i i_1) (Rep.reidx (Rep.reidx q3 q9) q16) q32 :) :);
                 have q35 := (@Transfer.tr_ex q9.stage (Arr I P.obj) (fun i => q2 (q9.run i) → q4 (q9.run i)) (fun g_1 => ∀ (i : NSA.Obj.El I), ieval g i = ieval g_1 i) (fun i g => ∀ (i_1 : q2 (q9.run i)), q10 i i_1 = g i_1) q14 q34 :);
                 have q38 := (fun (q36 : ShelfModel.Sample) => @AutoInt.solve (q2 (q9.run q36)) (q4 (q9.run q36)) (q10 q36) :); (Transfer.doneBase q9.stage _ (Transfer.finish _ _ q35 q38) :) :); (Transfer.discharge _ _
                 (Arr I P.obj) _ _ q8 q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q41 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q43 :)
               exact AutoInt.of_spec (Transfer.doneClose _ _ q45))) g

theorem twoway_dim (hu : Richly U) : TwoWay (fun i => (U i).dim) := by
  obtain ⟨ha,hu⟩ := rich_zone_iff.mp hu
  revert U
  (suffices q0 : ∀ (P : Probe) (r : NSA.Obj.El (Arr P.obj I)) (g : NSA.Obj.El (Arr I P.obj)) {U : (i : NSA.Obj.El I) → C.Zone (A (ieval r (ieval g i)))}, Richly U → C.rplot U → TwoWay fun i => dim (U i) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q3 := fun (q1 : NSA.Obj.El I) (q2 : NSA.Obj.El I) => trivial
      have q4 := OnKernel.and (Petit.knotted ha) (OnKernel.all q3)
      have q18 := fun (q5 : Probe) (q6 : ∃ (u : NSA.Obj.El (Arr q5.obj I)) (r : NSA.Obj.El (Arr I q5.obj)), ∀ (i : NSA.Obj.El I), A (ieval u (ieval r i)) ≍ A i ∧ True) => have q16 := (fun (q7 : NSA.Obj.El (Arr q5.obj I))
        (q8 : ∃ r, ∀ (i : NSA.Obj.El I), A (ieval q7 (ieval r i)) ≍ A i ∧ True) => have q14 := (fun (q9 : NSA.Obj.El (Arr I q5.obj)) (q10 : ∀ (i : NSA.Obj.El I), A (ieval q7 (ieval q9 i)) ≍ A i ∧ True) => have q12 := (hoistAux (fun
        (q11 : NSA.Obj.El I) => And.left (q10 q11)) :); have q13 := (@Eq.ndrec (NSA.Obj.El I → κ.Wire) (fun i => A (ieval q7 (ieval q9 i))) (fun A' => (∀ {U : (i : NSA.Obj.El I) → C.Zone (A (ieval q7
        (ieval q9 i)))}, Richly U → C.rplot U → TwoWay fun i => dim (U i)) ≍ ∀ {U : (i : NSA.Obj.El I) → C.Zone (A' i)}, Richly U → C.rplot U → TwoWay fun i => dim (U i)) (@HEq.refl Prop _) A (eq_of_heq q12) :); (@Eq.mp _ _ (eq_of_heq q13)
        (@q0 q5 q7 q9) :) :); have q15 := (@Exists.casesOn _ _ (fun x => ∀ {U : (i : NSA.Obj.El I) → C.Zone (A i)}, Richly U → C.rplot U → TwoWay fun i => dim (U i)) q8 q14 :); (@q15 :) :); have q17 := (@Exists.casesOn _ _ (fun x =>
        ∀ {U : (i : NSA.Obj.El I) → C.Zone (A i)}, Richly U → C.rplot U → TwoWay fun i => dim (U i)) q6 q16 :); (@q17 :)
      have q19 := @Exists.casesOn _ _ (fun x => ∀ {U : (i : NSA.Obj.El I) → C.Zone (A i)}, Richly U → C.rplot U → TwoWay fun i => dim (U i)) (OnKernel.factor q4) q18
      exact @q19); intro P r g)
  exact fun _ h => Wealth.length (a := fun j => A (r j)) g (by (set_option backward.isDefEq.respectTransparency false in
                                                                have q1 := @RichMeta.boxed_read _ _ _ _ _ _ (@ieval._proof_1 I P.obj g) (@RichMeta.internal_push I _ _ _ _ _ (@isInternal_const I _ _) (@IsInternal.boxed I I _
                                                                  (@IsInternal.id I)))
                                                                exact @Boxed.internal _ _ (ieval g) q1)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                              exact fun (q1 : Probe) => have q7 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj))
                                                                                                                (q4 : NSA.Obj.El q2.obj → NSA.Obj.El P.obj) (q5 : Plot q4) => Plot.app (Petit.legal ha q2) (Plot.app
                                                                                                                (@legal_ieval_const P.obj I r q2) q5) :);
                                                                                                                (@plot_fun q1 (fun i => NSA.Obj.El P.obj) (fun i x => κ.Wire) (internalSpace Dyn) (internalSpace Dyn) (fun i =>
                                                                                                                   instLawElInternalSpaceDyn P.obj) (fun i x => κ.wireLaw) (fun i j => A (ieval r j)) q7 :))) h

theorem rich_prod (hu : Richly U) (hw : Richly W) :
    Richly (fun i => (U i).prod (W i)) := by
  obtain ⟨ha,hu⟩ := rich_zone_iff.mp hu
  obtain ⟨hb,hw⟩ := rich_zone_iff.mp hw
  refine rich_zone_iff.mpr ⟨by (set_option backward.isDefEq.respectTransparency false in
                                have q11 := fun (q1 : NSA.Obj.El I) (q2 : NSA.Obj.El I) (q3 : A q1 ≍ A q2) (q4 : B q1 ≍ B q2) => have q9 := (fun (q5 : κ.Wire) (q6 : κ.Wire) (q7 : q5 = q6) => @Eq.ndrec _ q5 (fun a' => Knobs.prod
                                  (A q1) q5 ≍ Knobs.prod (A q1) a') (@HEq.refl κ.Wire (Knobs.prod (A q1) q5)) q6 q7 :);
                                  (@Eq.ndrec κ.Wire (A q1) (fun a' => ∀ (a a'_1 : κ.Wire), a = a'_1 → Knobs.prod (A q1) a ≍ Knobs.prod a' a'_1) q9 (A q2) (eq_of_heq q3) (B q1) (B q2) (eq_of_heq q4) :)
                                have q12 := RichMeta.Knot.plug (OnKernel.all q11) (Petit.knotted ha)
                                have q22 := fun (q13 : Probe) => have q20 := (fun (q14 : Probe) (q15 : NSA.Obj.El (Arr q14.obj q13.obj)) (q16 : NSA.Obj.El q14.obj → NSA.Obj.El I) (q17 : Plot q16) => have q18 := (@Knobs.Coherent.legal_prod _
                                  (@Sig.coherent G κ) q14 :); (Plot.app (Plot.app q18 (Plot.app (Petit.legal ha q14) q17)) (Plot.app (Petit.legal hb q14) q17) :) :);
                                  (@plot_fun q13 (fun i => NSA.Obj.El I) (fun i x => κ.Wire) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn I) (fun i x => κ.wireLaw) (fun i i_1 => Knobs.prod (A i_1)
                                     (B i_1)) q20 :)
                                exact Petit.of_knotted (RichMeta.Knot.plug q12 (Petit.knotted hb)) q22),?_⟩
  revert U W
  (suffices q0 : ∀ (P : Probe) (r : NSA.Obj.El (Arr P.obj I)) (g : NSA.Obj.El (Arr I P.obj)) {U : (i : NSA.Obj.El I) → C.Zone (A (ieval r (ieval g i)))} {W : (i : NSA.Obj.El I) → C.Zone (B (ieval r
     (ieval g i)))}, Richly U → Richly W → C.rplot U → C.rplot W → C.rplot fun i => prod (U i) (W i) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q3 := fun (q1 : NSA.Obj.El I) (q2 : NSA.Obj.El I) => trivial
      have q4 := OnKernel.and (Petit.knotted hb) (OnKernel.all q3)
      have q5 := OnKernel.factor (OnKernel.and (Petit.knotted ha) q4)
      have q26 := fun (q6 : Probe) (q7 : ∃ (u : NSA.Obj.El (Arr q6.obj I)) (r : NSA.Obj.El (Arr I q6.obj)), ∀ (i : NSA.Obj.El I), A (ieval u (ieval r i)) ≍ A i ∧ B (ieval u (ieval r i)) ≍ B i ∧ True) => have q24 := (fun (q8 : NSA.Obj.El
        (Arr q6.obj I)) (q9 : ∃ r, ∀ (i : NSA.Obj.El I), A (ieval q8 (ieval r i)) ≍ A i ∧ B (ieval q8 (ieval r i)) ≍ B i ∧ True) => have q22 := (fun (q10 : NSA.Obj.El (Arr I q6.obj)) (q11 : ∀ (i : NSA.Obj.El I), A (ieval q8
        (ieval q10 i)) ≍ A i ∧ B (ieval q8 (ieval q10 i)) ≍ B i ∧ True) => have q16 := (fun (q12 : NSA.Obj.El I → κ.Wire) (q13 : NSA.Obj.El I → κ.Wire) (q14 : q12 = q13) => @Eq.ndrec (NSA.Obj.El I → κ.Wire) q12 (fun B' =>
        (∀ {U : (i : NSA.Obj.El I) → C.Zone (A (ieval q8 (ieval q10 i)))} {W : (i : NSA.Obj.El I) → C.Zone (q12 i)}, Richly U → Richly W → C.rplot U → C.rplot W → C.rplot fun i => prod (U i) (W i)) ≍ ∀ {U : (i : NSA.Obj.El I) → C.Zone (A
        (ieval q8 (ieval q10 i)))} {W : (i : NSA.Obj.El I) → C.Zone (B' i)}, Richly U → Richly W → C.rplot U → C.rplot W → C.rplot fun i => prod (U i) (W i)) (@HEq.refl Prop _) q13 q14 :); have q18 := (hoistAux (fun (q17 : NSA.Obj.El I) =>
        And.left (q11 q17)) :); have q20 := (fun (q19 : NSA.Obj.El I) => And.left (And.right (q11 q19)) :); have q21 := (@Eq.ndrec (NSA.Obj.El I → κ.Wire) (fun i => A (ieval q8 (ieval q10 i))) (fun A' =>
        ∀ (B B' : NSA.Obj.El I → κ.Wire), B = B' → (∀ {U : (i : NSA.Obj.El I) → C.Zone (A (ieval q8 (ieval q10 i)))} {W : (i : NSA.Obj.El I) → C.Zone (B i)}, Richly U → Richly W → C.rplot U → C.rplot W → C.rplot fun i => prod (U i)
        (W i)) ≍ ∀ {U : (i : NSA.Obj.El I) → C.Zone (A' i)} {W : (i : NSA.Obj.El I) → C.Zone (B' i)}, Richly U → Richly W → C.rplot U → C.rplot W → C.rplot fun i => prod (U i) (W i)) q16 A (eq_of_heq q18) (fun i => B (ieval q8
        (ieval q10 i))) B (eq_of_heq (hoistAux q20)) :); (@Eq.mp _ _ (eq_of_heq q21) (@q0 q6 q8 q10) :) :); have q23 := (@Exists.casesOn _ _ (fun x =>
        ∀ {U : (i : NSA.Obj.El I) → C.Zone (A i)} {W : (i : NSA.Obj.El I) → C.Zone (B i)}, Richly U → Richly W → C.rplot U → C.rplot W → C.rplot fun i => prod (U i) (W i)) q9 q22 :); (@q23 :) :); have q25 := (@Exists.casesOn _ _ (fun x =>
        ∀ {U : (i : NSA.Obj.El I) → C.Zone (A i)} {W : (i : NSA.Obj.El I) → C.Zone (B i)}, Richly U → Richly W → C.rplot U → C.rplot W → C.rplot fun i => prod (U i) (W i)) q7 q24 :); (@q25 :)
      have q27 := @Exists.casesOn _ _ (fun x => ∀ {U : (i : NSA.Obj.El I) → C.Zone (A i)} {W : (i : NSA.Obj.El I) → C.Zone (B i)}, Richly U → Richly W → C.rplot U → C.rplot W → C.rplot fun i => prod (U i) (W i)) q5 q26
      exact @q27); intro P r g)
  intros
  exact Wealth.prod (a := fun j => A (r j)) (b := fun j => B (r j))
    g (by (set_option backward.isDefEq.respectTransparency false in
           have q1 := @RichMeta.boxed_read _ _ _ _ _ _ (@ieval._proof_1 I P.obj g) (@RichMeta.internal_push I _ _ _ _ _ (@isInternal_const I _ _) (@IsInternal.boxed I I _ (@IsInternal.id I)))
           exact @Boxed.internal _ _ (ieval g) q1)) (by (set_option backward.isDefEq.respectTransparency false in
                                                         exact fun (q1 : Probe) => have q7 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El P.obj) (q5 : Plot q4) => Plot.app (Petit.legal ha q2)
                                                           (Plot.app (@legal_ieval_const P.obj I r q2) q5) :); (@plot_fun q1 (fun i => NSA.Obj.El P.obj) (fun i x => κ.Wire) (internalSpace Dyn) (internalSpace Dyn) (fun i =>
                                                                                                                  instLawElInternalSpaceDyn P.obj) (fun i x => κ.wireLaw) (fun i j => A (ieval r j)) q7 :))) (by 
                              (set_option backward.isDefEq.respectTransparency false in
                               exact fun (q1 : Probe) => have q7 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El P.obj) (q5 : Plot q4) => Plot.app (Petit.legal hb q2) (Plot.app
                                 (@legal_ieval_const P.obj I r q2) q5) :); (@plot_fun q1 (fun i => NSA.Obj.El P.obj) (fun i x => κ.Wire) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn P.obj) (fun i x =>
                                                                              κ.wireLaw) (fun i j => B (ieval r j)) q7 :))) (by assumption) (by assumption)

theorem rich_both (hu : Richly U) (hb : Petit B) (hf : Petit f) :
    Richly (fun i => (U i).image (f i)) ∧ Richly (fun i => (U i).ker (f i)) := by
  obtain ⟨ha,h⟩ := rich_zone_iff.mp hu
  rw [rich_zone_iff,rich_zone_iff]
  simp only [ha,hb,true_and]
  clear hu
  revert U
  (suffices q0 : ∀ (P : Probe) (r : NSA.Obj.El (Arr P.obj I)) (g : NSA.Obj.El (Arr I P.obj)) {U : (i : NSA.Obj.El I) → C.Zone (A (ieval r (ieval g i)))}, C.rplot U → (C.rplot fun i => image (U i) (f (ieval r (ieval g i)))) ∧ C.rplot
     fun i => ker (U i) (f (ieval r (ieval g i))) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q3 := fun (q1 : NSA.Obj.El I) (q2 : NSA.Obj.El I) => trivial
      have q4 := OnKernel.and (Petit.knotted hf) (OnKernel.all q3)
      have q5 := OnKernel.and (Petit.knotted ha) (OnKernel.and (Petit.knotted hb) q4)
      have q33 := fun (q6 : Probe) (q7 : ∃ (u : NSA.Obj.El (Arr q6.obj I)) (r : NSA.Obj.El (Arr I q6.obj)), ∀ (i : NSA.Obj.El I), A (ieval u (ieval r i)) ≍ A i ∧ B (ieval u (ieval r i)) ≍ B i ∧ f (ieval u (ieval r i)) ≍ f i ∧ True) =>
        have q31 := (fun (q8 : NSA.Obj.El (Arr q6.obj I)) (q9 : ∃ r, ∀ (i : NSA.Obj.El I), A (ieval q8 (ieval r i)) ≍ A i ∧ B (ieval q8 (ieval r i)) ≍ B i ∧ f (ieval q8 (ieval r i)) ≍ f i ∧ True) => have q29 := (fun (q10 : NSA.Obj.El
        (Arr I q6.obj)) (q11 : ∀ (i : NSA.Obj.El I), A (ieval q8 (ieval q10 i)) ≍ A i ∧ B (ieval q8 (ieval q10 i)) ≍ B i ∧ f (ieval q8 (ieval q10 i)) ≍ f i ∧ True) => have q21 := (fun (q12 : NSA.Obj.El I → κ.Wire)
        (q13 : NSA.Obj.El I → κ.Wire) (q14 : q12 = q13) => have q19 := (fun (q15 : (i : NSA.Obj.El I) → κ.Arr (A (ieval q8 (ieval q10 i))) (q12 i)) (q16 : (i : NSA.Obj.El I) → κ.Arr (A (ieval q8 (ieval q10 i))) (q12 i)) (q17 : q15 ≍ q16) =>
        @Eq.ndrec ((i : NSA.Obj.El I) → κ.Arr (A (ieval q8 (ieval q10 i))) (q12 i)) q15 (fun f' => (∀ {U : (i : NSA.Obj.El I) → C.Zone (A (ieval q8 (ieval q10 i)))}, C.rplot U → (C.rplot fun i => image (U i) (q15 i)) ∧ C.rplot fun i => ker
        (U i) (q15 i)) ≍ ∀ {U : (i : NSA.Obj.El I) → C.Zone (A (ieval q8 (ieval q10 i)))}, C.rplot U → (C.rplot fun i => image (U i) (f' i)) ∧ C.rplot fun i => ker (U i) (f' i)) (@HEq.refl Prop _) q16 (@eq_of_heq _ q15 q16 q17) :);
        (@Eq.ndrec (NSA.Obj.El I → κ.Wire) q12 (fun B' => ∀ (f : (i : NSA.Obj.El I) → κ.Arr (A (ieval q8 (ieval q10 i))) (q12 i)) (f' : (i : NSA.Obj.El I) → κ.Arr (A (ieval q8 (ieval q10 i)))
        (B' i)), f ≍ f' → (∀ {U : (i : NSA.Obj.El I) → C.Zone (A (ieval q8 (ieval q10 i)))}, C.rplot U → (C.rplot fun i => image (U i) (f i)) ∧ C.rplot fun i => ker (U i) (f i)) ≍ ∀ {U : (i : NSA.Obj.El I) → C.Zone (A (ieval q8
        (ieval q10 i)))}, C.rplot U → (C.rplot fun i => image (U i) (f' i)) ∧ C.rplot fun i => ker (U i) (f' i)) q19 q13 q14 :) :); have q23 := (hoistAux (fun (q22 : NSA.Obj.El I) => And.left (q11 q22)) :); have q25 := (fun
        (q24 : NSA.Obj.El I) => And.left (And.right (q11 q24)) :); have q27 := (fun (q26 : NSA.Obj.El I) => And.left (And.right (And.right (q11 q26))) :); have q28 := (@Eq.ndrec (NSA.Obj.El I → κ.Wire) (fun i => A (ieval q8 (ieval q10 i)))
        (fun A' => ∀ (B B' : NSA.Obj.El I → κ.Wire), B = B' → ∀ (f : (i : NSA.Obj.El I) → κ.Arr (A (ieval q8 (ieval q10 i))) (B i)) (f' : (i : NSA.Obj.El I) → κ.Arr (A' i) (B' i)), f ≍ f' → (∀ {U : (i : NSA.Obj.El I) → C.Zone (A (ieval q8
        (ieval q10 i)))}, C.rplot U → (C.rplot fun i => image (U i) (f i)) ∧ C.rplot fun i => ker (U i) (f i)) ≍ ∀ {U : (i : NSA.Obj.El I) → C.Zone (A' i)}, C.rplot U → (C.rplot fun i => image (U i) (f' i)) ∧ C.rplot fun i => ker (U i)
        (f' i)) q21 A (eq_of_heq q23) (fun i => B (ieval q8 (ieval q10 i))) B (eq_of_heq (hoistAux q25)) (fun i => f (ieval q8 (ieval q10 i))) f (hoistAux q27) :); (@Eq.mp _ _ (eq_of_heq q28) (@q0 q6 q8 q10) :) :);
        have q30 := (@Exists.casesOn _ _ (fun x => ∀ {U : (i : NSA.Obj.El I) → C.Zone (A i)}, C.rplot U → (C.rplot fun i => image (U i) (f i)) ∧ C.rplot fun i => ker (U i) (f i)) q9 q29 :); (@q30 :) :); have q32 := (@Exists.casesOn _ _
        (fun x => ∀ {U : (i : NSA.Obj.El I) → C.Zone (A i)}, C.rplot U → (C.rplot fun i => image (U i) (f i)) ∧ C.rplot fun i => ker (U i) (f i)) q7 q31 :); (@q32 :)
      have q34 := @Exists.casesOn _ _ (fun x => ∀ {U : (i : NSA.Obj.El I) → C.Zone (A i)}, C.rplot U → (C.rplot fun i => image (U i) (f i)) ∧ C.rplot fun i => ker (U i) (f i)) (OnKernel.factor q5) q33
      exact @q34); intro P r g)
  exact fun {_} h => Wealth.imageKer g (fun j => f (r j))
    (by (set_option backward.isDefEq.respectTransparency false in
         have q1 := @RichMeta.boxed_read _ _ _ _ _ _ (@ieval._proof_1 I P.obj g) (@RichMeta.internal_push I _ _ _ _ _ (@isInternal_const I _ _) (@IsInternal.boxed I I _ (@IsInternal.id I)))
         exact @Boxed.internal _ _ (ieval g) q1)) (by (set_option backward.isDefEq.respectTransparency false in
                                                       exact fun (q1 : Probe) => have q7 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El P.obj) (q5 : Plot q4) => Plot.app (Petit.legal ha q2)
                                                         (Plot.app (@legal_ieval_const P.obj I r q2) q5) :); (@plot_fun q1 (fun i => NSA.Obj.El P.obj) (fun i x => κ.Wire) (internalSpace Dyn) (internalSpace Dyn) (fun i =>
                                                                                                                instLawElInternalSpaceDyn P.obj) (fun i x => κ.wireLaw) (fun i j => A (ieval r j)) q7 :))) (by 
                            (set_option backward.isDefEq.respectTransparency false in
                             exact fun (q1 : Probe) => have q7 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El P.obj) (q5 : Plot q4) => Plot.app (Petit.legal hb q2) (Plot.app
                               (@legal_ieval_const P.obj I r q2) q5) :); (@plot_fun q1 (fun i => NSA.Obj.El P.obj) (fun i x => κ.Wire) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn P.obj) (fun i x => κ.wireLaw)
                                                                            (fun i j => B (ieval r j)) q7 :))) (by 
                                      (set_option backward.isDefEq.respectTransparency false in
                                       exact fun (q1 : Probe) => have q7 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El P.obj) (q5 : Plot q4) => Plot.app (Petit.legal hf q2) (Plot.app
                                         (@legal_ieval_const P.obj I r q2) q5) :); (@plot_fun q1 (fun i => NSA.Obj.El P.obj) (fun i x => κ.Arr (A (ieval r x)) (B (ieval r x))) (internalSpace Dyn) (internalSpace Dyn) (fun i =>
                                                                                      instLawElInternalSpaceDyn P.obj) (fun i x => κ.arrLaw (A (ieval r x)) (B (ieval r x))) (fun i j => f (ieval r j)) q7 :))) h

theorem rich_image (hu : Richly U) (hb : Petit B) (hf : Petit f) :
    Richly (fun i => (U i).image (f i)) := (rich_both hu hb hf).1

theorem rich_ker (hu : Richly U) (hb : Petit B) (hf : Petit f) :
    Richly (fun i => (U i).ker (f i)) := (rich_both hu hb hf).2

theorem rich_inf (hu : Richly U) (hv : Richly V) :
    Richly (fun i => U i ⊓ V i) := by
  have := (rich_zone_iff.mp hu).1
  change Richly (fun i => (((U i).prod (V i)).ker (Knobs.sub _)).image (Knobs.fst ..))
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q6 := fun (q1 : NSA.Obj.El I) (q2 : NSA.Obj.El I) (q3 : A q1 ≍ A q2) => have q4 := (@HEq.refl (κ.Arr (Knobs.prod (A q1) (A q1)) (A q1)) (Knobs.sub (A q1)) :);
     (@Eq.ndrec κ.Wire (A q1) (fun A' => Knobs.sub (A q1) ≍ Knobs.sub A') q4 (A q2) (eq_of_heq q3) :)
   have q7 := RichMeta.Knot.plug (OnKernel.all q6) (Petit.knotted this)
   have q16 := fun (q8 : Probe) => have q14 := (fun (q9 : Probe) (q10 : NSA.Obj.El (Arr q9.obj q8.obj)) (q11 : NSA.Obj.El q9.obj → NSA.Obj.El I) (q12 : Plot q11) => Plot.app (@Knobs.legal_sub _ (@Sig.coherent G κ) q9) (Plot.app
     (Petit.legal this q9) q12) :); (@plot_fun q8 (fun i => NSA.Obj.El I) (fun i x => κ.Arr (Knobs.prod (A x) (A x)) (A x)) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn I) (fun i x => κ.arrLaw (Knobs.prod
                                       (A x) (A x)) (A x)) (fun i i_1 => Knobs.sub (A i_1)) q14 :)
   have q17 := @rich_ker _ _ _ qi1 _ _ _ _ _ (@rich_prod _ _ _ qi1 _ _ _ _ _ hu hv) this (Petit.of_knotted q7 q16)
   have q28 := fun (q18 : NSA.Obj.El I) (q19 : NSA.Obj.El I) (q20 : A q18 ≍ A q19) => have q26 := (fun (q21 : κ.Wire) (q22 : κ.Wire) (q23 : q21 = q22) => have q24 := (@HEq.refl (κ.Arr (Knobs.prod (A q18) q21) (A q18)) (Knobs.fst
     (A q18) q21) :); (@Eq.ndrec κ.Wire q21 (fun B' => Knobs.fst (A q18) q21 ≍ Knobs.fst (A q18) B') q24 q22 q23 :) :);
     (@Eq.ndrec κ.Wire (A q18) (fun A' => ∀ (B B' : κ.Wire), B = B' → Knobs.fst (A q18) B ≍ Knobs.fst A' B') q26 (A q19) (eq_of_heq q20) (A q18) (A q19) (eq_of_heq q20) :)
   have q29 := RichMeta.Knot.plug (OnKernel.all q28) (Petit.knotted this)
   have q40 := fun (q30 : Probe) => have q38 := (fun (q31 : Probe) (q32 : NSA.Obj.El (Arr q31.obj q30.obj)) (q33 : NSA.Obj.El q31.obj → NSA.Obj.El I) (q34 : Plot q33) => have q35 := (@Knobs.Coherent.legal_fst _ (@Sig.coherent G κ) q31 :);
     have q36 := (Plot.app q35 (Plot.app (Petit.legal this q31) q34) :); (Plot.app q36 (Plot.app (Petit.legal this q31) q34) :) :);
     (@plot_fun q30 (fun i => NSA.Obj.El I) (fun i x => κ.Arr (Knobs.prod (A x) (A x)) (A x)) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn I) (fun i x => κ.arrLaw (Knobs.prod (A x) (A x)) (A x)) (fun i i_1 =>
        Knobs.fst (A i_1) (A i_1)) q38 :)
   exact @rich_image _ _ _ qi1 _ _ _ _ _ q17 this (Petit.of_knotted q29 q40))

theorem rich_sup (hu : Richly U) (hv : Richly V) :
    Richly (fun i => U i ⊔ V i) := by
  have := (rich_zone_iff.mp hu).1
  change Richly (fun i => ((U i).prod (V i)).image (Knobs.add _))
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q6 := fun (q1 : NSA.Obj.El I) (q2 : NSA.Obj.El I) (q3 : A q1 ≍ A q2) => have q4 := (@HEq.refl (κ.Arr (Knobs.prod (A q1) (A q1)) (A q1)) (Knobs.add (A q1)) :);
     (@Eq.ndrec κ.Wire (A q1) (fun A' => Knobs.add (A q1) ≍ Knobs.add A') q4 (A q2) (eq_of_heq q3) :)
   have q7 := RichMeta.Knot.plug (OnKernel.all q6) (Petit.knotted this)
   have q16 := fun (q8 : Probe) => have q14 := (fun (q9 : Probe) (q10 : NSA.Obj.El (Arr q9.obj q8.obj)) (q11 : NSA.Obj.El q9.obj → NSA.Obj.El I) (q12 : Plot q11) => Plot.app (@Knobs.legal_add _ (@Sig.coherent G κ) q9) (Plot.app
     (Petit.legal this q9) q12) :); (@plot_fun q8 (fun i => NSA.Obj.El I) (fun i x => κ.Arr (Knobs.prod (A x) (A x)) (A x)) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn I) (fun i x => κ.arrLaw (Knobs.prod
                                       (A x) (A x)) (A x)) (fun i i_1 => Knobs.add (A i_1)) q14 :)
   exact @rich_image _ _ _ qi1 _ _ _ _ _ (@rich_prod _ _ _ qi1 _ _ _ _ _ hu hv) this (Petit.of_knotted q7 q16))

theorem rich_whereIn (hu : Richly U) (hw : Richly W) (hf : Petit f) :
    Richly (fun i => (U i).whereIn (f i) (W i)) := by
  have ha := (rich_zone_iff.mp hu).1
  have hb := (rich_zone_iff.mp hw).1
  unfold whereIn
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q34 := fun (q1 : NSA.Obj.El I) (q2 : NSA.Obj.El I) (q3 : κ.Arr (Knobs.prod (A q1) (B q1)) (B q1) ≍ κ.Arr (Knobs.prod (A q2) (B q2)) (B q2)) (q4 : HEq (α := HSub (κ.Arr (Knobs.prod (A q1) (B q1)) (B q1)) (κ.Arr (Knobs.prod (A q1)
     (B q1)) (B q1)) (κ.Arr (Knobs.prod (A q1) (B q1)) (B q1))) instHSub (β := HSub (κ.Arr (Knobs.prod (A q2) (B q2)) (B q2)) (κ.Arr (Knobs.prod (A q2) (B q2)) (B q2)) (κ.Arr (Knobs.prod (A q2) (B q2)) (B q2))) instHSub)
     (q5 : Knobs.Arr.comp (f q1) (Knobs.fst (A q1) (B q1)) ≍ Knobs.Arr.comp (f q2) (Knobs.fst (A q2) (B q2))) (q6 : Knobs.snd (A q1) (B q1) ≍ Knobs.snd (A q2) (B q2)) => have q32 := (fun (q7 : Type) (q8 : Type) (q9 : q7 = q8) =>
     have q30 := (fun (q10 : Type) (q11 : Type) (q12 : q10 = q11) => have q28 := (fun (q13 : HSub (κ.Arr (Knobs.prod (A q1) (B q1)) (B q1)) q7 q10) (q14 : HSub (κ.Arr (Knobs.prod (A q1) (B q1)) (B q1)) q7 q10) (q15 : q13 ≍ q14) =>
     have q26 := (fun (q16 : κ.Arr (Knobs.prod (A q1) (B q1)) (B q1)) (q17 : κ.Arr (Knobs.prod (A q1) (B q1)) (B q1)) (q18 : q16 ≍ q17) => have q24 := (fun (q19 : q7) (q20 : q7) (q21 : q19 ≍ q20) => have q22 := (@HEq.refl q10 (@HSub.hSub
     (κ.Arr (Knobs.prod (A q1) (B q1)) (B q1)) q7 q10 q13 q16 q19) :); (@Eq.ndrec q7 q19 (fun (x38 : q7) => @HEq q10 (@HSub.hSub (κ.Arr (Knobs.prod (A q1) (B q1)) (B q1)) q7 q10 q13 q16 q19) q10 (@HSub.hSub (κ.Arr (Knobs.prod (A q1) (B q1))
     (B q1)) q7 q10 q13 q16 x38)) q22 q20 (eq_of_heq q21) :) :); (@Eq.ndrec _ _ (fun (x35 : κ.Arr (Knobs.prod (A q1) (B q1)) (B q1)) => ∀ (x36 : q7), ∀ (x37 : q7), (x36 ≍ x37) → @HEq q10 (@HSub.hSub (κ.Arr (Knobs.prod (A q1) (B q1))
     (B q1)) q7 q10 q13 q16 x36) q10 (@HSub.hSub (κ.Arr (Knobs.prod (A q1) (B q1)) (B q1)) q7 q10 q13 x35 x37)) q24 _ (eq_of_heq q18) :) :); (@Eq.ndrec _ _ (fun (self' : HSub (κ.Arr (Knobs.prod (A q1) (B q1)) (B q1)) q7 q10) =>
     ∀ (x33 : κ.Arr (Knobs.prod (A q1) (B q1)) (B q1)), ∀ (x34 : κ.Arr (Knobs.prod (A q1) (B q1)) (B q1)), (x33 ≍ x34) → ∀ (x36 : q7), ∀ (x37 : q7), (x36 ≍ x37) → @HEq q10 (@HSub.hSub (κ.Arr (Knobs.prod (A q1) (B q1))
     (B q1)) q7 q10 q13 x33 x36) q10 (x34 - x37)) q26 _ (@eq_of_heq _ q13 q14 q15) :) :); (@Eq.ndrec _ _ (fun (γ' : Type) => ∀ (self : HSub (κ.Arr (Knobs.prod (A q1) (B q1)) (B q1)) q7 q10), ∀ (self' : HSub (κ.Arr (Knobs.prod (A q1) (B q1))
     (B q1)) q7 γ'), (self ≍ self') → ∀ (x33 : κ.Arr (Knobs.prod (A q1) (B q1)) (B q1)), ∀ (x34 : κ.Arr (Knobs.prod (A q1) (B q1)) (B q1)), (x33 ≍ x34) → ∀ (x36 : q7), ∀ (x37 : q7), (x36 ≍ x37) → @HEq q10 (@HSub.hSub (κ.Arr (Knobs.prod
     (A q1) (B q1)) (B q1)) q7 q10 self x33 x36) γ' (x34 - x37)) q28 _ q12 :) :); (@Eq.ndrec _ _ (fun β' => ∀ (γ γ' : Type), γ = γ' → ∀ (self : HSub (κ.Arr (Knobs.prod (A q1) (B q1)) (B q1)) q7 γ) (self' : HSub (κ.Arr (Knobs.prod (A q1)
     (B q1)) (B q1)) β' γ'), self ≍ self' → ∀ (a a' : κ.Arr (Knobs.prod (A q1) (B q1)) (B q1)), a ≍ a' → ∀ (a_1 : q7) (a'_1 : β'), a_1 ≍ a'_1 → a - a_1 ≍ a' - a'_1) q30 _ q9 :) :);
     (@Eq.ndrec Type (κ.Arr (Knobs.prod (A q1) (B q1)) (B q1)) (fun α' => ∀ (β β' : Type), β = β' → ∀ (γ γ' : Type), γ = γ' → ∀ (self : HSub (κ.Arr (Knobs.prod (A q1) (B q1)) (B q1)) β γ) (self' : HSub α' β' γ'), self ≍ self' → ∀ (a : κ.Arr
        (Knobs.prod (A q1) (B q1)) (B q1)) (a' : α'), a ≍ a' → ∀ (a_1 : β) (a'_1 : β'), a_1 ≍ a'_1 → a - a_1 ≍ a' - a'_1) q32 (κ.Arr (Knobs.prod (A q2) (B q2)) (B q2)) (eq_of_heq q3) (κ.Arr (Knobs.prod (A q1) (B q1)) (B q1)) (κ.Arr
        (Knobs.prod (A q2) (B q2)) (B q2)) (eq_of_heq q3) (κ.Arr (Knobs.prod (A q1) (B q1)) (B q1)) (κ.Arr (Knobs.prod (A q2) (B q2)) (B q2)) (eq_of_heq q3) instHSub instHSub q4 (Knobs.Arr.comp (f q1) (Knobs.fst (A q1) (B q1)))
        (Knobs.Arr.comp (f q2) (Knobs.fst (A q2) (B q2))) q5 (Knobs.snd (A q1) (B q1)) (Knobs.snd (A q2) (B q2)) q6 :)
   have q46 := fun (q35 : NSA.Obj.El I) (q36 : NSA.Obj.El I) (q37 : Knobs.prod (A q35) (B q35) ≍ Knobs.prod (A q36) (B q36)) (q38 : B q35 ≍ B q36) => have q44 := (fun (q39 : κ.Wire) (q40 : κ.Wire) (q41 : q39 = q40) =>
     have q42 := (@HEq.refl Type (κ.Arr (Knobs.prod (A q35) (B q35)) q39) :); (@Eq.ndrec κ.Wire q39 (fun a' => κ.Arr (Knobs.prod (A q35) (B q35)) q39 ≍ κ.Arr (Knobs.prod (A q35) (B q35)) a') q42 q40 q41 :) :);
     (@Eq.ndrec κ.Wire (Knobs.prod (A q35) (B q35)) (fun a' => ∀ (a a'_1 : κ.Wire), a = a'_1 → κ.Arr (Knobs.prod (A q35) (B q35)) a ≍ κ.Arr a' a'_1) q44 (Knobs.prod (A q36) (B q36)) (eq_of_heq q37) (B q35) (B q36) (eq_of_heq q38) :)
   have q57 := fun (q47 : NSA.Obj.El I) (q48 : NSA.Obj.El I) (q49 : A q47 ≍ A q48) (q50 : B q47 ≍ B q48) => have q55 := (fun (q51 : κ.Wire) (q52 : κ.Wire) (q53 : q51 = q52) => @Eq.ndrec _ q51 (fun a' => Knobs.prod (A q47) q51 ≍ Knobs.prod
     (A q47) a') (@HEq.refl κ.Wire (Knobs.prod (A q47) q51)) q52 q53 :); (@Eq.ndrec κ.Wire (A q47) (fun a' => ∀ (a a'_1 : κ.Wire), a = a'_1 → Knobs.prod (A q47) a ≍ Knobs.prod a' a'_1) q55 (A q48) (eq_of_heq q49) (B q47) (B q48)
                                                                            (eq_of_heq q50) :)
   have q58 := RichMeta.Knot.plug (OnKernel.all q57) (Petit.knotted ha)
   have q59 := RichMeta.Knot.plug (OnKernel.all q46) (RichMeta.Knot.plug q58 (Petit.knotted hb))
   have q60 := RichMeta.Knot.plug (OnKernel.all q34) (RichMeta.Knot.plug q59 (Petit.knotted hb))
   have q71 := fun (q61 : NSA.Obj.El I) (q62 : NSA.Obj.El I) (q63 : κ.Arr (Knobs.prod (A q61) (B q61)) (B q61) ≍ κ.Arr (Knobs.prod (A q62) (B q62)) (B q62)) (q64 : (κ.group (Knobs.prod (A q61) (B q61)) (B q61)).toSub ≍ (κ.group (Knobs.prod
     (A q62) (B q62)) (B q62)).toSub) => have q69 := (fun (q65 : Sub (κ.Arr (Knobs.prod (A q61) (B q61)) (B q61))) (q66 : Sub (κ.Arr (Knobs.prod (A q61) (B q61)) (B q61))) (q67 : q65 ≍ q66) => @Eq.ndrec (Sub (κ.Arr (Knobs.prod (A q61)
     (B q61)) (B q61))) q65 (fun (x29 : Sub (κ.Arr (Knobs.prod (A q61) (B q61)) (B q61))) => @HEq (HSub (κ.Arr (Knobs.prod (A q61) (B q61)) (B q61)) (κ.Arr (Knobs.prod (A q61) (B q61)) (B q61)) (κ.Arr (Knobs.prod (A q61) (B q61)) (B q61)))
     (@instHSub (κ.Arr (Knobs.prod (A q61) (B q61)) (B q61)) q65) (HSub (κ.Arr (Knobs.prod (A q61) (B q61)) (B q61)) (κ.Arr (Knobs.prod (A q61) (B q61)) (B q61)) (κ.Arr (Knobs.prod (A q61) (B q61)) (B q61))) instHSub) (@HEq.refl _ _) q66
     (@eq_of_heq _ q65 q66 q67) :); (@Eq.ndrec Type (κ.Arr (Knobs.prod (A q61) (B q61)) (B q61)) (fun (α' : Type) => ∀ (inst : Sub (κ.Arr (Knobs.prod (A q61) (B q61)) (B q61))) (inst' : Sub α'), inst ≍ inst' → HEq (α := HSub (κ.Arr
                                       (Knobs.prod (A q61) (B q61)) (B q61)) (κ.Arr (Knobs.prod (A q61) (B q61)) (B q61)) (κ.Arr (Knobs.prod (A q61) (B q61)) (B q61))) instHSub (β := HSub α' α' α') instHSub) q69 (κ.Arr (Knobs.prod (A q62)
                                       (B q62)) (B q62)) (eq_of_heq q63) ((κ.group (Knobs.prod (A q61) (B q61)) (B q61)).toSub) ((κ.group (Knobs.prod (A q62) (B q62)) (B q62)).toSub) q64 :)
   have q72 := RichMeta.Knot.plug (OnKernel.all q71) (RichMeta.Knot.plug q59 (Petit.knotted hb))
   have q83 := fun (q73 : NSA.Obj.El I) (q74 : NSA.Obj.El I) (q75 : κ.Arr (Knobs.prod (A q73) (B q73)) (B q73) ≍ κ.Arr (Knobs.prod (A q74) (B q74)) (B q74)) (q76 : (κ.group (Knobs.prod (A q73) (B q73)) (B q73)).toSubNegMonoid ≍ (κ.group
     (Knobs.prod (A q74) (B q74)) (B q74)).toSubNegMonoid) => have q81 := (fun (q77 : SubNegMonoid (κ.Arr (Knobs.prod (A q73) (B q73)) (B q73))) (q78 : SubNegMonoid (κ.Arr (Knobs.prod (A q73) (B q73)) (B q73))) (q79 : q77 ≍ q78) =>
     @Eq.ndrec (SubNegMonoid (κ.Arr (Knobs.prod (A q73) (B q73)) (B q73))) q77 (fun self' => q77.toSub ≍ self'.toSub) (@HEq.refl _ _) q78 (@eq_of_heq _ q77 q78 q79) :);
     (@Eq.ndrec Type (κ.Arr (Knobs.prod (A q73) (B q73)) (B q73)) (fun G' => ∀ (self : SubNegMonoid (κ.Arr (Knobs.prod (A q73) (B q73)) (B q73))) (self' : SubNegMonoid G'), self ≍ self' → self.toSub ≍ self'.toSub) q81 (κ.Arr (Knobs.prod
        (A q74) (B q74)) (B q74)) (eq_of_heq q75) ((κ.group (Knobs.prod (A q73) (B q73)) (B q73)).toSubNegMonoid) ((κ.group (Knobs.prod (A q74) (B q74)) (B q74)).toSubNegMonoid) q76 :)
   have q84 := RichMeta.Knot.plug (OnKernel.all q83) (RichMeta.Knot.plug q59 (Petit.knotted hb))
   have q95 := fun (q85 : NSA.Obj.El I) (q86 : NSA.Obj.El I) (q87 : κ.Arr (Knobs.prod (A q85) (B q85)) (B q85) ≍ κ.Arr (Knobs.prod (A q86) (B q86)) (B q86)) (q88 : (κ.group (Knobs.prod (A q85) (B q85)) (B q85)).toAddGroup ≍ (κ.group
     (Knobs.prod (A q86) (B q86)) (B q86)).toAddGroup) => have q93 := (fun (q89 : AddGroup (κ.Arr (Knobs.prod (A q85) (B q85)) (B q85))) (q90 : AddGroup (κ.Arr (Knobs.prod (A q85) (B q85)) (B q85))) (q91 : q89 ≍ q90) => @Eq.ndrec (AddGroup
     (κ.Arr (Knobs.prod (A q85) (B q85)) (B q85))) q89 (fun self' => q89.toSubNegMonoid ≍ self'.toSubNegMonoid) (@HEq.refl _ _) q90 (@eq_of_heq _ q89 q90 q91) :);
     (@Eq.ndrec Type (κ.Arr (Knobs.prod (A q85) (B q85)) (B q85)) (fun A' => ∀ (self : AddGroup (κ.Arr (Knobs.prod (A q85) (B q85)) (B q85))) (self' : AddGroup A'), self ≍ self' → self.toSubNegMonoid ≍ self'.toSubNegMonoid) q93 (κ.Arr
        (Knobs.prod (A q86) (B q86)) (B q86)) (eq_of_heq q87) ((κ.group (Knobs.prod (A q85) (B q85)) (B q85)).toAddGroup) ((κ.group (Knobs.prod (A q86) (B q86)) (B q86)).toAddGroup) q88 :)
   have q96 := RichMeta.Knot.plug (OnKernel.all q95) (RichMeta.Knot.plug q59 (Petit.knotted hb))
   have q107 := fun (q97 : NSA.Obj.El I) (q98 : NSA.Obj.El I) (q99 : κ.Arr (Knobs.prod (A q97) (B q97)) (B q97) ≍ κ.Arr (Knobs.prod (A q98) (B q98)) (B q98)) (q100 : κ.group (Knobs.prod (A q97) (B q97)) (B q97) ≍ κ.group (Knobs.prod (A q98)
     (B q98)) (B q98)) => have q105 := (fun (q101 : AddCommGroup (κ.Arr (Knobs.prod (A q97) (B q97)) (B q97))) (q102 : AddCommGroup (κ.Arr (Knobs.prod (A q97) (B q97)) (B q97))) (q103 : q101 ≍ q102) => @Eq.ndrec (AddCommGroup (κ.Arr
     (Knobs.prod (A q97) (B q97)) (B q97))) q101 (fun self' => q101.toAddGroup ≍ self'.toAddGroup) (@HEq.refl _ _) q102 (@eq_of_heq _ q101 q102 q103) :);
     (@Eq.ndrec Type (κ.Arr (Knobs.prod (A q97) (B q97)) (B q97)) (fun G' => ∀ (self : AddCommGroup (κ.Arr (Knobs.prod (A q97) (B q97)) (B q97))) (self' : AddCommGroup G'), self ≍ self' → self.toAddGroup ≍ self'.toAddGroup) q105 (κ.Arr
        (Knobs.prod (A q98) (B q98)) (B q98)) (eq_of_heq q99) (κ.group (Knobs.prod (A q97) (B q97)) (B q97)) (κ.group (Knobs.prod (A q98) (B q98)) (B q98)) q100 :)
   have q108 := RichMeta.Knot.plug (OnKernel.all q107) (RichMeta.Knot.plug q59 (Petit.knotted hb))
   have q119 := fun (q109 : NSA.Obj.El I) (q110 : NSA.Obj.El I) (q111 : Knobs.prod (A q109) (B q109) ≍ Knobs.prod (A q110) (B q110)) (q112 : B q109 ≍ B q110) => have q117 := (fun (q113 : κ.Wire) (q114 : κ.Wire) (q115 : q113 = q114) =>
     @Eq.ndrec κ.Wire q113 (fun B' => κ.group (Knobs.prod (A q109) (B q109)) q113 ≍ κ.group (Knobs.prod (A q109) (B q109)) B') (@HEq.refl _ _) q114 q115 :);
     (@Eq.ndrec κ.Wire (Knobs.prod (A q109) (B q109)) (fun A' => ∀ (B_1 B' : κ.Wire), B_1 = B' → κ.group (Knobs.prod (A q109) (B q109)) B_1 ≍ κ.group A' B') q117 (Knobs.prod (A q110) (B q110)) (eq_of_heq q111) (B q109) (B q110)
        (eq_of_heq q112) :)
   have q120 := RichMeta.Knot.plug (OnKernel.all q119) (RichMeta.Knot.plug q58 (Petit.knotted hb))
   have q121 := RichMeta.Knot.plug q108 (RichMeta.Knot.plug q120 (Petit.knotted hb))
   have q122 := RichMeta.Knot.plug q84 (RichMeta.Knot.plug q96 q121)
   have q123 := RichMeta.Knot.plug q60 (RichMeta.Knot.plug q72 q122)
   have q153 := fun (q124 : NSA.Obj.El I) (q125 : NSA.Obj.El I) (q126 : Knobs.prod (A q124) (B q124) ≍ Knobs.prod (A q125) (B q125)) (q127 : A q124 ≍ A q125) (q128 : B q124 ≍ B q125) (q129 : f q124 ≍ f q125) (q130 : Knobs.fst (A q124)
     (B q124) ≍ Knobs.fst (A q125) (B q125)) => have q151 := (fun (q131 : κ.Wire) (q132 : κ.Wire) (q133 : q131 = q132) => have q149 := (fun (q134 : κ.Wire) (q135 : κ.Wire) (q136 : q134 = q135) => have q147 := (fun (q137 : κ.Arr q131 q134)
     (q138 : κ.Arr q131 q134) (q139 : q137 ≍ q138) => have q145 := (fun (q140 : κ.Arr (Knobs.prod (A q124) (B q124)) q131) (q141 : κ.Arr (Knobs.prod (A q124) (B q124)) q131) (q142 : q140 ≍ q141) => have q143 := (@HEq.refl (κ.Arr (Knobs.prod
     (A q124) (B q124)) q134) (Knobs.Arr.comp q137 q140) :); (@Eq.ndrec (κ.Arr (Knobs.prod (A q124) (B q124)) q131) q140 (fun a' => Knobs.Arr.comp q137 q140 ≍ Knobs.Arr.comp q137 a') q143 q141 (eq_of_heq q142) :) :); (@Eq.ndrec _ _
     (fun a' => ∀ (a a'_1 : κ.Arr (Knobs.prod (A q124) (B q124)) q131), a ≍ a'_1 → Knobs.Arr.comp q137 a ≍ Knobs.Arr.comp a' a'_1) q145 _ (eq_of_heq q139) :) :); (@Eq.ndrec _ _ (fun D' => ∀ (a : κ.Arr q131 q134)
     (a' : κ.Arr q131 D'), a ≍ a' → ∀ (a_1 a'_1 : κ.Arr (Knobs.prod (A q124) (B q124)) q131), a_1 ≍ a'_1 → Knobs.Arr.comp a a_1 ≍ Knobs.Arr.comp a' a'_1) q147 _ q136 :) :); (@Eq.ndrec _ _ (fun B' =>
     ∀ (D D' : κ.Wire), D = D' → ∀ (a : κ.Arr q131 D) (a' : κ.Arr B' D'), a ≍ a' → ∀ (a_1 : κ.Arr (Knobs.prod (A q124) (B q124)) q131) (a'_1 : κ.Arr (Knobs.prod (A q124)
     (B q124)) B'), a_1 ≍ a'_1 → Knobs.Arr.comp a a_1 ≍ Knobs.Arr.comp a' a'_1) q149 _ q133 :) :);
     (@Eq.ndrec κ.Wire (Knobs.prod (A q124) (B q124)) (fun A' => ∀ (B_1 B' : κ.Wire), B_1 = B' → ∀ (D D' : κ.Wire), D = D' → ∀ (a : κ.Arr B_1 D) (a' : κ.Arr B' D'), a ≍ a' → ∀ (a_1 : κ.Arr (Knobs.prod (A q124) (B q124)) B_1)
        (a'_1 : κ.Arr A' B'), a_1 ≍ a'_1 → Knobs.Arr.comp a a_1 ≍ Knobs.Arr.comp a' a'_1) q151 (Knobs.prod (A q125) (B q125)) (eq_of_heq q126) (A q124) (A q125) (eq_of_heq q127) (B q124) (B q125) (eq_of_heq q128) (f q124) (f q125) q129
        (Knobs.fst (A q124) (B q124)) (Knobs.fst (A q125) (B q125)) q130 :)
   have q154 := RichMeta.Knot.plug (OnKernel.all q153) (RichMeta.Knot.plug q58 (Petit.knotted hb))
   have q155 := RichMeta.Knot.plug (RichMeta.Knot.plug q154 (Petit.knotted ha)) (Petit.knotted hb)
   have q167 := fun (q156 : NSA.Obj.El I) (q157 : NSA.Obj.El I) (q158 : A q156 ≍ A q157) (q159 : B q156 ≍ B q157) => have q165 := (fun (q160 : κ.Wire) (q161 : κ.Wire) (q162 : q160 = q161) => have q163 := (@HEq.refl (κ.Arr (Knobs.prod
     (A q156) q160) (A q156)) (Knobs.fst (A q156) q160) :); (@Eq.ndrec κ.Wire q160 (fun B' => Knobs.fst (A q156) q160 ≍ Knobs.fst (A q156) B') q163 q161 q162 :) :);
     (@Eq.ndrec κ.Wire (A q156) (fun A' => ∀ (B B' : κ.Wire), B = B' → Knobs.fst (A q156) B ≍ Knobs.fst A' B') q165 (A q157) (eq_of_heq q158) (B q156) (B q157) (eq_of_heq q159) :)
   have q168 := RichMeta.Knot.plug (OnKernel.all q167) (Petit.knotted ha)
   have q169 := RichMeta.Knot.plug (RichMeta.Knot.plug q155 (Petit.knotted hf)) (RichMeta.Knot.plug q168 (Petit.knotted hb))
   have q181 := fun (q170 : NSA.Obj.El I) (q171 : NSA.Obj.El I) (q172 : A q170 ≍ A q171) (q173 : B q170 ≍ B q171) => have q179 := (fun (q174 : κ.Wire) (q175 : κ.Wire) (q176 : q174 = q175) => have q177 := (@HEq.refl (κ.Arr (Knobs.prod
     (A q170) q174) q174) (Knobs.snd (A q170) q174) :); (@Eq.ndrec κ.Wire q174 (fun B' => Knobs.snd (A q170) q174 ≍ Knobs.snd (A q170) B') q177 q175 q176 :) :);
     (@Eq.ndrec κ.Wire (A q170) (fun A' => ∀ (B B' : κ.Wire), B = B' → Knobs.snd (A q170) B ≍ Knobs.snd A' B') q179 (A q171) (eq_of_heq q172) (B q170) (B q171) (eq_of_heq q173) :)
   have q182 := RichMeta.Knot.plug (OnKernel.all q181) (Petit.knotted ha)
   have q183 := RichMeta.Knot.plug (RichMeta.Knot.plug q123 q169) (RichMeta.Knot.plug q182 (Petit.knotted hb))
   have q207 := fun (q184 : Probe) => have q205 := (fun (q185 : Probe) (q186 : NSA.Obj.El (Arr q185.obj q184.obj)) (q187 : NSA.Obj.El q185.obj → NSA.Obj.El I) (q188 : Plot q187) => have q189 := (@Knobs.Coherent.legal_hsub _
     (@Sig.coherent G κ) q185 :); have q190 := (@Knobs.Coherent.legal_prod _ (@Sig.coherent G κ) q185 :); have q191 := (Plot.app q190 (Plot.app (Petit.legal ha q185) q188) :); have q192 := (Plot.app q191 (Plot.app
     (Petit.legal hb q185) q188) :); have q193 := (Plot.app (Plot.app q189 q192) (Plot.app (Petit.legal hb q185) q188) :); have q194 := (@Knobs.Coherent.legal_comp _ (@Sig.coherent G κ) q185 :); have q195 := (Plot.app (Plot.app q194 q192)
     (Plot.app (Petit.legal ha q185) q188) :); have q196 := (Plot.app q195 (Plot.app (Petit.legal hb q185) q188) :); have q197 := (Plot.app q196 (Plot.app (Petit.legal hf q185) q188) :); have q198 := (@Knobs.Coherent.legal_fst _
     (@Sig.coherent G κ) q185 :); have q199 := (Plot.app q198 (Plot.app (Petit.legal ha q185) q188) :); have q200 := (Plot.app q199 (Plot.app (Petit.legal hb q185) q188) :); have q201 := (@Knobs.Coherent.legal_snd _
     (@Sig.coherent G κ) q185 :); have q202 := (Plot.app q201 (Plot.app (Petit.legal ha q185) q188) :); have q203 := (Plot.app q202 (Plot.app (Petit.legal hb q185) q188) :); (Plot.app (Plot.app q193 (Plot.app q197 q200)) q203 :) :);
     (@plot_fun q184 (fun i => NSA.Obj.El I) (fun i x => κ.Arr (Knobs.prod (A x) (B x)) (B x)) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn I) (fun i x => κ.arrLaw (Knobs.prod (A x) (B x)) (B x)) (fun i i_1 =>
        Knobs.Arr.comp (f i_1) (Knobs.fst (A i_1) (B i_1)) - Knobs.snd (A i_1) (B i_1)) q205 :)
   have q208 := @rich_ker _ _ _ qi1 _ _ _ _ _ (@rich_prod _ _ _ qi1 _ _ _ _ _ hu hw) hb (Petit.of_knotted q183 q207)
   have q219 := fun (q209 : Probe) => have q217 := (fun (q210 : Probe) (q211 : NSA.Obj.El (Arr q210.obj q209.obj)) (q212 : NSA.Obj.El q210.obj → NSA.Obj.El I) (q213 : Plot q212) => have q214 := (@Knobs.Coherent.legal_fst _
     (@Sig.coherent G κ) q210 :); have q215 := (Plot.app q214 (Plot.app (Petit.legal ha q210) q213) :); (Plot.app q215 (Plot.app (Petit.legal hb q210) q213) :) :);
     (@plot_fun q209 (fun i => NSA.Obj.El I) (fun i x => κ.Arr (Knobs.prod (A x) (B x)) (A x)) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn I) (fun i x => κ.arrLaw (Knobs.prod (A x) (B x)) (A x)) (fun i i_1 =>
        Knobs.fst (A i_1) (B i_1)) q217 :)
   have q220 := Petit.of_knotted (RichMeta.Knot.plug q168 (Petit.knotted hb)) q219
   exact @rich_image _ _ _ qi1 _ _ _ _ _ q208 ha q220)

end Zone

namespace Obj.Sub

variable {X : I → C.Obj} {U V : ∀ i, (X i).Sub} {W : ∀ i, C.Zone (X i).wire}

theorem rich_petit (hx : Petit X) (hu : Petit U) :
    Richly U := rich_sub_iff.mpr (by (set_option backward.isDefEq.respectTransparency false in
                                      rename_i qi1
                                      have q5 := fun (q1 : NSA.Obj.El I) (q2 : NSA.Obj.El I) (q3 : X q1 ≍ X q2) => @Eq.ndrec (HX.Obj C) (X q1) (fun self' => (X q1).wire ≍ self'.wire) (@HEq.refl κ.Wire ((X q1).wire)) (X q2) (eq_of_heq q3)
                                      have q6 := RichMeta.Knot.plug (OnKernel.all q5) (@Petit.knotted I _ _ _ X hx)
                                      have q15 := fun (q7 : Probe) => have q13 := (fun (q8 : Probe) (q9 : NSA.Obj.El (Arr q8.obj q7.obj)) (q10 : NSA.Obj.El q8.obj → NSA.Obj.El I) (q11 : Plot q10) => Plot.app (@legal_wire G κ C q8) (Plot.app
                                        (Petit.legal hx q8) q11) :); (@plot_fun q7 (fun i => NSA.Obj.El I) (fun i x => κ.Wire) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn I) (fun i x => κ.wireLaw)
                                                                        (fun i i_1 => (X i_1).wire) q13 :)
                                      have q26 := fun (q16 : NSA.Obj.El I) (q17 : NSA.Obj.El I) (q18 : X q16 ≍ X q17) (q19 : U q16 ≍ U q17) => have q24 := (fun (q20 : Obj.Sub (X q16)) (q21 : Obj.Sub (X q16)) (q22 : q20 ≍ q21) => @Eq.ndrec
                                        (Obj.Sub (X q16)) q20 (fun self' => q20.zone ≍ self'.zone) (@HEq.refl (C.Zone (X q16).wire) q20.zone) q21 (eq_of_heq q22) :);
                                        (@Eq.ndrec (HX.Obj C) (X q16) (fun X' => ∀ (self : Obj.Sub (X q16)) (self' : Obj.Sub X'), self ≍ self' → self.zone ≍ self'.zone) q24 (X q17) (eq_of_heq q18) (U q16) (U q17) q19 :)
                                      have q27 := RichMeta.Knot.plug (OnKernel.all q26) (@Petit.knotted I _ _ _ X hx)
                                      have q36 := fun (q28 : Probe) => have q34 := (fun (q29 : Probe) (q30 : NSA.Obj.El (Arr q29.obj q28.obj)) (q31 : NSA.Obj.El q29.obj → NSA.Obj.El I) (q32 : Plot q31) => have q33 := (Plot.app
                                        (@legal_zone G κ C q29) (Plot.app (Petit.legal hx q29) q32) :); (Plot.app q33 (Plot.app (Petit.legal hu q29) q32) :) :);
                                        (@plot_fun q28 (fun i => NSA.Obj.El I) (fun i x => C.Zone (X x).wire) (internalSpace Dyn) C.zoneSpace (fun i => instLawElInternalSpaceDyn I) (fun i x => C.zoneLaw (X x).wire) (fun i i_1 =>
                                           (U i_1).zone) q34 :)
                                      have q37 := Petit.of_knotted (RichMeta.Knot.plug q27 (Petit.knotted hu)) q36
                                      exact @Zone.rich_petit _ _ _ qi1 _ _ _ (Petit.of_knotted q6 q15) q37))

omit [C.Wealth] in
theorem rich_zone (hu : Richly U) : Richly (fun i => (U i).zone) :=
  rich_sub_iff.mp hu

omit [C.Wealth] in
theorem rich_mk (hw : Richly W) (lo : ∀ i, (X i).den ≤ W i)
    (hi : ∀ i, W i ≤ (X i).num) :
    Richly (fun i => (⟨W i,lo i,hi i⟩ : (X i).Sub)) := rich_sub_iff.mpr hw

theorem rich_inf (hu : Richly U) (hv : Richly V) :
    Richly (fun i => U i ⊓ V i) :=
  rich_sub_iff.mpr (Zone.rich_inf (rich_zone hu) (rich_zone hv))

theorem rich_sup (hu : Richly U) (hv : Richly V) :
    Richly (fun i => U i ⊔ V i) :=
  rich_sub_iff.mpr (Zone.rich_sup (rich_zone hu) (rich_zone hv))

theorem rich_hull (hx : Petit X) (hw : Richly W) :
    Richly (fun i => (X i).hull (W i)) := by unfold hull; (set_option backward.isDefEq.respectTransparency false in
                                                           rename_i qi1
                                                           have q5 := fun (q1 : NSA.Obj.El I) (q2 : NSA.Obj.El I) (q3 : X q1 ≍ X q2) => @Eq.ndrec (HX.Obj C) (X q1) (fun self' => (X q1).wire ≍ self'.wire) (@HEq.refl κ.Wire ((X q1).wire))
                                                             (X q2) (eq_of_heq q3)
                                                           have q6 := RichMeta.Knot.plug (OnKernel.all q5) (@Petit.knotted I _ _ _ X hx)
                                                           have q15 := fun (q7 : Probe) => have q13 := (fun (q8 : Probe) (q9 : NSA.Obj.El (Arr q8.obj q7.obj)) (q10 : NSA.Obj.El q8.obj → NSA.Obj.El I) (q11 : Plot q10) => Plot.app
                                                             (@legal_wire G κ C q8) (Plot.app (Petit.legal hx q8) q11) :); (@plot_fun q7 (fun i => NSA.Obj.El I) (fun i x => κ.Wire) (internalSpace Dyn) (internalSpace Dyn) (fun i =>
                                                                                                                              instLawElInternalSpaceDyn I) (fun i x => κ.wireLaw) (fun i i_1 => (X i_1).wire) q13 :)
                                                           have q20 := fun (q16 : NSA.Obj.El I) (q17 : NSA.Obj.El I) (q18 : X q16 ≍ X q17) => @Eq.ndrec (HX.Obj C) (X q16) (fun self' => (X q16).num ≍ self'.num) (@HEq.refl (C.Zone
                                                             (X q16).wire) ((X q16).num)) (X q17) (eq_of_heq q18)
                                                           have q21 := RichMeta.Knot.plug (OnKernel.all q20) (@Petit.knotted I _ _ _ X hx)
                                                           have q30 := fun (q22 : Probe) => have q28 := (fun (q23 : Probe) (q24 : NSA.Obj.El (Arr q23.obj q22.obj)) (q25 : NSA.Obj.El q23.obj → NSA.Obj.El I) (q26 : Plot q25) => Plot.app
                                                             (@legal_num G κ C q23) (Plot.app (Petit.legal hx q23) q26) :); (@plot_fun q22 (fun i => NSA.Obj.El I) (fun i x => C.Zone (X x).wire) (internalSpace Dyn) C.zoneSpace (fun i =>
                                                                                                                               instLawElInternalSpaceDyn I) (fun i x => C.zoneLaw (X x).wire) (fun i i_1 => (X i_1).num) q28 :)
                                                           have q31 := @Zone.rich_petit _ _ _ qi1 _ _ _ (Petit.of_knotted q6 q15) (Petit.of_knotted q21 q30)
                                                           have q36 := fun (q32 : NSA.Obj.El I) (q33 : NSA.Obj.El I) (q34 : X q32 ≍ X q33) => @Eq.ndrec (HX.Obj C) (X q32) (fun self' => (X q32).den ≍ self'.den) (@HEq.refl (C.Zone
                                                             (X q32).wire) ((X q32).den)) (X q33) (eq_of_heq q34)
                                                           have q37 := RichMeta.Knot.plug (OnKernel.all q36) (@Petit.knotted I _ _ _ X hx)
                                                           have q46 := fun (q38 : Probe) => have q44 := (fun (q39 : Probe) (q40 : NSA.Obj.El (Arr q39.obj q38.obj)) (q41 : NSA.Obj.El q39.obj → NSA.Obj.El I) (q42 : Plot q41) => Plot.app
                                                             (@legal_den G κ C q39) (Plot.app (Petit.legal hx q39) q42) :); (@plot_fun q38 (fun i => NSA.Obj.El I) (fun i x => C.Zone (X x).wire) (internalSpace Dyn) C.zoneSpace (fun i =>
                                                                                                                               instLawElInternalSpaceDyn I) (fun i x => C.zoneLaw (X x).wire) (fun i i_1 => (X i_1).den) q44 :)
                                                           have q47 := @Zone.rich_petit _ _ _ qi1 _ _ _ (Petit.of_knotted q6 q15) (Petit.of_knotted q37 q46)
                                                           have q48 := @Zone.rich_sup _ _ _ qi1 _ _ _ _ (@Zone.rich_inf _ _ _ qi1 _ _ _ _ hw q31) q47
                                                           have q50 := fun (q49 : NSA.Obj.El I) => @hull._proof_1 G κ C (X q49) (W q49)
                                                           have q52 := fun (q51 : NSA.Obj.El I) => @hull._proof_2 G κ C (X q51) (W q51)
                                                           exact rich_mk q48 q50 q52)

theorem twoway_dim (hx : Petit X) (hu : Richly U) :
    TwoWay (fun i => (U i).dim) := by unfold dim; (set_option backward.isDefEq.respectTransparency false in
                                                   rename_i qi1
                                                   have q5 := fun (q1 : NSA.Obj.El I) (q2 : NSA.Obj.El I) (q3 : X q1 ≍ X q2) => @Eq.ndrec (HX.Obj C) (X q1) (fun self' => (X q1).wire ≍ self'.wire) (@HEq.refl κ.Wire ((X q1).wire)) (X q2)
                                                     (eq_of_heq q3)
                                                   have q6 := RichMeta.Knot.plug (OnKernel.all q5) (@Petit.knotted I _ _ _ X hx)
                                                   have q15 := fun (q7 : Probe) => have q13 := (fun (q8 : Probe) (q9 : NSA.Obj.El (Arr q8.obj q7.obj)) (q10 : NSA.Obj.El q8.obj → NSA.Obj.El I) (q11 : Plot q10) => Plot.app
                                                     (@legal_wire G κ C q8) (Plot.app (Petit.legal hx q8) q11) :); (@plot_fun q7 (fun i => NSA.Obj.El I) (fun i x => κ.Wire) (internalSpace Dyn) (internalSpace Dyn) (fun i =>
                                                                                                                      instLawElInternalSpaceDyn I) (fun i x => κ.wireLaw) (fun i i_1 => (X i_1).wire) q13 :)
                                                   have q20 := fun (q16 : NSA.Obj.El I) (q17 : NSA.Obj.El I) (q18 : X q16 ≍ X q17) => @Eq.ndrec (HX.Obj C) (X q16) (fun self' => (X q16).den ≍ self'.den) (@HEq.refl (C.Zone (X q16).wire)
                                                     ((X q16).den)) (X q17) (eq_of_heq q18)
                                                   have q21 := RichMeta.Knot.plug (OnKernel.all q20) (@Petit.knotted I _ _ _ X hx)
                                                   have q30 := fun (q22 : Probe) => have q28 := (fun (q23 : Probe) (q24 : NSA.Obj.El (Arr q23.obj q22.obj)) (q25 : NSA.Obj.El q23.obj → NSA.Obj.El I) (q26 : Plot q25) => Plot.app
                                                     (@legal_den G κ C q23) (Plot.app (Petit.legal hx q23) q26) :); (@plot_fun q22 (fun i => NSA.Obj.El I) (fun i x => C.Zone (X x).wire) (internalSpace Dyn) C.zoneSpace (fun i =>
                                                                                                                       instLawElInternalSpaceDyn I) (fun i x => C.zoneLaw (X x).wire) (fun i i_1 => (X i_1).den) q28 :)
                                                   have q31 := @Zone.rich_petit _ _ _ qi1 _ _ _ (Petit.of_knotted q6 q15) (Petit.of_knotted q21 q30)
                                                   exact TwoWay.sub (@Zone.twoway_dim _ _ _ qi1 _ _ _ (rich_zone hu)) (@Zone.twoway_dim _ _ _ qi1 _ _ _ q31))

theorem twoway_leak (hx : Petit X) (hu : Richly U) (hv : Richly V) :
    TwoWay (fun i => (U i).leak (V i)) := by unfold leak; (set_option backward.isDefEq.respectTransparency false in
                                                           rename_i qi1
                                                           have q1 := @twoway_dim _ _ _ qi1 _ _ _ hx (@rich_inf _ _ _ qi1 _ _ _ _ hu hv)
                                                           exact TwoWay.sub (@twoway_dim _ _ _ qi1 _ _ _ hx hu) q1)

end Obj.Sub

end OAI.NumberTheory.RankCircuits.HX
