-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.Rich.Image
public import OAI.NumberTheory.RankCircuits.Rich.Tuple
public import OAI.NumberTheory.RankCircuits.HX.Meet

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX
open NSA
set_option synthInstance.maxSize 4096
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} [C.Wealth] {I : NSA.Obj.{3}}

variable {D : I → NSA.Obj.{0}} [sm : ∀ i, G.Small (D i)]

namespace Zone
variable {A : ∀ i, D i → κ.Wire} {U : ∀ i k, C.Zone (A i k)}

theorem rich_pi (ha : Petit A) (hu : Richly (fun i k => U i k)) :
    Richly (fun i => pi (U i)) := by
  have hd := hu.petit_index
  have l (i) : Legal (A i) ∧ Legal (U i) := ⟨by (set_option backward.isDefEq.respectTransparency false in
                                                 exact fun (q1 : Probe) => Plot.app (Petit.legal ha q1) (@legal_auto _ _ _ (instAllLegalEl I) i q1)),by 
                                                        (set_option backward.isDefEq.respectTransparency false in
                                                         exact fun (q1 : Probe) => have q7 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El (D i)) (q5 : Plot q4) => have q6 := (Plot.app
                                                           (Richly.legal hu q2) (@legal_auto _ _ _ (instAllLegalEl I) i q2) :); (Plot.app q6 q5 :) :);
                                                           (@plot_fun q1 (fun i_1 => NSA.Obj.El (D i)) (fun i_1 x => C.Zone (A i x)) (internalSpace Dyn) C.zoneSpace (fun i_1 => instLawElInternalSpaceDyn (D i)) (fun i_1 x => C.zoneLaw
                                                              (A i x)) (fun i_1 => U i) q7 :))⟩
  simp only [pi,if_pos (l _)]
  clear l
  refine rich_zone_iff.mpr ⟨by (set_option backward.isDefEq.respectTransparency false in
                                have q11 := fun (q1 : NSA.Obj.El I) (q2 : NSA.Obj.El I) (q3 : D q1 ≍ D q2) (q4 : A q1 ≍ A q2) => have q9 := (fun (q5 : NSA.Obj.El (D q1) → κ.Wire) (q6 : NSA.Obj.El (D q1) → κ.Wire) (q7 : q5 ≍ q6) => @Eq.ndrec
                                  (NSA.Obj.El (D q1) → κ.Wire) q5 (fun a' => Knobs.pi q5 ≍ Knobs.pi a') (@HEq.refl κ.Wire (Knobs.pi q5)) q6 (eq_of_heq q7) :);
                                  (@Eq.ndrec Obj (D q1) (fun I' => ∀ (a : NSA.Obj.El (D q1) → κ.Wire) (a' : NSA.Obj.El I' → κ.Wire), a ≍ a' → Knobs.pi a ≍ Knobs.pi a') q9 (D q2) (eq_of_heq q3) (A q1) (A q2) q4 :)
                                have q12 := RichMeta.Knot.plug (OnKernel.all q11) (Petit.knotted hd)
                                have q13 := RichMeta.Knot.plug q12 (@Petit.knotted I _ _ _ A ha)
                                have q25 := fun (q14 : Probe) => have q23 := (fun (q15 : Probe) (q16 : NSA.Obj.El (Arr q15.obj q14.obj)) (q17 : NSA.Obj.El q15.obj → NSA.Obj.El I) (q18 : Plot q17) => have q19 := (@Knobs.Coherent.legal_pi _
                                  (@Sig.coherent G κ) q15 :); have q21 := (fun (q20 : NSA.Obj.El q15.obj) => @Sig.arity _ κ _ (sm (q17 q20)) :); have q22 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q19 (Plot.app (Petit.legal hd q15) q18)) q21
                                  (plot_proof q21) :); (Plot.app q22 (Plot.app (Petit.legal ha q15) q18) :) :);
                                  (@plot_fun q14 (fun i => NSA.Obj.El I) (fun i x => κ.Wire) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn I) (fun i x => κ.wireLaw) (fun i i_1 => Knobs.pi (A i_1)) q23 :)
                                exact Petit.of_knotted q13 q25),?_⟩
  change Richly U at hu
  revert U
  (suffices q0 : ∀ (P : Probe) (r : NSA.Obj.El (Arr P.obj I)) (g : NSA.Obj.El (Arr I P.obj)) {U : (i : NSA.Obj.El I) → (k : NSA.Obj.El (D (ieval r (ieval g i)))) → C.Zone (A (ieval r (ieval g i)) k)}, Richly U → C.rplot fun i => C.piZone
     (U i) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q3 := fun (q1 : NSA.Obj.El I) (q2 : NSA.Obj.El I) => trivial
      have q4 := OnKernel.and (@Petit.knotted I _ _ _ A ha) (OnKernel.all q3)
      have q5 := OnKernel.and (Petit.knotted hd) (OnKernel.and (Knotted.proofs sm) q4)
      have q35 := fun (q6 : Probe) (q7 : ∃ (u : NSA.Obj.El (Arr q6.obj I)) (r : NSA.Obj.El (Arr I q6.obj)), ∀ (i : NSA.Obj.El I), D (ieval u (ieval r i)) ≍ D i ∧ sm (ieval u (ieval r i)) ≍ sm i ∧ A (ieval u (ieval r i)) ≍ A i ∧ True) =>
        have q33 := (fun (q8 : NSA.Obj.El (Arr q6.obj I)) (q9 : ∃ r, ∀ (i : NSA.Obj.El I), D (ieval q8 (ieval r i)) ≍ D i ∧ sm (ieval q8 (ieval r i)) ≍ sm i ∧ A (ieval q8 (ieval r i)) ≍ A i ∧ True) => have q31 := (fun (q10 : NSA.Obj.El
        (Arr I q6.obj)) (q11 : ∀ (i : NSA.Obj.El I), D (ieval q8 (ieval q10 i)) ≍ D i ∧ sm (ieval q8 (ieval q10 i)) ≍ sm i ∧ A (ieval q8 (ieval q10 i)) ≍ A i ∧ True) => have q21 := (fun (q12 : ∀ (i : NSA.Obj.El I), Scale.Small G (D
        (ieval q8 (ieval q10 i)))) (q13 : ∀ (i : NSA.Obj.El I), Scale.Small G (D (ieval q8 (ieval q10 i)))) (q14 : q12 ≍ q13) => have q19 := (fun (q15 : (i : NSA.Obj.El I) → NSA.Obj.El (D (ieval q8 (ieval q10 i))) → κ.Wire)
        (q16 : (i : NSA.Obj.El I) → NSA.Obj.El (D (ieval q8 (ieval q10 i))) → κ.Wire) (q17 : q15 ≍ q16) => @Eq.ndrec ((i : NSA.Obj.El I) → NSA.Obj.El (D (ieval q8 (ieval q10 i))) → κ.Wire) q15 (fun A' =>
        (∀ {U : (i : NSA.Obj.El I) → (k : NSA.Obj.El (D (ieval q8 (ieval q10 i)))) → C.Zone (q15 i k)}, Richly U → C.rplot fun i => C.piZone
        (U i)) ≍ ∀ {U : (i : NSA.Obj.El I) → (k : NSA.Obj.El (D (ieval q8 (ieval q10 i)))) → C.Zone (A' i k)}, Richly U → C.rplot fun i => C.piZone (U i)) (@HEq.refl Prop _) q16 (@eq_of_heq _ q15 q16 q17) :); (@Eq.ndrec _ q12 (fun sm' =>
        ∀ (A A' : (i : NSA.Obj.El I) → NSA.Obj.El (D (ieval q8 (ieval q10 i))) → κ.Wire), A ≍ A' → (∀ {U : (i : NSA.Obj.El I) → (k : NSA.Obj.El (D (ieval q8 (ieval q10 i)))) → C.Zone (A i k)}, Richly U → C.rplot fun i => C.piZone
        (U i)) ≍ ∀ {U : (i : NSA.Obj.El I) → (k : NSA.Obj.El (D (ieval q8 (ieval q10 i)))) → C.Zone (A' i k)}, Richly U → C.rplot fun i => C.piZone (U i)) q19 q13 (@eq_of_heq _ q12 q13 q14) :) :); have q23 := (hoistAux (fun
        (q22 : NSA.Obj.El I) => And.left (q11 q22)) :); have q25 := (fun (q24 : NSA.Obj.El I) => sm (ieval q8 (ieval q10 q24)) :); have q27 := (fun (q26 : NSA.Obj.El I) => And.left (And.right (q11 q26)) :); have q29 := (fun
        (q28 : NSA.Obj.El I) => And.left (And.right (And.right (q11 q28))) :); have q30 := (@Eq.ndrec (NSA.Obj.El.{3} I → Obj.{0}) (fun i => D (ieval q8 (ieval q10 i))) (fun D' => ∀ (sm : ∀ (i : NSA.Obj.El I), Scale.Small G (D (ieval q8
        (ieval q10 i)))) (sm' : ∀ (i : NSA.Obj.El I), Scale.Small G (D' i)), sm ≍ sm' → ∀ (A : (i : NSA.Obj.El I) → NSA.Obj.El (D (ieval q8 (ieval q10 i))) → κ.Wire) (A' : (i : NSA.Obj.El I) → NSA.Obj.El
        (D' i) → κ.Wire), A ≍ A' → (∀ {U : (i : NSA.Obj.El I) → (k : NSA.Obj.El (D (ieval q8 (ieval q10 i)))) → C.Zone (A i k)}, Richly U → C.rplot fun i => C.piZone
        (U i)) ≍ ∀ {U : (i : NSA.Obj.El I) → (k : NSA.Obj.El (D' i)) → C.Zone (A' i k)}, Richly U → C.rplot fun i => C.piZone (U i)) q21 D (eq_of_heq q23) q25 sm (@hoistAux _ _ _ q25 sm q27) (fun i => A (ieval q8 (ieval q10 i))) A
        (hoistAux q29) :); (@Eq.mp _ _ (eq_of_heq q30) (@q0 q6 q8 q10) :) :); have q32 := (@Exists.casesOn _ _ (fun x => ∀ {U : (i : NSA.Obj.El I) → (k : NSA.Obj.El (D i)) → C.Zone (A i k)}, Richly U → C.rplot fun i => C.piZone
        (U i)) q9 q31 :); (@q32 :) :); have q34 := (@Exists.casesOn _ _ (fun x => ∀ {U : (i : NSA.Obj.El I) → (k : NSA.Obj.El (D i)) → C.Zone (A i k)}, Richly U → C.rplot fun i => C.piZone (U i)) q7 q33 :); (@q34 :)
      have q36 := @Exists.casesOn _ _ (fun x => ∀ {U : (i : NSA.Obj.El I) → (k : NSA.Obj.El (D i)) → C.Zone (A i k)}, Richly U → C.rplot fun i => C.piZone (U i)) (OnKernel.factor q5) q35
      exact @q36); intro P r g)
  intro U hu
  apply Wealth.pi (a := fun p => A (r p)) g U (by (set_option backward.isDefEq.respectTransparency false in
                                                   have q1 := @RichMeta.boxed_read _ _ _ _ _ _ (@ieval._proof_1 I P.obj g) (@RichMeta.internal_push I _ _ _ _ _ (@isInternal_const I _ _) (@IsInternal.boxed I I _ (@IsInternal.id I)))
                                                   exact @Boxed.internal _ _ (ieval g) q1)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                 exact fun (q1 : Probe) => have q7 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El P.obj)
                                                                                                   (q5 : Plot q4) => Plot.app (Petit.legal hd q2) (Plot.app (@legal_ieval_const P.obj I r q2) q5) :);
                                                                                                   (@plot_fun q1 (fun i => NSA.Obj.El P.obj) (fun i x => Obj) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn P.obj)
                                                                                                      (fun i x => instLawElInternalSpaceDyn (GermKit.U.standard Type)) (fun i p => D (ieval r p)) q7 :))) (by 
                                                                      (set_option backward.isDefEq.respectTransparency false in
                                                                       exact fun (q1 : Probe) => have q7 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El P.obj) (q5 : Plot q4) => Plot.app
                                                                         (Petit.legal ha q2) (Plot.app (@legal_ieval_const P.obj I r q2) q5) :);
                                                                         (@plot_fun q1 (fun i => NSA.Obj.El P.obj) (fun i x => NSA.Obj.El (D (ieval r x)) → κ.Wire) (internalSpace Dyn) (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0})
                                                                            (internalSpace.{2} Dyn.{1})) (fun i => instLawElInternalSpaceDyn P.obj) (fun i x => instLawForallHom) (fun i p => A (ieval r p)) q7 :)))
  intro J f hf k hk
  exact (rich_zone_iff.mp ((hu.pull f hf).eval (by (set_option backward.isDefEq.respectTransparency false in
                                                    have q3 := fun (q1 : NSA.Obj.El J) => @Scale.Small.testable _ _ (sm (ieval r (ieval g (f q1))))
                                                    have q5 := fun (q4 : NSA.Obj.El J) => @ieval._proof_1 P.obj I r (ieval g (f q4))
                                                    have q7 := fun (q6 : NSA.Obj.El J) => @ieval._proof_1 I P.obj g (f q6)
                                                    have q8 := @RichMeta.boxed_read _ _ _ _ _ _ q7 (@RichMeta.internal_push J _ _ _ _ f (@isInternal_const J _ _) (@IsInternal.boxed J I f hf))
                                                    have q9 := @isInternal_const J (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type 3) × Type 3) × (ρ.1.2 → ρ.2)))) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type 3) × Type 3) (fun ρ =>
                                                      ρ.1.2 → ρ.2) (Arr P.obj I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type 3) (fun ρ => Type 3) (GermKit.U.standard (Type 3)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3)
                                                      (GermKit.U.standard (Type 3)) Transfer.Prog.empty P.obj) I) r)
                                                    have q10 := @RichMeta.internal_push _ _ (fun ρ => ρ.1.1.2) _ _ (fun i => ieval g (f i)) q9 q8
                                                    have q11 := @Boxed.internal _ _ (fun i => ieval r (ieval g (f i))) (@RichMeta.boxed_read _ _ _ _ _ _ q5 q10)
                                                    have q12 := @Boxed.knotted _ _ q3 _ hk (Petit.knotted (Petit.pull hd _ q11))
                                                    exact Petit.of_knotted q12 (fun (q13 : Probe) => Boxed.legal hk q13))))).2

end Zone
namespace Obj.Sub

theorem rich_pi {X : ∀ i, D i → C.Obj} {U : ∀ i k, (X i k).Sub}
    (hx : Petit X) (hu : Richly (fun i k => U i k)) :
    Richly (fun i => pi (U i)) := by
  change Richly U at hu
  have hd := hu.petit_index
  unfold pi
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q26 := @pi._proof_2 G κ C
   have q27 := fun (q1 : NSA.Obj.El I) (q2 : NSA.Obj.El I) => let q4 := (Knobs.pi fun i => (X q1 i).wire :); fun (q3 : q4 ≍ Knobs.pi fun i => (X q2 i).wire) => have q6 := (sm q1 :); have q7 := (sm q2 :); fun (q5 : (piNum fun i =>
     X q1 i) ≍ piNum fun i => X q2 i) (q8 : (Zone.pi fun i => (X q1 i).den) ≍ Zone.pi fun i => (X q2 i).den) => have q24 := (fun (q9 : C.Zone q4) (q10 : C.Zone q4) (q11 : q9 ≍ q10) => have q22 := (fun (q12 : C.Zone q4) (q13 : C.Zone q4)
     (q14 : q12 ≍ q13) => have q20 := (fun (q15 : q12 ≤ q9) (q16 : q12 ≤ q9) (q17 : q15 ≍ q16) => have q18 := (@HEq.refl (HX.Obj C) ({ wire := q4, num := q9, den := q12, le := q15 }) :); (@Eq.ndrec _ q15 (fun (le' : q12 ≤ q9) =>
     { wire := q4, num := q9, den := q12, le := q15 : HX.Obj C } ≍ { wire := q4, num := q9, den := q12, le := le' : HX.Obj C }) q18 q16 (@eq_of_heq _ q15 q16 q17) :) :); (@Eq.ndrec _ _ (fun (den' : C.Zone q4) => ∀ (le : q12 ≤ q9)
     (le' : den' ≤ q9), le ≍ le' → { wire := q4, num := q9, den := q12, le := le : HX.Obj C } ≍ { wire := q4, num := q9, den := den', le := le' : HX.Obj C }) q20 _ (eq_of_heq q14) :) :); (@Eq.ndrec _ _ (fun (num' : C.Zone q4) =>
     ∀ (den den' : C.Zone q4), den ≍ den' → ∀ (le : den ≤ q9) (le' : den' ≤ num'), le ≍ le' → { wire := q4, num := q9, den := den, le := le : HX.Obj C } ≍ { wire := q4, num := num', den := den', le := le' : HX.Obj C }) q22 _
     (eq_of_heq q11) :) :); (@Eq.ndrec κ.Wire q4 (fun (wire' : κ.Wire) => ∀ (num : C.Zone q4) (num' : C.Zone wire'), num ≍ num' → ∀ (den : C.Zone q4) (den' : C.Zone wire'), den ≍ den' → ∀ (le : den ≤ num)
                               (le' : den' ≤ num'), le ≍ le' → { wire := q4, num := num, den := den, le := le : HX.Obj C } ≍ { wire := wire', num := num', den := den', le := le' : HX.Obj C }) q24 (Knobs.pi fun i => (X q2 i).wire)
                               (eq_of_heq q3) (piNum fun i => X q1 i) (piNum fun i => X q2 i) q5 (Zone.pi fun i => (X q1 i).den) (Zone.pi fun i => (X q2 i).den) q8 (@pi._proof_2 _ κ C _ q6 (fun i => X q1 i)) (@pi._proof_2 _ κ C _ q7
                               (fun i => X q2 i)) (@RichMeta.Knot.proof _ _ (@pi._proof_2 _ κ C _ q6 (fun i => X q1 i)) (@pi._proof_2 _ κ C _ q7 (fun i => X q2 i))) :)
   have q28 := @OnKernel.all.{3} I (fun (i j : NSA.Obj.El I) => HEq (α := κ.Wire) (Knobs.pi (I := D i) fun (i_1 : NSA.Obj.El (D i)) => (X i i_1).wire) (β := κ.Wire) (Knobs.pi (I := D j) fun (i : NSA.Obj.El (D j)) => (X j i).wire) → HEq
     (α := C.Zone (Knobs.pi (I := D i) fun (i_1 : NSA.Obj.El (D i)) => (X i i_1).wire)) (piNum fun (i_1 : NSA.Obj.El (D i)) => X i i_1) (β := C.Zone (Knobs.pi (I := D j) fun (i : NSA.Obj.El (D j)) => (X j i).wire)) (piNum fun
     (i : NSA.Obj.El (D j)) => X j i) → HEq (α := C.Zone (Knobs.pi (I := D i) fun (i_1 : NSA.Obj.El (D i)) => (X i i_1).wire)) (Zone.pi fun (i_1 : NSA.Obj.El (D i)) => (X i i_1).den) (β := C.Zone (Knobs.pi (I := D j) fun (i : NSA.Obj.El
     (D j)) => (X j i).wire)) (Zone.pi fun (i : NSA.Obj.El (D j)) => (X j i).den) → { wire := Knobs.pi (I := D i) fun (i_1 : NSA.Obj.El (D i)) => (X i i_1).wire, num := piNum fun (i_1 : NSA.Obj.El (D i)) => X i i_1, den := Zone.pi fun
                                                                                        (i_1 : NSA.Obj.El (D i)) => (X i i_1).den, le := q26 fun (i_1 : NSA.Obj.El (D i)) =>
                                                                                        X i i_1 : HX.Obj C } ≍ { wire := Knobs.pi (I := D j) fun (i : NSA.Obj.El (D j)) => (X j i).wire, num := piNum fun (i : NSA.Obj.El (D j)) =>
                                                                                                                   X j i, den := Zone.pi fun (i : NSA.Obj.El (D j)) => (X j i).den, le := q26 fun (i : NSA.Obj.El (D j)) =>
                                                                                                                   X j i : HX.Obj C }) q27
   have q39 := fun (q29 : NSA.Obj.El I) (q30 : NSA.Obj.El I) (q31 : D q29 ≍ D q30) (q32 : (fun i => (X q29 i).wire) ≍ fun i => (X q30 i).wire) => have q37 := (fun (q33 : NSA.Obj.El (D q29) → κ.Wire) (q34 : NSA.Obj.El (D q29) → κ.Wire)
     (q35 : q33 ≍ q34) => @Eq.ndrec (NSA.Obj.El (D q29) → κ.Wire) q33 (fun a' => Knobs.pi q33 ≍ Knobs.pi a') (@HEq.refl κ.Wire (Knobs.pi q33)) q34 (eq_of_heq q35) :);
     (@Eq.ndrec Obj (D q29) (fun I' => ∀ (a : NSA.Obj.El (D q29) → κ.Wire) (a' : NSA.Obj.El I' → κ.Wire), a ≍ a' → Knobs.pi a ≍ Knobs.pi a') q37 (D q30) (eq_of_heq q31) (fun i => (X q29 i).wire) (fun i => (X q30 i).wire) q32 :)
   have q40 := RichMeta.Knot.plug (OnKernel.all q39) (Petit.knotted hd)
   have q49 := fun (q41 : NSA.Obj.El I) (q42 : NSA.Obj.El I) (q43 : NSA.Obj.El (D q41) ≍ NSA.Obj.El (D q42)) (q44 : ∀ (x : NSA.Obj.El (D q41)) (y : NSA.Obj.El (D q42)), x ≍ y → (X q41 x).wire ≍ (X q42 y).wire) => have q48 := (fun
     (q45 : NSA.Obj.El (D q41)) (q46 : NSA.Obj.El (D q42)) (q47 : q45 ≍ q46) => q44 _ _ q47 :); (RichMeta.Knot.lambdaEq _ _ _ _ _ _ q43 q48 :)
   have q54 := fun (q50 : NSA.Obj.El I) (q51 : NSA.Obj.El I) (q52 : D q50 ≍ D q51) => @Eq.ndrec Obj (D q50) (fun I' => NSA.Obj.El (D q50) ≍ NSA.Obj.El I') (@HEq.refl Type (NSA.Obj.El (D q50))) (D q51) (eq_of_heq q52)
   have q55 := RichMeta.Knot.plug (OnKernel.all q54) (Petit.knotted hd)
   have q63 := fun (q56 : NSA.Obj.El I) (q57 : NSA.Obj.El I) (q58 : ∀ (x : NSA.Obj.El (D q56)) (y : NSA.Obj.El (D q57)), x ≍ y → X q56 x ≍ X q57 y) (q59 : NSA.Obj.El (D q56)) (q60 : NSA.Obj.El (D q57)) (q61 : q59 ≍ q60) => @Eq.ndrec
     (HX.Obj C) (X q56 q59) (fun self' => (X q56 q59).wire ≍ self'.wire) (@HEq.refl κ.Wire ((X q56 q59).wire)) (X q57 q60) (eq_of_heq (q58 _ _ q61))
   have q75 := fun (q64 : NSA.Obj.El I) (q65 : NSA.Obj.El I) (q66 : X q64 ≍ X q65) (q67 : NSA.Obj.El (D q64)) (q68 : NSA.Obj.El (D q65)) (q69 : q67 ≍ q68) => have q73 := (fun (q70 : NSA.Obj.El (D q64)) (q71 : NSA.Obj.El (D q65))
     (q72 : q70 ≍ q71) => @HEq.refl (Type 1) (HX.Obj C) :); (RichMeta.Knot.applyEq _ _ _ _ _ _ _ _ q66 q69 q73 :)
   have q76 := RichMeta.Knot.plug (OnKernel.all q75) (@Petit.knotted I _ _ _ X hx)
   have q77 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q49) q55) (RichMeta.Knot.plug (OnKernel.all q63) q76)
   have q78 := RichMeta.Knot.plug q28 (RichMeta.Knot.plug q40 q77)
   have q95 := fun (q79 : NSA.Obj.El I) (q80 : NSA.Obj.El I) (q81 : D q79 ≍ D q80) (q82 : (fun i => X q79 i) ≍ fun i => X q80 i) => have q93 := (fun (q83 : Scale.Small G (D q79)) (q84 : Scale.Small G (D q79)) (q85 : q83 ≍ q84) =>
     have q91 := (fun (q86 : NSA.Obj.El (D q79) → HX.Obj C) (q87 : NSA.Obj.El (D q79) → HX.Obj C) (q88 : q86 ≍ q87) => have q89 := (@HEq.refl (C.Zone (Knobs.pi fun i => (q86 i).wire)) (piNum q86) :); (@Eq.ndrec (NSA.Obj.El
     (D q79) → HX.Obj C) q86 (fun X' => piNum q86 ≍ piNum X') q89 q87 (eq_of_heq q88) :) :); (@Eq.ndrec _ q83 (fun inst' => ∀ (X X' : NSA.Obj.El (D q79) → HX.Obj C), X ≍ X' → piNum X ≍ piNum X') q91 q84 (@eq_of_heq _ q83 q84 q85) :) :);
     (@Eq.ndrec Obj (D q79) (fun I' => ∀ (inst : Scale.Small G (D q79)) (inst' : Scale.Small G I'), inst ≍ inst' → ∀ (X : NSA.Obj.El (D q79) → HX.Obj C) (X' : NSA.Obj.El I' → HX.Obj C), X ≍ X' → piNum X ≍ piNum X') q93 (D q80)
        (eq_of_heq q81) (sm q79) (sm q80) (RichMeta.Knot.proof (sm q79) (sm q80)) (fun i => X q79 i) (fun i => X q80 i) q82 :)
   have q96 := RichMeta.Knot.plug (OnKernel.all q95) (Petit.knotted hd)
   have q97 := RichMeta.Knot.plug q96 (@Petit.knotted I _ _ _ _ hx)
   have q120 := fun (q98 : NSA.Obj.El I) (q99 : NSA.Obj.El I) (q100 : D q98 ≍ D q99) (q101 : (fun i => (X q98 i).wire) ≍ fun i => (X q99 i).wire) (q102 : (fun i => (X q98 i).den) ≍ fun i => (X q99 i).den) => have q118 := (fun
     (q103 : Scale.Small G (D q98)) (q104 : Scale.Small G (D q98)) (q105 : q103 ≍ q104) => have q116 := (fun (q106 : NSA.Obj.El (D q98) → κ.Wire) (q107 : NSA.Obj.El (D q98) → κ.Wire) (q108 : q106 ≍ q107) => have q114 := (fun
     (q109 : (i : NSA.Obj.El (D q98)) → C.Zone (q106 i)) (q110 : (i : NSA.Obj.El (D q98)) → C.Zone (q106 i)) (q111 : q109 ≍ q110) => have q112 := (@HEq.refl (C.Zone (Knobs.pi q106)) (Zone.pi q109) :); (@Eq.ndrec ((i : NSA.Obj.El
     (D q98)) → C.Zone (q106 i)) q109 (fun U' => Zone.pi q109 ≍ Zone.pi U') q112 q110 (eq_of_heq q111) :) :); (@Eq.ndrec (NSA.Obj.El (D q98) → κ.Wire) q106 (fun W' => ∀ (U : (i : NSA.Obj.El (D q98)) → C.Zone (q106 i)) (U' : (i : NSA.Obj.El
     (D q98)) → C.Zone (W' i)), U ≍ U' → Zone.pi U ≍ Zone.pi U') q114 q107 (eq_of_heq q108) :) :); (@Eq.ndrec _ q103 (fun inst' => ∀ (W W' : NSA.Obj.El (D q98) → κ.Wire), W ≍ W' → ∀ (U : (i : NSA.Obj.El (D q98)) → C.Zone (W i))
     (U' : (i : NSA.Obj.El (D q98)) → C.Zone (W' i)), U ≍ U' → Zone.pi U ≍ Zone.pi U') q116 q104 (@eq_of_heq _ q103 q104 q105) :) :);
     (@Eq.ndrec Obj (D q98) (fun I' => ∀ (inst : Scale.Small G (D q98)) (inst' : Scale.Small G I'), inst ≍ inst' → ∀ (W : NSA.Obj.El (D q98) → κ.Wire) (W' : NSA.Obj.El I' → κ.Wire), W ≍ W' → ∀ (U : (i : NSA.Obj.El (D q98)) → C.Zone (W i))
        (U' : (i : NSA.Obj.El I') → C.Zone (W' i)), U ≍ U' → Zone.pi U ≍ Zone.pi U') q118 (D q99) (eq_of_heq q100) (sm q98) (sm q99) (RichMeta.Knot.proof (sm q98) (sm q99)) (fun i => (X q98 i).wire) (fun i => (X q99 i).wire) q101 (fun i =>
        (X q98 i).den) (fun i => (X q99 i).den) q102 :)
   have q121 := RichMeta.Knot.plug (OnKernel.all q120) (Petit.knotted hd)
   have q130 := fun (q122 : NSA.Obj.El I) (q123 : NSA.Obj.El I) (q124 : NSA.Obj.El (D q122) ≍ NSA.Obj.El (D q123)) (q125 : ∀ (x : NSA.Obj.El (D q122)) (y : NSA.Obj.El (D q123)), x ≍ y → (X q122 x).den ≍ (X q123 y).den) => have q129 := (fun
     (q126 : NSA.Obj.El (D q122)) (q127 : NSA.Obj.El (D q123)) (q128 : q126 ≍ q127) => q125 _ _ q128 :); (RichMeta.Knot.lambdaEq _ _ _ _ _ _ q124 q129 :)
   have q139 := fun (q131 : NSA.Obj.El I) (q132 : NSA.Obj.El I) (q133 : ∀ (x : NSA.Obj.El (D q131)) (y : NSA.Obj.El (D q132)), x ≍ y → X q131 x ≍ X q132 y) (q134 : NSA.Obj.El (D q131)) (q135 : NSA.Obj.El (D q132)) (q136 : q134 ≍ q135) =>
     have q137 := (@HEq.refl (C.Zone (X q131 q134).wire) ((X q131 q134).den) :); (@Eq.ndrec (HX.Obj C) (X q131 q134) (fun self' => (X q131 q134).den ≍ self'.den) q137 (X q132 q135) (eq_of_heq (q133 _ _ q136)) :)
   have q140 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q130) q55) (RichMeta.Knot.plug (OnKernel.all q139) q76)
   have q141 := RichMeta.Knot.plug (RichMeta.Knot.plug q121 q77) q140
   have q142 := RichMeta.Knot.plug (RichMeta.Knot.plug q78 q97) q141
   let q157 := internalSpace Dyn
   let q175 := Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)
   have q195 := fun (q143 : Probe) => have q193 := (fun (q144 : Probe) (q145 : NSA.Obj.El (Arr q144.obj q143.obj)) (q146 : NSA.Obj.El q144.obj → NSA.Obj.El I) (q147 : Plot q146) => have q148 := (@Knobs.Coherent.legal_pi _
     (@Sig.coherent G κ) q144 :); have q149 := (Plot.app q148 (Plot.app (Petit.legal hd q144) q147) :); have q151 := (fun (q150 : NSA.Obj.El q144.obj) => @Sig.arity _ κ _ (sm (q146 q150)) :);
     have q152 := (@Plot.app _ _ _ _ _ _ _ _ q149 q151 (plot_proof q151) :); have q161 := (fun (q153 : Probe) (q154 : NSA.Obj.El (Arr q153.obj q144.obj)) (q155 : (j : NSA.Obj.El q153.obj) → NSA.Obj.El (D (q146 (ieval q154 j))))
     (q156 : Plot q155) => have q158 := (Plot.app (@legal_ieval_const q153.obj q144.obj q154 q153) (plot_id q153) :); have q159 := (Plot.app (Petit.legal hx q153) (Plot.app (Plot.asLegal q147 q153) q158) :); (Plot.app
     (@legal_wire G κ C q153) (Plot.app q159 q156) :) :); have q162 := (@plot_fun q144 (fun i => NSA.Obj.El (D (q146 i))) (fun i x => κ.Wire) q157 (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn (D (q146 i))) (fun i x => κ.wireLaw)
     (fun i i_1 => (X (q146 i) i_1).wire) q161 :); have q163 := (Plot.app (@Obj.legal_mk G κ C q144) (Plot.app q152 q162) :); have q164 := (Plot.app (@legal_piNum G κ C q144) (Plot.app (Petit.legal hd q144) q147) :); have q166 := (fun
     (q165 : NSA.Obj.El q144.obj) => sm (q146 q165) :); have q167 := (@Plot.app _ _ _ _ _ _ _ _ q164 q166 (plot_proof q166) :); have q174 := (fun (q168 : Probe) (q169 : NSA.Obj.El (Arr q168.obj q144.obj))
     (q170 : (j : NSA.Obj.El q168.obj) → NSA.Obj.El (D (q146 (ieval q169 j)))) (q171 : Plot q170) => have q172 := (Plot.app (@legal_ieval_const q168.obj q144.obj q169 q168) (plot_id q168) :); have q173 := (Plot.app (Petit.legal hx q168)
     (Plot.app (Plot.asLegal q147 q168) q172) :); (Plot.app q173 q171 :) :); have q176 := (@plot_fun q144 (fun i => NSA.Obj.El (D (q146 i))) (fun i x => HX.Obj C) q157 q175 (fun i => instLawElInternalSpaceDyn (D (q146 i))) (fun i x =>
     instLawProdInternalSpaceDynZoneSpace) (fun i i_1 => X (q146 i) i_1) q174 :); have q177 := (Plot.app (@Zone.legal_pi G κ C q144) (Plot.app (Petit.legal hd q144) q147) :); have q178 := (@Plot.app _ _ _ _ _ _ _ _ q177 q166
     (plot_proof q166) :); have q186 := (fun (q179 : Probe) (q180 : NSA.Obj.El (Arr q179.obj q144.obj)) (q181 : (j : NSA.Obj.El q179.obj) → NSA.Obj.El (D (q146 (ieval q180 j)))) (q182 : Plot q181) => have q183 := (Plot.app
     (@legal_ieval_const q179.obj q144.obj q180 q179) (plot_id q179) :); have q184 := (Plot.app (Petit.legal hx q179) (Plot.app (Plot.asLegal q147 q179) q183) :); (Plot.app (@legal_den G κ C q179) (Plot.app q184 q182) :) :);
     have q187 := (@plot_fun q144 (fun i => NSA.Obj.El (D (q146 i))) (fun i x => C.Zone (X (q146 i) x).wire) q157 C.zoneSpace (fun i => instLawElInternalSpaceDyn (D (q146 i))) (fun i x => C.zoneLaw (X (q146 i) x).wire) (fun i i_1 => (X
     (q146 i) i_1).den) q186 :); have q188 := (Plot.app (Plot.app q163 (Plot.app q167 q176)) (Plot.app (Plot.app q178 q162) q187) :); have q191 := (fun (q189 : NSA.Obj.El q144.obj) => @pi._proof_2 _ κ C _ (sm (q146 q189)) (fun i => X
     (q146 q189) i) :); (@Plot.app _ _ _ _ _ _ _ _ q188 q191 (@plot_proof q144 _ q191) :) :); (@plot_fun q143 (fun i => NSA.Obj.El I) (fun i x => HX.Obj C) (internalSpace Dyn) q175 (fun i => instLawElInternalSpaceDyn I) (fun i x =>
                                                                                                 instLawProdInternalSpaceDynZoneSpace) (fun i i_1 =>
                                                                                                 { wire := Knobs.pi fun i => (X i_1 i).wire, num := piNum fun i => X i_1 i, den := Zone.pi fun i => (X i_1 i).den, le := q26 fun i =>
                                                                                                     X i_1 i }) q193 :)
   have q212 := fun (q196 : Probe) => have q210 := (fun (q197 : Probe) (q198 : NSA.Obj.El (Arr q197.obj q196.obj)) (q199 : NSA.Obj.El q197.obj → NSA.Obj.El I) (q200 : Plot q199) => have q208 := (fun (q201 : Probe) (q202 : NSA.Obj.El
     (Arr q201.obj q197.obj)) (q203 : (j : NSA.Obj.El q201.obj) → NSA.Obj.El (D (q199 (ieval q202 j)))) (q204 : Plot q203) => have q205 := (Plot.app (@legal_ieval_const q201.obj q197.obj q202 q201) (plot_id q201) :); have q206 := (Plot.app
     (Petit.legal hx q201) (Plot.app (Plot.asLegal q200 q201) q205) :); (Plot.app (@legal_wire G κ C q201) (Plot.app q206 q204) :) :); (@plot_fun q197 (fun i => NSA.Obj.El (D (q199 i))) (fun i x => κ.Wire) q157 (internalSpace Dyn) (fun i =>
     instLawElInternalSpaceDyn (D (q199 i))) (fun i x => κ.wireLaw) (fun i i_1 => (X (q199 i) i_1).wire) q208 :) :);
     (@plot_fun q196 (fun i => NSA.Obj.El I) (fun i x => NSA.Obj.El (D x) → κ.Wire) (internalSpace Dyn) (Space.hom q157 (internalSpace Dyn)) (fun i => instLawElInternalSpaceDyn I) (fun i x => instLawForallHom) (fun i i_1 i_2 =>
        (X i_1 i_2).wire) q210 :)
   have q219 := fun (q213 : Obj) (q214 : NSA.Obj.El q213 → NSA.Obj.El I) (q215 : IsInternal q214) (q216 : (j : NSA.Obj.El q213) → NSA.Obj.El (D (q214 j))) (q217 : Petit q216) => rich_zone (Richly.eval (Richly.pull hu _ q215) q217)
   have q220 := @Richly.tuple _ _ (fun i k => C.Zone (X i k).wire) C.zoneSpace (fun i k => C.zoneLaw (X i k).wire) (rzoneSpace C) (fun i k => instRLawZoneRzoneSpace) (fun i k => (U i k).zone) hd q219
   have q221 := @Zone.rich_pi _ _ _ qi1 _ _ sm _ _ (Petit.of_knotted q77 q212) q220
   exact @rich_hull _ _ _ qi1 _ _ _ (Petit.of_knotted q142 q195) q221)

theorem rich_meet {X : I → C.Obj} {U : ∀ i, D i → (X i).Sub}
    (hx : Petit X) (hu : Richly (fun i k => U i k)) :
    Richly (fun i => meet (U i)) := by
  change Richly U at hu
  have hd := hu.petit_index
  unfold meet
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q4 := κ.toKnobs
   have q27 := @pi._proof_2 G κ C
   have q28 := fun (q1 : NSA.Obj.El I) (q2 : NSA.Obj.El I) => let q5 := (Knobs.pi fun (i : NSA.Obj.El (D q1)) => (X q1).wire :); fun (q3 : q5 ≍ Knobs.pi fun (i : NSA.Obj.El (D q2)) => (X q2).wire) => have q7 := (sm q1 :);
     have q8 := (sm q2 :); fun (q6 : (piNum fun (x : NSA.Obj.El (D q1)) => X q1) ≍ piNum fun (x : NSA.Obj.El (D q2)) => X q2) (q9 : (Zone.pi fun (i : NSA.Obj.El (D q1)) => (X q1).den) ≍ Zone.pi fun (i : NSA.Obj.El (D q2)) => (X q2).den) =>
     have q25 := (fun (q10 : C.Zone q5) (q11 : C.Zone q5) (q12 : q10 ≍ q11) => have q23 := (fun (q13 : C.Zone q5) (q14 : C.Zone q5) (q15 : q13 ≍ q14) => have q21 := (fun (q16 : q13 ≤ q10) (q17 : q13 ≤ q10) (q18 : q16 ≍ q17) =>
     have q19 := (@HEq.refl (HX.Obj C) ({ wire := q5, num := q10, den := q13, le := q16 }) :); (@Eq.ndrec _ q16 (fun (le' : q13 ≤ q10) =>
     { wire := q5, num := q10, den := q13, le := q16 : HX.Obj C } ≍ { wire := q5, num := q10, den := q13, le := le' : HX.Obj C }) q19 q17 (@eq_of_heq _ q16 q17 q18) :) :); (@Eq.ndrec _ _ (fun (den' : C.Zone q5) => ∀ (le : q13 ≤ q10)
     (le' : den' ≤ q10), le ≍ le' → { wire := q5, num := q10, den := q13, le := le : HX.Obj C } ≍ { wire := q5, num := q10, den := den', le := le' : HX.Obj C }) q21 _ (eq_of_heq q15) :) :); (@Eq.ndrec _ _ (fun (num' : C.Zone q5) =>
     ∀ (den den' : C.Zone q5), den ≍ den' → ∀ (le : den ≤ q10) (le' : den' ≤ num'), le ≍ le' → { wire := q5, num := q10, den := den, le := le : HX.Obj C } ≍ { wire := q5, num := num', den := den', le := le' : HX.Obj C }) q23 _
     (eq_of_heq q12) :) :); (@Eq.ndrec q4.Wire q5 (fun (wire' : q4.Wire) => ∀ (num : C.Zone q5) (num' : C.Zone wire'), num ≍ num' → ∀ (den : C.Zone q5) (den' : C.Zone wire'), den ≍ den' → ∀ (le : den ≤ num)
                               (le' : den' ≤ num'), le ≍ le' → { wire := q5, num := num, den := den, le := le : HX.Obj C } ≍ { wire := wire', num := num', den := den', le := le' : HX.Obj C }) q25 (Knobs.pi fun (i : NSA.Obj.El (D q2)) =>
                               (X q2).wire) (eq_of_heq q3) (piNum fun x => X q1) (piNum fun x => X q2) q6 (Zone.pi fun i => (X q1).den) (Zone.pi fun i => (X q2).den) q9 (@pi._proof_2 _ κ C _ q7 (fun x => X q1)) (@pi._proof_2 _ κ C _ q8
                               (fun x => X q2)) (@RichMeta.Knot.proof _ _ (@pi._proof_2 _ κ C _ q7 (fun x => X q1)) (@pi._proof_2 _ κ C _ q8 (fun x => X q2))) :)
   have q29 := @OnKernel.all.{3} I (fun (i j : NSA.Obj.El I) => HEq (α := q4.Wire) (Knobs.pi (I := D i) fun (i_1 : NSA.Obj.El (D i)) => (X i).wire) (β := q4.Wire) (Knobs.pi (I := D j) fun (i : NSA.Obj.El (D j)) => (X j).wire) → HEq
     (α := C.Zone (Knobs.pi (I := D i) fun (i_1 : NSA.Obj.El (D i)) => (X i).wire)) (piNum fun (x : NSA.Obj.El (D i)) => X i) (β := C.Zone (Knobs.pi (I := D j) fun (i : NSA.Obj.El (D j)) => (X j).wire)) (piNum fun (x : NSA.Obj.El (D j)) =>
     X j) → HEq (α := C.Zone (Knobs.pi (I := D i) fun (i_1 : NSA.Obj.El (D i)) => (X i).wire)) (Zone.pi fun (i_1 : NSA.Obj.El (D i)) => (X i).den) (β := C.Zone (Knobs.pi (I := D j) fun (i : NSA.Obj.El (D j)) => (X j).wire)) (Zone.pi fun
     (i : NSA.Obj.El (D j)) => (X j).den) → { wire := Knobs.pi (I := D i) fun (i_1 : NSA.Obj.El (D i)) => (X i).wire, num := piNum fun (x : NSA.Obj.El (D i)) => X i, den := Zone.pi fun (i_1 : NSA.Obj.El (D i)) => (X i).den, le := q27 fun
                                                (x : NSA.Obj.El (D i)) => X i : HX.Obj C } ≍ { wire := Knobs.pi (I := D j) fun (i : NSA.Obj.El (D j)) => (X j).wire, num := piNum fun (x : NSA.Obj.El (D j)) => X j, den := Zone.pi fun
                                                                                                 (i : NSA.Obj.El (D j)) => (X j).den, le := q27 fun (x : NSA.Obj.El (D j)) => X j : HX.Obj C }) q28
   have q40 := fun (q30 : NSA.Obj.El I) (q31 : NSA.Obj.El I) (q32 : D q30 ≍ D q31) (q33 : (fun (i : NSA.Obj.El (D q30)) => (X q30).wire) ≍ fun (i : NSA.Obj.El (D q31)) => (X q31).wire) => have q38 := (fun (q34 : NSA.Obj.El
     (D q30) → q4.Wire) (q35 : NSA.Obj.El (D q30) → q4.Wire) (q36 : q34 ≍ q35) => @Eq.ndrec (NSA.Obj.El (D q30) → q4.Wire) q34 (fun a' => Knobs.pi q34 ≍ Knobs.pi a') (@HEq.refl q4.Wire (Knobs.pi q34)) q35 (eq_of_heq q36) :);
     (@Eq.ndrec Obj (D q30) (fun I' => ∀ (a : NSA.Obj.El (D q30) → q4.Wire) (a' : NSA.Obj.El I' → q4.Wire), a ≍ a' → Knobs.pi a ≍ Knobs.pi a') q38 (D q31) (eq_of_heq q32) (fun i => (X q30).wire) (fun i => (X q31).wire) q33 :)
   have q41 := RichMeta.Knot.plug (OnKernel.all q40) (Petit.knotted hd)
   have q50 := fun (q42 : NSA.Obj.El I) (q43 : NSA.Obj.El I) (q44 : NSA.Obj.El (D q42) ≍ NSA.Obj.El (D q43)) (q45 : ∀ (x : NSA.Obj.El (D q42)) (y : NSA.Obj.El (D q43)), x ≍ y → (X q42).wire ≍ (X q43).wire) => have q49 := (fun
     (q46 : NSA.Obj.El (D q42)) (q47 : NSA.Obj.El (D q43)) (q48 : q46 ≍ q47) => q45 _ _ q48 :); (RichMeta.Knot.lambdaEq _ _ _ _ _ _ q44 q49 :)
   have q55 := fun (q51 : NSA.Obj.El I) (q52 : NSA.Obj.El I) (q53 : D q51 ≍ D q52) => @Eq.ndrec Obj (D q51) (fun I' => NSA.Obj.El (D q51) ≍ NSA.Obj.El I') (@HEq.refl Type (NSA.Obj.El (D q51))) (D q52) (eq_of_heq q53)
   have q56 := RichMeta.Knot.plug (OnKernel.all q55) (Petit.knotted hd)
   have q64 := fun (q57 : NSA.Obj.El I) (q58 : NSA.Obj.El I) (q59 : X q57 ≍ X q58) (q60 : NSA.Obj.El (D q57)) (q61 : NSA.Obj.El (D q58)) (q62 : q60 ≍ q61) => @Eq.ndrec (HX.Obj C) (X q57) (fun self' => (X q57).wire ≍ self'.wire)
     (@HEq.refl q4.Wire ((X q57).wire)) (X q58) (eq_of_heq q59)
   have q65 := RichMeta.Knot.plug (OnKernel.all q64) (@Petit.knotted I _ _ _ X hx)
   have q66 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q50) q56) q65
   have q67 := RichMeta.Knot.plug q29 (RichMeta.Knot.plug q41 q66)
   have q84 := fun (q68 : NSA.Obj.El I) (q69 : NSA.Obj.El I) (q70 : D q68 ≍ D q69) (q71 : (fun (x : NSA.Obj.El (D q68)) => X q68) ≍ fun (x : NSA.Obj.El (D q69)) => X q69) => have q82 := (fun (q72 : Scale.Small G (D q68))
     (q73 : Scale.Small G (D q68)) (q74 : q72 ≍ q73) => have q80 := (fun (q75 : NSA.Obj.El (D q68) → HX.Obj C) (q76 : NSA.Obj.El (D q68) → HX.Obj C) (q77 : q75 ≍ q76) => have q78 := (@HEq.refl (C.Zone (Knobs.pi fun i => (q75 i).wire))
     (piNum q75) :); (@Eq.ndrec (NSA.Obj.El (D q68) → HX.Obj C) q75 (fun X' => piNum q75 ≍ piNum X') q78 q76 (eq_of_heq q77) :) :); (@Eq.ndrec _ q72 (fun inst' => ∀ (X X' : NSA.Obj.El
     (D q68) → HX.Obj C), X ≍ X' → piNum X ≍ piNum X') q80 q73 (@eq_of_heq _ q72 q73 q74) :) :);
     (@Eq.ndrec Obj (D q68) (fun I' => ∀ (inst : Scale.Small G (D q68)) (inst' : Scale.Small G I'), inst ≍ inst' → ∀ (X : NSA.Obj.El (D q68) → HX.Obj C) (X' : NSA.Obj.El I' → HX.Obj C), X ≍ X' → piNum X ≍ piNum X') q82 (D q69)
        (eq_of_heq q70) (sm q68) (sm q69) (RichMeta.Knot.proof (sm q68) (sm q69)) (fun x => X q68) (fun x => X q69) q71 :)
   have q85 := RichMeta.Knot.plug (OnKernel.all q84) (Petit.knotted hd)
   have q94 := fun (q86 : NSA.Obj.El I) (q87 : NSA.Obj.El I) (q88 : NSA.Obj.El (D q86) ≍ NSA.Obj.El (D q87)) (q89 : X q86 ≍ X q87) => have q93 := (fun (q90 : NSA.Obj.El (D q86)) (q91 : NSA.Obj.El (D q87)) (q92 : q90 ≍ q91) => q89 :);
     (RichMeta.Knot.lambdaEq _ _ _ _ _ _ q88 q93 :)
   have q95 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q94) q56) (@Petit.knotted I _ _ _ X hx)
   have q96 := RichMeta.Knot.plug q67 (RichMeta.Knot.plug q85 q95)
   have q119 := fun (q97 : NSA.Obj.El I) (q98 : NSA.Obj.El I) (q99 : D q97 ≍ D q98) (q100 : (fun (i : NSA.Obj.El (D q97)) => (X q97).wire) ≍ fun (i : NSA.Obj.El (D q98)) => (X q98).wire) (q101 : (fun (i : NSA.Obj.El (D q97)) =>
     (X q97).den) ≍ fun (i : NSA.Obj.El (D q98)) => (X q98).den) => have q117 := (fun (q102 : Scale.Small G (D q97)) (q103 : Scale.Small G (D q97)) (q104 : q102 ≍ q103) => have q115 := (fun (q105 : NSA.Obj.El (D q97) → q4.Wire)
     (q106 : NSA.Obj.El (D q97) → q4.Wire) (q107 : q105 ≍ q106) => have q113 := (fun (q108 : (i : NSA.Obj.El (D q97)) → C.Zone (q105 i)) (q109 : (i : NSA.Obj.El (D q97)) → C.Zone (q105 i)) (q110 : q108 ≍ q109) => have q111 := (@HEq.refl
     (C.Zone (Knobs.pi q105)) (Zone.pi q108) :); (@Eq.ndrec ((i : NSA.Obj.El (D q97)) → C.Zone (q105 i)) q108 (fun U' => Zone.pi q108 ≍ Zone.pi U') q111 q109 (eq_of_heq q110) :) :); (@Eq.ndrec (NSA.Obj.El (D q97) → q4.Wire) q105 (fun W' =>
     ∀ (U : (i : NSA.Obj.El (D q97)) → C.Zone (q105 i)) (U' : (i : NSA.Obj.El (D q97)) → C.Zone (W' i)), U ≍ U' → Zone.pi U ≍ Zone.pi U') q113 q106 (eq_of_heq q107) :) :); (@Eq.ndrec _ q102 (fun inst' => ∀ (W W' : NSA.Obj.El
     (D q97) → q4.Wire), W ≍ W' → ∀ (U : (i : NSA.Obj.El (D q97)) → C.Zone (W i)) (U' : (i : NSA.Obj.El (D q97)) → C.Zone (W' i)), U ≍ U' → Zone.pi U ≍ Zone.pi U') q115 q103 (@eq_of_heq _ q102 q103 q104) :) :);
     (@Eq.ndrec Obj (D q97) (fun I' => ∀ (inst : Scale.Small G (D q97)) (inst' : Scale.Small G I'), inst ≍ inst' → ∀ (W : NSA.Obj.El (D q97) → q4.Wire) (W' : NSA.Obj.El I' → q4.Wire), W ≍ W' → ∀ (U : (i : NSA.Obj.El (D q97)) → C.Zone (W i))
        (U' : (i : NSA.Obj.El I') → C.Zone (W' i)), U ≍ U' → Zone.pi U ≍ Zone.pi U') q117 (D q98) (eq_of_heq q99) (sm q97) (sm q98) (RichMeta.Knot.proof (sm q97) (sm q98)) (fun i => (X q97).wire) (fun i => (X q98).wire) q100 (fun i =>
        (X q97).den) (fun i => (X q98).den) q101 :)
   have q120 := RichMeta.Knot.plug (OnKernel.all q119) (Petit.knotted hd)
   have q129 := fun (q121 : NSA.Obj.El I) (q122 : NSA.Obj.El I) (q123 : NSA.Obj.El (D q121) ≍ NSA.Obj.El (D q122)) (q124 : ∀ (x : NSA.Obj.El (D q121)) (y : NSA.Obj.El (D q122)), x ≍ y → (X q121).den ≍ (X q122).den) => have q128 := (fun
     (q125 : NSA.Obj.El (D q121)) (q126 : NSA.Obj.El (D q122)) (q127 : q125 ≍ q126) => q124 _ _ q127 :); (RichMeta.Knot.lambdaEq _ _ _ _ _ _ q123 q128 :)
   have q137 := fun (q130 : NSA.Obj.El I) (q131 : NSA.Obj.El I) (q132 : X q130 ≍ X q131) (q133 : NSA.Obj.El (D q130)) (q134 : NSA.Obj.El (D q131)) (q135 : q133 ≍ q134) => @Eq.ndrec (HX.Obj C) (X q130) (fun self' => (X q130).den ≍ self'.den)
     (@HEq.refl (C.Zone (X q130).wire) ((X q130).den)) (X q131) (eq_of_heq q132)
   have q138 := RichMeta.Knot.plug (OnKernel.all q137) (@Petit.knotted I _ _ _ X hx)
   have q139 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q129) q56) q138
   have q140 := RichMeta.Knot.plug (RichMeta.Knot.plug q120 q66) q139
   let q146 := internalSpace Dyn
   let q156 := internalSpace Dyn
   let q160 := internalSpace Dyn
   let q174 := C.zoneSpace
   let q175 := Space.prod q160 (Space.prod q174 q174)
   have q194 := fun (q141 : Probe) => have q192 := (fun (q142 : Probe) (q143 : NSA.Obj.El (Arr q142.obj q141.obj)) (q144 : NSA.Obj.El q142.obj → NSA.Obj.El I) (q145 : Plot q144) => have q147 := (@Knobs.Coherent.legal_pi _
     (@Sig.coherent G κ) q142 :); have q148 := (Plot.app q147 (Plot.app (Petit.legal hd q142) q145) :); have q150 := (fun (q149 : NSA.Obj.El q142.obj) => @Sig.arity _ κ _ (sm (q144 q149)) :);
     have q151 := (@Plot.app _ _ _ _ _ _ _ _ q148 q150 (plot_proof q150) :); have q159 := (fun (q152 : Probe) (q153 : NSA.Obj.El (Arr q152.obj q142.obj)) (q154 : (j : NSA.Obj.El q152.obj) → NSA.Obj.El (D (q144 (ieval q153 j))))
     (q155 : Plot q154) => have q157 := (Plot.app (@legal_ieval_const q152.obj q142.obj q153 q152) (plot_id q152) :); have q158 := (Plot.app (Petit.legal hx q152) (Plot.app (Plot.asLegal q145 q152) q157) :); (Plot.app
     (@legal_wire G κ C q152) q158 :) :); have q161 := (@plot_fun q142 (fun i => NSA.Obj.El (D (q144 i))) (fun i x => q4.Wire) q156 q160 (fun i => instLawElInternalSpaceDyn (D (q144 i))) (fun i x => q4.wireLaw) (fun i i_1 => (X
     (q144 i)).wire) q159 :); have q162 := (Plot.app (@Obj.legal_mk G κ C q142) (Plot.app q151 q161) :); have q163 := (Plot.app (@legal_piNum G κ C q142) (Plot.app (Petit.legal hd q142) q145) :); have q165 := (fun
     (q164 : NSA.Obj.El q142.obj) => sm (q144 q164) :); have q166 := (@Plot.app _ _ _ _ _ _ _ _ q163 q165 (plot_proof q165) :); have q173 := (fun (q167 : Probe) (q168 : NSA.Obj.El (Arr q167.obj q142.obj))
     (q169 : (j : NSA.Obj.El q167.obj) → NSA.Obj.El (D (q144 (ieval q168 j)))) (q170 : Plot q169) => have q171 := (Plot.app (@legal_ieval_const q167.obj q142.obj q168 q167) (plot_id q167) :); (Plot.app (Petit.legal hx q167) (Plot.app
     (Plot.asLegal q145 q167) q171) :) :); have q176 := (@plot_fun q142 (fun i => NSA.Obj.El (D (q144 i))) (fun i x => HX.Obj C) q156 q175 (fun i => instLawElInternalSpaceDyn (D (q144 i))) (fun i x => instLawProdInternalSpaceDynZoneSpace)
     (fun i x => X (q144 i)) q173 :); have q177 := (Plot.app (@Zone.legal_pi G κ C q142) (Plot.app (Petit.legal hd q142) q145) :); have q178 := (@Plot.app _ _ _ _ _ _ _ _ q177 q165 (plot_proof q165) :); have q185 := (fun (q179 : Probe)
     (q180 : NSA.Obj.El (Arr q179.obj q142.obj)) (q181 : (j : NSA.Obj.El q179.obj) → NSA.Obj.El (D (q144 (ieval q180 j)))) (q182 : Plot q181) => have q183 := (Plot.app (@legal_ieval_const q179.obj q142.obj q180 q179) (plot_id q179) :);
     have q184 := (Plot.app (Petit.legal hx q179) (Plot.app (Plot.asLegal q145 q179) q183) :); (Plot.app (@legal_den G κ C q179) q184 :) :); have q186 := (@plot_fun q142 (fun i => NSA.Obj.El (D (q144 i))) (fun i x => C.Zone (X
     (q144 i)).wire) q156 q174 (fun i => instLawElInternalSpaceDyn (D (q144 i))) (fun i x => C.zoneLaw (X (q144 i)).wire) (fun i i_1 => (X (q144 i)).den) q185 :); have q187 := (Plot.app (Plot.app q162 (Plot.app q166 q176)) (Plot.app
     (Plot.app q178 q161) q186) :); have q190 := (fun (q188 : NSA.Obj.El q142.obj) => @pi._proof_2 _ κ C _ (sm (q144 q188)) (fun x => X (q144 q188)) :); (@Plot.app _ _ _ _ _ _ _ _ q187 q190 (@plot_proof q142 _ q190) :) :);
     (@plot_fun q141 (fun i => NSA.Obj.El I) (fun i x => HX.Obj C) q146 q175 (fun i => instLawElInternalSpaceDyn I) (fun i x => instLawProdInternalSpaceDynZoneSpace) (fun (i : NSA.Obj.El q141.obj) (i_1 : NSA.Obj.El I) =>
        { wire := Knobs.pi fun (i : NSA.Obj.El (D i_1)) => (X i_1).wire, num := piNum fun (x : NSA.Obj.El (D i_1)) => X i_1, den := Zone.pi fun (i : NSA.Obj.El (D i_1)) => (X i_1).den, le := q27 fun (x : NSA.Obj.El (D i_1)) =>
            X i_1 }) q192 :)
   have q195 := Petit.of_knotted (RichMeta.Knot.plug q96 q140) q194
   have q211 := fun (q196 : Probe) => have q209 := (fun (q197 : Probe) (q198 : NSA.Obj.El (Arr q197.obj q196.obj)) (q199 : NSA.Obj.El q197.obj → NSA.Obj.El I) (q200 : Plot q199) => have q207 := (fun (q201 : Probe) (q202 : NSA.Obj.El
     (Arr q201.obj q197.obj)) (q203 : (j : NSA.Obj.El q201.obj) → NSA.Obj.El (D (q199 (ieval q202 j)))) (q204 : Plot q203) => have q205 := (Plot.app (@legal_ieval_const q201.obj q197.obj q202 q201) (plot_id q201) :); (Plot.app
     (Petit.legal hx q201) (Plot.app (Plot.asLegal q200 q201) q205) :) :); (@plot_fun q197 (fun i => NSA.Obj.El (D (q199 i))) (fun i x => HX.Obj C) q156 q175 (fun i => instLawElInternalSpaceDyn (D (q199 i))) (fun i x =>
     instLawProdInternalSpaceDynZoneSpace) (fun i x => X (q199 i)) q207 :) :); (@plot_fun q196 (fun i => NSA.Obj.El I) (fun i x => NSA.Obj.El (D x) → HX.Obj C) q146 (Space.hom q156 q175) (fun i => instLawElInternalSpaceDyn I) (fun i x =>
                                                                                  instLawForallHom) (fun i i_1 x => X i_1) q209 :)
   have q212 := @rich_pi _ _ _ qi1 _ _ sm _ _ (Petit.of_knotted q95 q211) hu
   have q239 := @Obj.prod._proof_1 G κ C
   have q240 := fun (q213 : NSA.Obj.El I) (q214 : NSA.Obj.El I) => have q216 := (sm q213 :); let q217 := (Obj.pi fun (x : NSA.Obj.El (D q213)) => X q213 :); let q218 := (Knobs.prod (X q213).wire q217.wire :); have q219 := (sm q214 :);
     let q220 := (Obj.pi fun (x : NSA.Obj.El (D q214)) => X q214 :); fun (q215 : q218 ≍ Knobs.prod (X q214).wire q220.wire) (q221 : Zone.prod (X q213).num q217.num ≍ Zone.prod (X q214).num q220.num) (q222 : Zone.prod
     (X q213).den q217.den ≍ Zone.prod (X q214).den q220.den) => have q237 := (fun (q223 : C.Zone q218) (q224 : C.Zone q218) (q225 : q223 ≍ q224) => have q235 := (fun (q226 : C.Zone q218) (q227 : C.Zone q218) (q228 : q226 ≍ q227) =>
     have q233 := (fun (q229 : q226 ≤ q223) (q230 : q226 ≤ q223) (q231 : q229 ≍ q230) => @Eq.ndrec _ q229 (fun (le' : q226 ≤ q223) =>
     { wire := q218, num := q223, den := q226, le := q229 : HX.Obj C } ≍ { wire := q218, num := q223, den := q226, le := le' : HX.Obj C }) (@HEq.refl _ _) q230 (@eq_of_heq _ q229 q230 q231) :); (@Eq.ndrec _ _ (fun (den' : C.Zone q218) =>
     ∀ (le : q226 ≤ q223) (le' : den' ≤ q223), le ≍ le' → { wire := q218, num := q223, den := q226, le := le : HX.Obj C } ≍ { wire := q218, num := q223, den := den', le := le' : HX.Obj C }) q233 _ (@eq_of_heq _ q226 q227 q228) :) :);
     (@Eq.ndrec _ _ (fun (num' : C.Zone q218) => ∀ (den den' : C.Zone q218), den ≍ den' → ∀ (le : den ≤ q223)
     (le' : den' ≤ num'), le ≍ le' → { wire := q218, num := q223, den := den, le := le : HX.Obj C } ≍ { wire := q218, num := num', den := den', le := le' : HX.Obj C }) q235 _ (@eq_of_heq _ q223 q224 q225) :) :);
     (@Eq.ndrec q4.Wire q218 (fun (wire' : q4.Wire) => ∀ (num : C.Zone q218) (num' : C.Zone wire'), num ≍ num' → ∀ (den : C.Zone q218) (den' : C.Zone wire'), den ≍ den' → ∀ (le : den ≤ num)
        (le' : den' ≤ num'), le ≍ le' → { wire := q218, num := num, den := den, le := le : HX.Obj C } ≍ { wire := wire', num := num', den := den', le := le' : HX.Obj C }) q237 (Knobs.prod (X q214).wire q220.wire) (eq_of_heq q215) (Zone.prod
        (X q213).num q217.num) (Zone.prod (X q214).num q220.num) q221 (Zone.prod (X q213).den q217.den) (Zone.prod (X q214).den q220.den) q222 (@Obj.prod._proof_1 G κ C (X q213) q217) (@Obj.prod._proof_1 G κ C (X q214) q220)
        (@RichMeta.Knot.proof _ _ (@Obj.prod._proof_1 G κ C (X q213) q217) (@Obj.prod._proof_1 G κ C (X q214) q220)) :)
   have q241 := @OnKernel.all.{3} I (fun (i j : NSA.Obj.El I) => Knobs.prod (X i).wire (wire (C := C) (Obj.pi (I := D i) fun (x : NSA.Obj.El (D i)) => X i)) ≍ Knobs.prod (X j).wire (wire (C := C) (Obj.pi (I := D j) fun (x : NSA.Obj.El
     (D j)) => X j)) → HEq (α := C.Zone (Knobs.prod (X i).wire (wire (C := C) (Obj.pi (I := D i) fun (x : NSA.Obj.El (D i)) => X i)))) (Zone.prod (X i).num (num (Obj.pi (I := D i) fun (x : NSA.Obj.El (D i)) => X i))) (β := C.Zone
     (Knobs.prod (X j).wire (wire (C := C) (Obj.pi (I := D j) fun (x : NSA.Obj.El (D j)) => X j)))) (Zone.prod (X j).num (num (Obj.pi (I := D j) fun (x : NSA.Obj.El (D j)) => X j))) → HEq (α := C.Zone (Knobs.prod (X i).wire (wire (C := C)
     (Obj.pi (I := D i) fun (x : NSA.Obj.El (D i)) => X i)))) (Zone.prod (X i).den (den (Obj.pi (I := D i) fun (x : NSA.Obj.El (D i)) => X i))) (β := C.Zone (Knobs.prod (X j).wire (wire (C := C) (Obj.pi (I := D j) fun (x : NSA.Obj.El
     (D j)) => X j)))) (Zone.prod (X j).den (den (Obj.pi (I := D j) fun (x : NSA.Obj.El (D j)) =>
     X j))) → { wire := Knobs.prod (X i).wire (wire (C := C) (Obj.pi (I := D i) fun (x : NSA.Obj.El (D i)) => X i)), num := Zone.prod (X i).num (num (Obj.pi (I := D i) fun (x : NSA.Obj.El (D i)) => X i)), den := Zone.prod (X i).den (den
                  (Obj.pi (I := D i) fun (x : NSA.Obj.El (D i)) => X i)), le := q239 (X i) (Obj.pi (I := D i) fun (x : NSA.Obj.El (D i)) =>
                  X i) : HX.Obj C } ≍ { wire := Knobs.prod (X j).wire (wire (C := C) (Obj.pi (I := D j) fun (x : NSA.Obj.El (D j)) => X j)), num := Zone.prod (X j).num (num (Obj.pi (I := D j) fun (x : NSA.Obj.El (D j)) =>
                                          X j)), den := Zone.prod (X j).den (den (Obj.pi (I := D j) fun (x : NSA.Obj.El (D j)) => X j)), le := q239 (X j) (Obj.pi (I := D j) fun (x : NSA.Obj.El (D j)) => X j) : HX.Obj C }) q240
   have q255 := fun (q242 : NSA.Obj.El I) (q243 : NSA.Obj.El I) (q244 : (X q242).wire ≍ (X q243).wire) => have q246 := (sm q242 :); have q247 := (sm q243 :); fun (q245 : (Obj.pi fun (x : NSA.Obj.El (D q242)) => X q242).wire ≍ (Obj.pi fun
     (x : NSA.Obj.El (D q243)) => X q243).wire) => have q253 := (fun (q248 : q4.Wire) (q249 : q4.Wire) (q250 : q248 = q249) => have q251 := (@HEq.refl q4.Wire (Knobs.prod (X q242).wire q248) :); (@Eq.ndrec _ q248 (fun a' => Knobs.prod
     (X q242).wire q248 ≍ Knobs.prod (X q242).wire a') q251 q249 q250 :) :); (@Eq.ndrec q4.Wire ((X q242).wire) (fun a' => ∀ (a a'_1 : q4.Wire), a = a'_1 → Knobs.prod (X q242).wire a ≍ Knobs.prod a' a'_1) q253 ((X q243).wire)
                                                                                (eq_of_heq q244) ((Obj.pi fun (x : NSA.Obj.El (D q242)) => X q242).wire) ((Obj.pi fun (x : NSA.Obj.El (D q243)) => X q243).wire) (eq_of_heq q245) :)
   have q260 := fun (q256 : NSA.Obj.El I) (q257 : NSA.Obj.El I) (q258 : X q256 ≍ X q257) => @Eq.ndrec (HX.Obj C) (X q256) (fun self' => (X q256).wire ≍ self'.wire) (@HEq.refl q4.Wire ((X q256).wire)) (X q257) (eq_of_heq q258)
   have q261 := RichMeta.Knot.plug (OnKernel.all q260) (Petit.knotted hx)
   have q282 := fun (q262 : Probe) => have q280 := (fun (q263 : Probe) (q264 : NSA.Obj.El (Arr q263.obj q262.obj)) (q265 : NSA.Obj.El q263.obj → NSA.Obj.El I) (q266 : Plot q265) => have q267 := (@Knobs.Coherent.legal_pi _
     (@Sig.coherent G κ) q263 :); have q268 := (Plot.app q267 (Plot.app (Petit.legal hd q263) q266) :); have q270 := (fun (q269 : NSA.Obj.El q263.obj) => @Sig.arity _ κ _ (sm (q265 q269)) :);
     have q271 := (@Plot.app _ _ _ _ _ _ _ _ q268 q270 (plot_proof q270) :); have q278 := (fun (q272 : Probe) (q273 : NSA.Obj.El (Arr q272.obj q263.obj)) (q274 : (j : NSA.Obj.El q272.obj) → NSA.Obj.El (D (q265 (ieval q273 j))))
     (q275 : Plot q274) => have q276 := (Plot.app (@legal_ieval_const q272.obj q263.obj q273 q272) (plot_id q272) :); have q277 := (Plot.app (Petit.legal hx q272) (Plot.app (Plot.asLegal q266 q272) q276) :); (Plot.app
     (@legal_wire G κ C q272) q277 :) :); have q279 := (@plot_fun q263 (fun i => NSA.Obj.El (D (q265 i))) (fun i x => q4.Wire) q156 q160 (fun i => instLawElInternalSpaceDyn (D (q265 i))) (fun i x => q4.wireLaw) (fun i i_1 => (X
     (q265 i)).wire) q278 :); (Plot.app q271 q279 :) :); (@plot_fun q262 (fun i => NSA.Obj.El I) (fun i x => q4.Wire) q146 q160 (fun i => instLawElInternalSpaceDyn I) (fun i x => q4.wireLaw) (fun (i : NSA.Obj.El q262.obj)
                                                            (i_1 : NSA.Obj.El I) => Knobs.pi fun (i : NSA.Obj.El (D i_1)) => (X i_1).wire) q280 :)
   have q283 := Petit.of_knotted (RichMeta.Knot.plug q41 q66) q282
   have q284 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q255) q261) (Petit.knotted q283)
   have q310 := fun (q285 : NSA.Obj.El I) (q286 : NSA.Obj.El I) (q287 : (X q285).wire ≍ (X q286).wire) => have q289 := (sm q285 :); have q290 := (sm q286 :); fun (q288 : (Obj.pi fun (x : NSA.Obj.El (D q285)) => X q285).wire ≍ (Obj.pi fun
     (x : NSA.Obj.El (D q286)) => X q286).wire) (q291 : (X q285).num ≍ (X q286).num) (q292 : (Obj.pi fun (x : NSA.Obj.El (D q285)) => X q285).num ≍ (Obj.pi fun (x : NSA.Obj.El (D q286)) => X q286).num) => have q308 := (fun (q293 : q4.Wire)
     (q294 : q4.Wire) (q295 : q293 = q294) => have q306 := (fun (q296 : C.Zone (X q285).wire) (q297 : C.Zone (X q285).wire) (q298 : q296 ≍ q297) => have q304 := (fun (q299 : C.Zone q293) (q300 : C.Zone q293) (q301 : q299 ≍ q300) =>
     have q302 := (@HEq.refl (C.Zone (Knobs.prod (X q285).wire q293)) (Zone.prod q296 q299) :); (@Eq.ndrec (C.Zone q293) q299 (fun V' => Zone.prod q296 q299 ≍ Zone.prod q296 V') q302 q300 (eq_of_heq q301) :) :); (@Eq.ndrec _ _ (fun U' =>
     ∀ (V V' : C.Zone q293), V ≍ V' → Zone.prod q296 V ≍ Zone.prod U' V') q304 _ (eq_of_heq q298) :) :); (@Eq.ndrec _ _ (fun B' => ∀ (U U' : C.Zone (X q285).wire), U ≍ U' → ∀ (V : C.Zone q293)
     (V' : C.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q306 _ q295 :) :); (@Eq.ndrec q4.Wire ((X q285).wire) (fun A' => ∀ (B B' : q4.Wire), B = B' → ∀ (U : C.Zone (X q285).wire) (U' : C.Zone A'), U ≍ U' → ∀ (V : C.Zone B)
                                                                                       (V' : C.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q308 ((X q286).wire) (eq_of_heq q287) ((Obj.pi fun (x : NSA.Obj.El (D q285)) => X q285).wire)
                                                                                       ((Obj.pi fun (x : NSA.Obj.El (D q286)) => X q286).wire) (eq_of_heq q288) ((X q285).num) ((X q286).num) q291 ((Obj.pi fun x => X q285).num) ((Obj.pi
                                                                                       fun x => X q286).num) q292 :)
   have q311 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q310) q261) (Petit.knotted q283)
   have q316 := fun (q312 : NSA.Obj.El I) (q313 : NSA.Obj.El I) (q314 : X q312 ≍ X q313) => @Eq.ndrec (HX.Obj C) (X q312) (fun self' => (X q312).num ≍ self'.num) (@HEq.refl (C.Zone (X q312).wire) ((X q312).num)) (X q313) (eq_of_heq q314)
   have q317 := RichMeta.Knot.plug (OnKernel.all q316) (Petit.knotted hx)
   have q337 := fun (q318 : Probe) => have q335 := (fun (q319 : Probe) (q320 : NSA.Obj.El (Arr q319.obj q318.obj)) (q321 : NSA.Obj.El q319.obj → NSA.Obj.El I) (q322 : Plot q321) => have q323 := (Plot.app (@legal_piNum G κ C q319) (Plot.app
     (Petit.legal hd q319) q322) :); have q325 := (fun (q324 : NSA.Obj.El q319.obj) => sm (q321 q324) :); have q326 := (@Plot.app _ _ _ _ _ _ _ _ q323 q325 (plot_proof q325) :); have q333 := (fun (q327 : Probe) (q328 : NSA.Obj.El
     (Arr q327.obj q319.obj)) (q329 : (j : NSA.Obj.El q327.obj) → NSA.Obj.El (D (q321 (ieval q328 j)))) (q330 : Plot q329) => have q331 := (Plot.app (@legal_ieval_const q327.obj q319.obj q328 q327) (plot_id q327) :); (Plot.app
     (Petit.legal hx q327) (Plot.app (Plot.asLegal q322 q327) q331) :) :); have q334 := (@plot_fun q319 (fun i => NSA.Obj.El (D (q321 i))) (fun i x => HX.Obj C) q156 q175 (fun i => instLawElInternalSpaceDyn (D (q321 i))) (fun i x =>
     instLawProdInternalSpaceDynZoneSpace) (fun i x => X (q321 i)) q333 :); (Plot.app q326 q334 :) :);
     (@plot_fun q318 (fun i => NSA.Obj.El I) (fun (i : NSA.Obj.El q318.obj) (x : NSA.Obj.El I) => C.Zone (Knobs.pi fun (i : NSA.Obj.El (D x)) => (X x).wire)) q146 q174 (fun i => instLawElInternalSpaceDyn I) (fun i x => C.zoneLaw (Knobs.pi
        fun i => (X x).wire)) (fun i i_1 => piNum fun x => X i_1) q335 :)
   have q338 := Petit.of_knotted (RichMeta.Knot.plug q85 q95) q337
   have q339 := RichMeta.Knot.plug (RichMeta.Knot.plug q311 q317) (Petit.knotted q338)
   have q340 := RichMeta.Knot.plug (RichMeta.Knot.plug q241 q284) q339
   have q366 := fun (q341 : NSA.Obj.El I) (q342 : NSA.Obj.El I) (q343 : (X q341).wire ≍ (X q342).wire) => have q345 := (sm q341 :); have q346 := (sm q342 :); fun (q344 : (Obj.pi fun (x : NSA.Obj.El (D q341)) => X q341).wire ≍ (Obj.pi fun
     (x : NSA.Obj.El (D q342)) => X q342).wire) (q347 : (X q341).den ≍ (X q342).den) (q348 : (Obj.pi fun (x : NSA.Obj.El (D q341)) => X q341).den ≍ (Obj.pi fun (x : NSA.Obj.El (D q342)) => X q342).den) => have q364 := (fun (q349 : q4.Wire)
     (q350 : q4.Wire) (q351 : q349 = q350) => have q362 := (fun (q352 : C.Zone (X q341).wire) (q353 : C.Zone (X q341).wire) (q354 : q352 ≍ q353) => have q360 := (fun (q355 : C.Zone q349) (q356 : C.Zone q349) (q357 : q355 ≍ q356) =>
     have q358 := (@HEq.refl (C.Zone (Knobs.prod (X q341).wire q349)) (Zone.prod q352 q355) :); (@Eq.ndrec (C.Zone q349) q355 (fun V' => Zone.prod q352 q355 ≍ Zone.prod q352 V') q358 q356 (eq_of_heq q357) :) :); (@Eq.ndrec _ _ (fun U' =>
     ∀ (V V' : C.Zone q349), V ≍ V' → Zone.prod q352 V ≍ Zone.prod U' V') q360 _ (eq_of_heq q354) :) :); (@Eq.ndrec _ _ (fun B' => ∀ (U U' : C.Zone (X q341).wire), U ≍ U' → ∀ (V : C.Zone q349)
     (V' : C.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q362 _ q351 :) :); (@Eq.ndrec q4.Wire ((X q341).wire) (fun A' => ∀ (B B' : q4.Wire), B = B' → ∀ (U : C.Zone (X q341).wire) (U' : C.Zone A'), U ≍ U' → ∀ (V : C.Zone B)
                                                                                       (V' : C.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q364 ((X q342).wire) (eq_of_heq q343) ((Obj.pi fun (x : NSA.Obj.El (D q341)) => X q341).wire)
                                                                                       ((Obj.pi fun (x : NSA.Obj.El (D q342)) => X q342).wire) (eq_of_heq q344) ((X q341).den) ((X q342).den) q347 ((Obj.pi fun x => X q341).den) ((Obj.pi
                                                                                       fun x => X q342).den) q348 :)
   have q367 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q366) q261) (Petit.knotted q283)
   have q372 := fun (q368 : NSA.Obj.El I) (q369 : NSA.Obj.El I) (q370 : X q368 ≍ X q369) => @Eq.ndrec (HX.Obj C) (X q368) (fun self' => (X q368).den ≍ self'.den) (@HEq.refl (C.Zone (X q368).wire) ((X q368).den)) (X q369) (eq_of_heq q370)
   have q373 := RichMeta.Knot.plug (OnKernel.all q372) (Petit.knotted hx)
   have q401 := fun (q374 : Probe) => have q399 := (fun (q375 : Probe) (q376 : NSA.Obj.El (Arr q375.obj q374.obj)) (q377 : NSA.Obj.El q375.obj → NSA.Obj.El I) (q378 : Plot q377) => have q379 := (Plot.app (@Zone.legal_pi G κ C q375)
     (Plot.app (Petit.legal hd q375) q378) :); have q381 := (fun (q380 : NSA.Obj.El q375.obj) => sm (q377 q380) :); have q382 := (@Plot.app _ _ _ _ _ _ _ _ q379 q381 (plot_proof q381) :); have q389 := (fun (q383 : Probe) (q384 : NSA.Obj.El
     (Arr q383.obj q375.obj)) (q385 : (j : NSA.Obj.El q383.obj) → NSA.Obj.El (D (q377 (ieval q384 j)))) (q386 : Plot q385) => have q387 := (Plot.app (@legal_ieval_const q383.obj q375.obj q384 q383) (plot_id q383) :); have q388 := (Plot.app
     (Petit.legal hx q383) (Plot.app (Plot.asLegal q378 q383) q387) :); (Plot.app (@legal_wire G κ C q383) q388 :) :); have q390 := (@plot_fun q375 (fun i => NSA.Obj.El (D (q377 i))) (fun i x => q4.Wire) q156 q160 (fun i =>
     instLawElInternalSpaceDyn (D (q377 i))) (fun i x => q4.wireLaw) (fun i i_1 => (X (q377 i)).wire) q389 :); have q397 := (fun (q391 : Probe) (q392 : NSA.Obj.El (Arr q391.obj q375.obj)) (q393 : (j : NSA.Obj.El q391.obj) → NSA.Obj.El (D
     (q377 (ieval q392 j)))) (q394 : Plot q393) => have q395 := (Plot.app (@legal_ieval_const q391.obj q375.obj q392 q391) (plot_id q391) :); have q396 := (Plot.app (Petit.legal hx q391) (Plot.app (Plot.asLegal q378 q391) q395) :);
     (Plot.app (@legal_den G κ C q391) q396 :) :); have q398 := (@plot_fun q375 (fun i => NSA.Obj.El (D (q377 i))) (fun i x => C.Zone (X (q377 i)).wire) q156 q174 (fun i => instLawElInternalSpaceDyn (D (q377 i))) (fun i x => C.zoneLaw (X
     (q377 i)).wire) (fun i i_1 => (X (q377 i)).den) q397 :); (Plot.app (Plot.app q382 q390) q398 :) :);
     (@plot_fun q374 (fun i => NSA.Obj.El I) (fun (i : NSA.Obj.El q374.obj) (x : NSA.Obj.El I) => C.Zone (Knobs.pi fun (i : NSA.Obj.El (D x)) => (X x).wire)) q146 q174 (fun i => instLawElInternalSpaceDyn I) (fun i x => C.zoneLaw (Knobs.pi
        fun i => (X x).wire)) (fun i i_1 => Zone.pi fun i => (X i_1).den) q399 :)
   have q402 := RichMeta.Knot.plug (RichMeta.Knot.plug q367 q373) (Petit.knotted (Petit.of_knotted q140 q401))
   have q438 := fun (q403 : Probe) => have q436 := (fun (q404 : Probe) (q405 : NSA.Obj.El (Arr q404.obj q403.obj)) (q406 : NSA.Obj.El q404.obj → NSA.Obj.El I) (q407 : Plot q406) => have q408 := (@Knobs.Coherent.legal_prod _
     (@Sig.coherent G κ) q404 :); have q409 := (Plot.app (@legal_wire G κ C q404) (Plot.app (Petit.legal hx q404) q407) :); have q410 := (Plot.app (@Obj.legal_pi G κ C q404) (Plot.app (Petit.legal hd q404) q407) :); have q412 := (fun
     (q411 : NSA.Obj.El q404.obj) => sm (q406 q411) :); have q413 := (@Plot.app _ _ _ _ _ _ _ _ q410 q412 (plot_proof q412) :); have q420 := (fun (q414 : Probe) (q415 : NSA.Obj.El (Arr q414.obj q404.obj))
     (q416 : (j : NSA.Obj.El q414.obj) → NSA.Obj.El (D (q406 (ieval q415 j)))) (q417 : Plot q416) => have q418 := (Plot.app (@legal_ieval_const q414.obj q404.obj q415 q414) (plot_id q414) :); (Plot.app (Petit.legal hx q414) (Plot.app
     (Plot.asLegal q407 q414) q418) :) :); have q421 := (@plot_fun q404 (fun i => NSA.Obj.El (D (q406 i))) (fun i x => HX.Obj C) q156 q175 (fun i => instLawElInternalSpaceDyn (D (q406 i))) (fun i x => instLawProdInternalSpaceDynZoneSpace)
     (fun i x => X (q406 i)) q420 :); have q422 := (Plot.app (@legal_wire G κ C q404) (Plot.app q413 q421) :); have q423 := (Plot.app (@Obj.legal_mk G κ C q404) (Plot.app (Plot.app q408 q409) q422) :); have q424 := (Plot.app (Plot.app
     (@Zone.legal_prod G κ C q404) q409) q422 :); have q425 := (Plot.app (@legal_num G κ C q404) (Plot.app (Petit.legal hx q404) q407) :); have q426 := (Plot.app (@legal_num G κ C q404) (Plot.app q413 q421) :); have q427 := (Plot.app q423
     (Plot.app (Plot.app q424 q425) q426) :); have q428 := (Plot.app (@legal_den G κ C q404) (Plot.app (Petit.legal hx q404) q407) :); have q429 := (Plot.app (@legal_den G κ C q404) (Plot.app q413 q421) :); have q430 := (Plot.app q427
     (Plot.app (Plot.app q424 q428) q429) :); have q434 := (fun (q431 : NSA.Obj.El q404.obj) => have q432 := (sm (q406 q431) :); (@Obj.prod._proof_1 G κ C (X (q406 q431)) (Obj.pi fun (x : NSA.Obj.El (D (q406 q431))) => X (q406 q431)) :) :);
     (@Plot.app _ _ _ _ _ _ _ _ q430 q434 (@plot_proof q404 _ q434) :) :); (@plot_fun q403 (fun i => NSA.Obj.El I) (fun i x => HX.Obj C) q146 q175 (fun i => instLawElInternalSpaceDyn I) (fun i x => instLawProdInternalSpaceDynZoneSpace) (fun
                                                                              (i : NSA.Obj.El q403.obj) (i_1 : NSA.Obj.El I) => { wire := Knobs.prod (X i_1).wire (Obj.pi fun (x : NSA.Obj.El (D i_1)) => X i_1).wire, num := Zone.prod
                                                                                                                                    (X i_1).num (Obj.pi fun (x : NSA.Obj.El (D i_1)) => X i_1).num, den := Zone.prod (X i_1).den (Obj.pi fun
                                                                                                                                    (x : NSA.Obj.El (D i_1)) => X i_1).den, le := q239 (X i_1) (Obj.pi fun (x : NSA.Obj.El (D i_1)) =>
                                                                              X i_1) }) q436 :)
   have q439 := Petit.of_knotted (RichMeta.Knot.plug q340 q402) q438
   have q459 := fun (q440 : NSA.Obj.El I) (q441 : NSA.Obj.El I) (q442 : X q440 ≍ X q441) => have q444 := (sm q440 :); have q445 := (sm q441 :); fun (q443 : (Obj.pi fun (x : NSA.Obj.El (D q440)) => X q440) ≍ Obj.pi fun (x : NSA.Obj.El
     (D q441)) => X q441) (q446 : Hom.diag (D q440) (X q440) ≍ Hom.diag (D q441) (X q441)) => have q457 := (fun (q447 : HX.Obj C) (q448 : HX.Obj C) (q449 : q447 = q448) => have q455 := (fun (q450 : Hom (X q440) q447) (q451 : Hom
     (X q440) q447) (q452 : q450 ≍ q451) => have q453 := (@HEq.refl (Obj.Sub (Obj.prod (X q440) q447)) q450.graph :); (@Eq.ndrec (Hom (X q440) q447) q450 (fun self' => q450.graph ≍ self'.graph) q453 q451 (eq_of_heq q452) :) :);
     (@Eq.ndrec _ _ (fun Y' => ∀ (self : Hom (X q440) q447) (self' : Hom (X q440) Y'), self ≍ self' → self.graph ≍ self'.graph) q455 _ q449 :) :);
     (@Eq.ndrec (HX.Obj C) (X q440) (fun X' => ∀ (Y Y' : HX.Obj C), Y = Y' → ∀ (self : Hom (X q440) Y) (self' : Hom X' Y'), self ≍ self' → self.graph ≍ self'.graph) q457 (X q441) (eq_of_heq q442) (Obj.pi fun (x : NSA.Obj.El (D q440)) =>
        X q440) (Obj.pi fun (x : NSA.Obj.El (D q441)) => X q441) (eq_of_heq q443) (Hom.diag (D q440) (X q440)) (Hom.diag (D q441) (X q441)) q446 :)
   have q460 := RichMeta.Knot.plug (OnKernel.all q459) (Petit.knotted hx)
   have q477 := fun (q461 : NSA.Obj.El I) (q462 : NSA.Obj.El I) (q463 : D q461 ≍ D q462) (q464 : X q461 ≍ X q462) => have q475 := (fun (q465 : Scale.Small G (D q461)) (q466 : Scale.Small G (D q461)) (q467 : q465 ≍ q466) => have q473 := (fun
     (q468 : HX.Obj C) (q469 : HX.Obj C) (q470 : q468 = q469) => have q471 := (@HEq.refl (Hom q468 (Obj.pi fun (x : NSA.Obj.El (D q461)) => q468)) (Hom.diag (D q461) q468) :); (@Eq.ndrec (HX.Obj C) q468 (fun X' => Hom.diag
     (D q461) q468 ≍ Hom.diag (D q461) X') q471 q469 q470 :) :); (@Eq.ndrec _ q465 (fun inst' => ∀ (X X' : HX.Obj C), X = X' → Hom.diag (D q461) X ≍ Hom.diag (D q461) X') q473 q466 (@eq_of_heq _ q465 q466 q467) :) :);
     (@Eq.ndrec Obj (D q461) (fun I' => ∀ (inst : Scale.Small G (D q461)) (inst' : Scale.Small G I'), inst ≍ inst' → ∀ (X X' : HX.Obj C), X = X' → Hom.diag (D q461) X ≍ Hom.diag I' X') q475 (D q462) (eq_of_heq q463) (sm q461) (sm q462)
        (RichMeta.Knot.proof (sm q461) (sm q462)) (X q461) (X q462) (eq_of_heq q464) :)
   have q478 := RichMeta.Knot.plug (OnKernel.all q477) (Petit.knotted hd)
   have q479 := RichMeta.Knot.plug (RichMeta.Knot.plug q460 (Petit.knotted q195)) (RichMeta.Knot.plug q478 (Petit.knotted hx))
   have q504 := fun (q480 : Probe) => have q502 := (fun (q481 : Probe) (q482 : NSA.Obj.El (Arr q481.obj q480.obj)) (q483 : NSA.Obj.El q481.obj → NSA.Obj.El I) (q484 : Plot q483) => have q485 := (Plot.app (@Hom.legal_graph G κ C q481)
     (Plot.app (Petit.legal hx q481) q484) :); have q486 := (Plot.app (@Obj.legal_pi G κ C q481) (Plot.app (Petit.legal hd q481) q484) :); have q488 := (fun (q487 : NSA.Obj.El q481.obj) => sm (q483 q487) :);
     have q489 := (@Plot.app _ _ _ _ _ _ _ _ q486 q488 (plot_proof q488) :); have q496 := (fun (q490 : Probe) (q491 : NSA.Obj.El (Arr q490.obj q481.obj)) (q492 : (j : NSA.Obj.El q490.obj) → NSA.Obj.El (D (q483 (ieval q491 j))))
     (q493 : Plot q492) => have q494 := (Plot.app (@legal_ieval_const q490.obj q481.obj q491 q490) (plot_id q490) :); (Plot.app (Petit.legal hx q490) (Plot.app (Plot.asLegal q484 q490) q494) :) :); have q497 := (@plot_fun q481 (fun i =>
     NSA.Obj.El (D (q483 i))) (fun i x => HX.Obj C) q156 q175 (fun i => instLawElInternalSpaceDyn (D (q483 i))) (fun i x => instLawProdInternalSpaceDynZoneSpace) (fun i x => X (q483 i)) q496 :); have q498 := (Plot.app
     (@Hom.legal_diag G κ C q481) (Plot.app (Petit.legal hd q481) q484) :); have q499 := (@Plot.app _ _ _ _ _ _ _ _ q498 q488 (plot_proof q488) :); have q500 := (Plot.app q499 (Plot.app (Petit.legal hx q481) q484) :); (Plot.app
     (Plot.app q485 (Plot.app q489 q497)) q500 :) :); (@plot_fun q480 (fun i => NSA.Obj.El I) (fun (i : NSA.Obj.El q480.obj) (x : NSA.Obj.El I) => Obj.Sub (Obj.prod (X x) (Obj.pi fun (x_1 : NSA.Obj.El (D x)) => X x))) q146 q174 (fun i =>
                                                         instLawElInternalSpaceDyn I) (fun i x => instLawZoneSpace) (fun i i_1 => (Hom.diag (D i_1) (X i_1)).graph) q502 :)
   have q505 := @rich_petit _ _ _ qi1 _ _ _ q439 (Petit.of_knotted q479 q504)
   exact @Hom.rich_preimage _ _ _ qi1 _ _ _ _ hx q195 q212 _ q505)

end Obj.Sub
end OAI.NumberTheory.RankCircuits.HX
