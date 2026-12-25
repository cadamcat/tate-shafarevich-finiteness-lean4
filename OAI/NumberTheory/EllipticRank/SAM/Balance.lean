-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.NSA.RAvg
public import OAI.NumberTheory.RankCircuits.Tally.NSA
public import OAI.NumberTheory.RankCircuits.HPerm

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

open Tally

variable {I J K : Obj.{0}} {G : Scale}

scoped instance (priority:=low) {I : Obj} [Testable I] : HFinite I := Testable.finite

-- As in OAI.NumberTheory.RankCircuits/SQ/Uniform, MW/Average.
scoped instance (priority:=low) [Nonempty I] [Nonempty J] : Nonempty (I ×ᵢ J) :=
  ⟨ipair Classical.ofNonempty Classical.ofNonempty⟩

scoped instance (priority:=low) [Nonempty J] : Nonempty (I ⟶ᵢ J) :=
  ⟨iconst _ Classical.ofNonempty⟩

example [Testable I] [Nonempty I] [Testable J] [Nonempty J]
    (f : I → J → G.R) (hf : Legal f) (b : G.R) :
    ravg (fun i => ravg fun j => b + f i j) =
      b + ravg (fun j => ravg fun i => f i j) := by
  (suffices q0 : ∀ (i : Obj.El I), (ravg fun j => b + f i j) = b + ravg fun i_1 => f i i_1 from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3 qi4
      let q4 : (Space.{1}) := internalSpace Dyn
      let q20 := Space.witness q4
      have q22 := fun (q1 : Probe) (q2 : Obj.El q1.obj → Obj.El I) (q3 : Plot q2) => have q5 := (@legal_auto _ _ _ (instAllLegalEl (GermKit.U.standard Type)) J q1 :); have q7 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
        (@legal_ravg.{0} G q1) q5) (fun (q6 : Obj.El q1.obj) => qi3) (plot_proof (fun (q6 : Obj.El q1.obj) => qi3)) :); have q9 := (fun (q8 : Obj.El q1.obj) => @instHFiniteOfTestable _ qi3 :); have q11 := (@Plot.app _ _ _ _ _ _ _ _
        (@Plot.app _ _ _ _ _ _ _ _ q7 q9 (plot_proof q9)) (fun (q10 : Obj.El q1.obj) => qi4) (plot_proof (fun (q10 : Obj.El q1.obj) => qi4)) :); have q19 := (fun (q12 : Probe) (q13 : Obj.El (Arr q12.obj q1.obj))
        (q14 : Obj.El q12.obj → Obj.El J) (q15 : Plot q14) => have q16 := (Plot.app (@Scale.legal_add G q12) (@legal_auto _ _ _ (Scale.instAllLegalR G) b q12) :); have q17 := (Plot.app (@legal_ieval_const q12.obj q1.obj q13 q12)
        (plot_id q12) :); have q18 := (Plot.app (hf q12) (Plot.app (Plot.asLegal q3 q12) q17) :); (Plot.app q16 (Plot.app q18 q15) :) :); have q21 := (@plot_fun q1 (fun i => Obj.El J) (fun i x => Scale.R G) q4 q20 (fun i =>
        instLawElInternalSpaceDyn J) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i j => b + f (q2 i) j) q19 :); (Plot.app q11 q21 :)
      have q23 := @instHFiniteOfTestable _ qi3
      have q24 := @legal_fun (Obj.El I) (fun x => Scale.R G) q4 q20 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun j => b + f i j) q22
      have q25 := @instHFiniteOfTestable _ qi1
      let q26 := HDist.measure (HDist.unif I)
      have q27 := @HMeasure.slim_of_testable _ q26 qi1
      have q28 := @instModMassMeasure I G (HDist.unif I)
      have q29 := @Sums.self (Scale.R G) Scale.instFieldR (Obj.El I) ravg (instSummatorRElReval q26) (fun i => ravg fun j => b + f i j) q24
      have q30 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q27) b rfl
      have q39 := fun (q31 : Obj.El J) => have q36 := (fun (q32 : Probe) (q33 : Obj.El q32.obj → Obj.El I) (q34 : Plot q33) => Plot.app (Plot.app (hf q32) q34) (@legal_auto _ _ _ (instAllLegalEl J) q31 q32) :); have q37 := (@legal_fun
        (Obj.El I) (fun x => Scale.R G) q4 q20 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => f i q31) q36 :);
        (@Sums.self (Scale.R G) Scale.instFieldR (Obj.El I) ravg (instSummatorRElReval q26) (fun i => f i q31) q37 :)
      have q51 := fun (q40 : Probe) (q41 : Obj.El q40.obj → Obj.El J) (q42 : Plot q41) => have q49 := (fun (q43 : Probe) (q44 : Obj.El (Arr q43.obj q40.obj)) (q45 : Obj.El q43.obj → Obj.El I) (q46 : Plot q45) => have q47 := (Plot.app
        (@legal_ieval_const q43.obj q40.obj q44 q43) (plot_id q43) :); (Plot.app (Plot.app (hf q43) q46) (Plot.app (Plot.asLegal q42 q43) q47) :) :);
        (@plot_fun q40 (fun i => Obj.El I) (fun i x => Scale.R G) q4 q20 (fun i => instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => f i_1 (q41 i)) q49 :)
      have q52 := @legal_fun (Obj.El J) (fun x => Obj.El I → Scale.R G) q4 (Space.hom q4 q20) (instLawElInternalSpaceDyn J) (fun x => instLawForallHom) (fun i i_1 => f i_1 i) q51
      have q53 := @HMeasure.slim_of_testable _ (HDist.measure (HDist.unif J)) qi3
      have q54 := @instModMassMeasure J G (HDist.unif J)
      have q55 := @Sums.exchange _ _ _ _ _ _ ravg (instExchangeRElRevalOfSlimSupport q26 (HDist.measure (HDist.unif J))) _ _ q39 q52
      have q56 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q27 q28 _ (@instSupportSupp I q26)
      have q57 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq ravg false) _ _ _ _ q29 (Sums.add _ q30 q55) True.intro q0)); intro
  (suffices q0 : (by rename_i qi1 qi2 qi3; exact (∀ (i : Obj.El J), b + f qi3 i = b + f qi3 i) : Prop) from (by
      rename_i qi1 qi2 qi3
      set_option backward.isDefEq.respectTransparency false in
      have q6 := fun (q1 : Probe) (q2 : Obj.El q1.obj → Obj.El J) (q3 : Plot q2) => have q4 := (Plot.app (@Scale.legal_add G q1) (@legal_auto _ _ _ (Scale.instAllLegalR G) b q1) :); have q5 := (Plot.app (hf q1) (@legal_auto _ _ _
        (instAllLegalEl I) qi3 q1) :); (Plot.app q4 (Plot.app q5 q3) :)
      have q7 := @legal_fun (Obj.El J) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn J) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => b + f qi3 i) q6
      have q8 := @instHFiniteOfTestable _ qi1
      let q9 := HDist.measure (HDist.unif J)
      have q10 := @HMeasure.slim_of_testable _ q9 qi1
      have q11 := @instModMassMeasure J G (HDist.unif J)
      have q12 := @Sums.self (Scale.R G) Scale.instFieldR (Obj.El J) ravg (instSummatorRElReval q9) (fun i => b + f qi3 i) q7
      have q13 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q10) b rfl
      have q18 := fun (q14 : Probe) (q15 : Obj.El q14.obj → Obj.El J) (q16 : Plot q15) => have q17 := (Plot.app (hf q14) (@legal_auto _ _ _ (instAllLegalEl I) qi3 q14) :); (Plot.app q17 q16 :)
      have q19 := @legal_fun (Obj.El J) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn J) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => f qi3 i) q18
      have q20 := @Sums.self (Scale.R G) Scale.instFieldR (Obj.El J) ravg (instSummatorRElReval q9) (fun i => f qi3 i) q19
      have q21 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q10 q11 _ (@instSupportSupp J q9)
      have q22 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq ravg false) _ _ _ _ q12 (Sums.add _ q13 q20) True.intro q0)); intro
  rfl

namespace Std

def Balanced {I J : Type} (f : I → J) : Prop :=
  ∃ K : Type, ∃ e : I ≃ J × K, ∀ i, (e i).1 = f i

namespace Balanced
variable {I J K : Type}

theorem of_bijective {f : I → J} (h : Function.Bijective f) : Balanced f :=
  ⟨Unit, (Equiv.ofBijective f h).trans (Equiv.prodPUnit J).symm, fun _ => rfl⟩

theorem equiv (e : I ≃ J) : Balanced e :=
  of_bijective e.bijective

theorem id : Balanced (fun i : I => i) := equiv (Equiv.refl I)

theorem fst : Balanced (Prod.fst : I × J → I) :=
  ⟨_, Equiv.refl _, fun _ => rfl⟩

theorem snd : Balanced (Prod.snd : I × J → J) :=
  ⟨_, Equiv.prodComm .., fun _ => rfl⟩

theorem comp {f : J → K} {g : I → J} (hf : Balanced f) (hg : Balanced g) :
    Balanced (fun i => f (g i)) := by
  obtain ⟨A,a,ha⟩ := hf
  obtain ⟨B,b,hb⟩ := hg
  refine ⟨A × B, b.trans ((a.prodCongr (.refl B)).trans (Equiv.prodAssoc ..)), ?_⟩
  intro i
  change (a (b i).1).1 = _
  rw [ha,hb]

theorem prod {L : Type} {f : I → J} {g : K → L} (hf : Balanced f) (hg : Balanced g) :
    Balanced (fun z : I × K => (f z.1,g z.2)) := by
  obtain ⟨A,a,ha⟩ := hf
  obtain ⟨B,b,hb⟩ := hg
  refine ⟨A × B, (a.prodCongr b).trans (Equiv.prodProdProdComm ..), ?_⟩
  intro i
  exact Prod.ext (ha _) (hb _)

theorem of_dvd [Finite I] [Finite J] (h : Nat.card J ∣ Nat.card I) :
    ∃ f : I → J, Balanced f := by
  obtain ⟨k,hk⟩ := h
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  let e : I ≃ J × Fin k := Fintype.equivOfCardEq (by simpa [Nat.card_eq_fintype_card] using hk)
  exact ⟨fun i => (e i).1, _, e, fun _ => rfl⟩

end Balanced
end Std

def Balanced (f : I ⟶ᵢ J) : Prop := Transfer.Prog.readProp ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ((delta% (delta% ρ.1).2) → (delta% ρ.2))) (fun ρ => Std.Balanced (delta% ρ.2)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type)
  (fun ρ => (delta% (delta% ρ.1).2) → (delta% ρ.2)) (Arr I J) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
  (GermKit.U.standard Type) Transfer.Prog.empty I) J) f)

theorem ravg_equiv [Testable I] [Testable J] [Nonempty I] [Nonempty J]
    (e : HEquiv I J) (f : J → G.R) (hf : Legal f) :
    ravg (fun i => f (e i)) = ravg f :=
  ravg_reindex (fun i => e i) (by exact fun I_1 => plot_fun fun J_1 r x a => Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2)
                                    (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2)
    (HEquiv I J) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) J) e) J_1) ‹Plot x›))
    (HEquiv.equiv e).bijective hf

namespace Balanced

theorem comp {f : J ⟶ᵢ K} {g : I ⟶ᵢ J} (hf : Balanced f) (hg : Balanced g) :
    Balanced (icomp f g) := by
  (suffices q0 : ∀ {J K : Type} {f : J → K}, Std.Balanced f → ∀ {I : Type} {g : I → J}, Std.Balanced g → Std.Balanced (f ∘ g) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      have q58 := fun (q1 : ShelfModel.Stage) => have q56 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 J q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q54 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 K q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ K _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :);
        have q53 := (fun (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → q2 (q10.run i) → q5 (q10.run i)) (q12 : Rep q10.stage f q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q2 (q10.run i))
        (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q3 q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ K _ (fun i => q5 (q10.run i)) q13 (Rep.reidx q6 q10) :); have q15 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → ρ.2) (Arr J K) _ f _ q11 q14 q12 :); have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => Std.Balanced ρ.2) _ _ q15 :); have q52 := (fun (q17 : Reidx q10.stage) (q18 : ∀ (i : ShelfModel.Sample), Std.Balanced (q11
        (q17.run i))) => have q50 := (fun (q19 : ShelfModel.Sample → Type) (q20 : Rep q17.stage I q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q19 (@Transfer.Prog.models_empty q17.stage) q20 :);
        have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q2 (q10.run (q17.run i))) q21 (Rep.reidx (Rep.reidx q3 q10) q17) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q22 :);
        have q49 := (fun (q24 : Reidx q17.stage) (q25 : (i : ShelfModel.Sample) → q19 (q24.run i) → q2 (q10.run (q17.run (q24.run i)))) (q26 : Rep q24.stage g q25) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _
        (fun i => q19 (q24.run i)) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx q20 q24) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q2 (q10.run (q17.run (q24.run i)))) q27 (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q10) q17) q24) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I J) _ g _ q25 q28 q26 :); have q30 := (Transfer.Prog.tr_readProp _ (fun ρ => Std.Balanced ρ.2) _ _ q29 :); have q48 := (fun
        (q31 : Reidx q24.stage) (q32 : ∀ (i : ShelfModel.Sample), Std.Balanced (q25 (q31.run i))) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q19 (q24.run (q31.run i)))
        (@Transfer.Prog.models_empty q31.stage) (Rep.reidx (Rep.reidx q20 q24) q31) :); have q34 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q6 q10) q17) q24) q31 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ K _
        (fun i => q5 (q10.run (q17.run (q24.run (q31.run i))))) q33 q34 :); have q36 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q17) q24) q31 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q2
        (q10.run (q17.run (q24.run (q31.run i))))) q33 q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ K _ (fun i => q5 (q10.run (q17.run (q24.run (q31.run i))))) q37 q34 :); have q39 := (Rep.reidx
        (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f q11 q12 q17) q24) q31 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr J K) _ f _ (fun i => q11 (q17.run (q24.run (q31.run i)))) q38 q39 :);
        have q41 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Arr I J) _ g _ (fun i => q25 (q31.run i)) q40 (@Rep.reidx _ _ _ g q25 q26 q31) :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _
        (@icomp._proof_1 I J K f g) _ q41 :); have q43 := (@Transfer.Prog.models_push q31.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr I K) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) K) (icomp f g) (fun i => ⟨⟨PUnit.unit, q19 (q24.run (q31.run i))⟩, q5 (q10.run (q17.run (q24.run (q31.run i))))⟩) (fun i => q11 (q17.run (q24.run
        (q31.run i))) ∘ q25 (q31.run i)) q35 q42 :); have q44 := (Transfer.Prog.tr_readProp _ (fun ρ => Std.Balanced ρ.2) _ _ q43 :); have q46 := (fun (q45 : ShelfModel.Sample) => q0 (q18 (q24.run (q31.run q45))) (q32 q45) :);
        (Transfer.doneBase q31.stage _ (Transfer.finish (Balanced (icomp f g)) _ q44 q46) :) :); (Transfer.dischargeProof _ _ _ hg _ q30 q48 :) :); (Transfer.discharge _ _ (Arr I J) _ _ q23 q49 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q17.stage (Type 1) Type) q50 :) :); (Transfer.dischargeProof _ _ _ hf _ q16 q52 :) :); (Transfer.discharge _ _ (Arr J K) _ _ q9 q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
        (Type 1) Type) q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q56 :)
      exact Transfer.doneClose _ _ q58); clear I J K comp f g hf hg; intro J K f hf I g hg)
  exact hf.comp hg

theorem witness {f : I ⟶ᵢ J} (h : Balanced f) :
    ∃ K : Obj.{0}, ∃ e : HEquiv I (J ×ᵢ K), ∀ i, ifst (e i) = f i := by
  (suffices q0 : ∀ {I J : Type} {f : I → J}, Std.Balanced f → ∃ (K : Type) (e : I ≃ J × K), ∀ (i : I), (DFunLike.coe e i).1 = f i from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      have q69 := fun (q1 : ShelfModel.Stage) => have q67 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q65 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 J q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :);
        have q64 := (fun (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → q2 (q10.run i) → q5 (q10.run i)) (q12 : Rep q10.stage f q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q10.run i))
        (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q3 q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q5 (q10.run i)) q13 (Rep.reidx q6 q10) :); have q15 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → ρ.2) (Arr I J) _ f _ q11 q14 q12 :); have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => Std.Balanced ρ.2) _ _ q15 :); have q63 := (fun (q17 : Reidx q10.stage) (q18 : ∀ (i : ShelfModel.Sample), Std.Balanced (q11
        (q17.run i))) => have q59 := (fun (q19 : Obj) (q20 : Reidx q17.stage) (q21 : ShelfModel.Sample → Type) (q22 : Rep q20.stage q19 q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q10.run (q17.run
        (q20.run i)))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q17) q20) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q5 (q10.run (q17.run (q20.run i))))
        (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx (Rep.reidx q6 q10) q17) q20) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q19 _ q21 q24 q22 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q25 :); let q27 := (ProdObj J q19 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q27 _ (fun i => q5 (q10.run (q17.run (q20.run i))) × q21 i) q23 q26 :); have q29 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q28 :); have q57 := (fun (q30 : Obj.El (HEquiv I q27)) (q31 : Reidx q20.stage) (q32 : (i : ShelfModel.Sample) → q2 (q10.run (q17.run (q20.run (q31.run i)))) ≃ q5 (q10.run (q17.run (q20.run
        (q31.run i)))) × q21 (q31.run i)) (q33 : Rep q31.stage q30 q32) => have q34 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q17) q20) q31 :); have q55 := (fun (q35 : Obj.El I) (q36 : Reidx q31.stage)
        (q37 : (i : ShelfModel.Sample) → q2 (q10.run (q17.run (q20.run (q31.run (q36.run i)))))) (q38 : Rep q36.stage q35 q37) => have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q5 (q10.run (q17.run (q20.run
        (q31.run (q36.run i)))))) (@Transfer.Prog.models_empty q36.stage) (@Rep.reidx _ q4 _ J _ (@Rep.reidx _ q4 _ J _ (Rep.reidx (Rep.reidx (Rep.reidx q6 q10) q17) q20) q31) q36) :); have q40 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q19 _ (fun i => q21 (q31.run (q36.run i))) q39 (Rep.reidx (Rep.reidx q22 q31) q36) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q10.run (q17.run (q20.run (q31.run (q36.run i))))))
        (@Transfer.Prog.models_empty q36.stage) (@Rep.reidx _ q4 _ I _ q34 q36) :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q40 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q27 _ (fun i =>
        q5 (q10.run (q17.run (q20.run (q31.run (q36.run i))))) × q21 (q31.run (q36.run i))) q41 q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv I q27) _ q30 _ (fun i => q32 (q36.run i)) q43
        (Rep.reidx q33 q36) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q35 _ q37 q44 q38 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 I q27 q30 q35) _ q45 :);
        have q47 := (@Transfer.Prog.models_push q36.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) q27 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty J) q19) (HEquiv.eval q30 q35) (fun i => ⟨⟨PUnit.unit, q5 (q10.run (q17.run (q20.run (q31.run (q36.run i)))))⟩, q21 (q31.run (q36.run i))⟩) (fun i => DFunLike.coe (q32 (q36.run i)) (q37 i)) q40 q46 :);
        have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 J q19 (HEquiv.eval q30 q35)) _ q47 :); have q49 := (Rep.reidx (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f q11 q12 q17) q20) q31) q36 :);
        have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q5 (q10.run (q17.run (q20.run (q31.run (q36.run i)))))) q41 (@Rep.reidx _ q4 _ J _ (@Rep.reidx _ q4 _ J _ (Rep.reidx (Rep.reidx
        (Rep.reidx q6 q10) q17) q20) q31) q36) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I J) _ f _ (fun i => q11 (q17.run (q20.run (q31.run (q36.run i))))) q50 q49 :); have q52 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.1.2) I _ q35 _ q37 q51 q38 :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I J f q35) _ q52 :); (Transfer.tr_eq _ _ (ifst (HEquiv.eval q30 q35)) (ieval f q35) _ _ q48 q53 :) :);
        (@Transfer.tr_all q31.stage I (fun i => q2 (q10.run (q17.run (q20.run (q31.run i))))) (fun i => ifst (HEquiv.eval q30 i) = ieval f i) (fun i i_1 => (DFunLike.coe (q32 i) i_1).1 = q11 (q17.run (q20.run
        (q31.run i))) i_1) q34 q55 :) :); (@Transfer.tr_ex q20.stage (HEquiv I q27) (fun i => q2 (q10.run (q17.run (q20.run i))) ≃ q5 (q10.run (q17.run (q20.run i))) × q21 i) (fun e => ∀ (i : Obj.El I), ifst (HEquiv.eval e i) = ieval f i)
        (fun i e => ∀ (i_1 : q2 (q10.run (q17.run (q20.run i)))), (DFunLike.coe e i_1).1 = q11 (q17.run (q20.run i)) i_1) q29 q57 :) :); have q60 := (Transfer.tr_ex _ _ (fun (K : Obj) => ∃ (e : Obj.El (HEquiv I
        (ProdObj J K))), ∀ (i : Obj.El I), ifst (HEquiv.eval e i) = ieval f i) (fun (i : ShelfModel.Sample) (K : Type) => ∃ (e : q2 (q10.run (q17.run i)) ≃ q5 (q10.run (q17.run i)) × K), ∀ (i_1 : q2 (q10.run
        (q17.run i))), (DFunLike.coe e i_1).1 = q11 (q17.run i) i_1) (@Transfer.tr_std q17.stage (Type 1) Type) q59 :); have q62 := (Transfer.finish _ _ q60 (fun (q61 : ShelfModel.Sample) => q0 (q18 q61)) :);
        (Transfer.doneBase q17.stage _ q62 :) :); (Transfer.dischargeProof _ _ _ h _ q16 q63 :) :); (Transfer.discharge _ _ (Arr I J) _ _ q9 q64 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q65 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q67 :)
      exact Transfer.doneClose _ _ q69); clear I J witness f h; intro I J f h)
  exact h

theorem test_right [Testable I] [n : Nonempty J] (e : HEquiv I (J ×ᵢ K)) :
    Testable K := by
  have i : HFinite I := inferInstance
  obtain ⟨_,le⟩ : HFinite K ∧ (hcard K : ℝˢ) ≤ hcard I := by
    revert e; (suffices q0 : ∀ {J : Type} [n : Nonempty J] {I : Type}, Finite I → ∀ {K : Type} (e : I ≃ J × K), Finite K ∧ LE.le (α := ℝ) (Nat.cast (Nat.card K)) (Nat.cast (Nat.card I)) from (by
                  set_option backward.isDefEq.respectTransparency false in
                  have q49 := fun (q1 : ShelfModel.Stage) => have q47 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 J q2) => have q45 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), Nonempty (q2 (q4.run i))) =>
                    have q43 := (fun (q6 : ShelfModel.Sample → Type) (q7 : Rep q4.stage I q6) => have q8 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ q6
                    (@Transfer.Prog.models_empty _) q7)) :); have q42 := (fun (q9 : Reidx q4.stage) (q10 : ∀ (i : ShelfModel.Sample), Finite (q6 (q9.run i))) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type)
                    (GermKit.U.standard Type) _ I _ (fun i => q6 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q7 q9) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q2
                    (q4.run (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q3 q4) q9) :); have q40 := (fun (q11 : ShelfModel.Sample → Type) (q12 : Rep q9.stage K q11) => have q15 := (Transfer.Prog.models_push _
                    (fun ρ => Type) (GermKit.U.standard Type) _ K _ q11 q14 q12 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type)
                    (GermKit.U.standard Type) _ (ProdObj J K) _ (fun i => q2 (q4.run (q9.run i)) × q11 i) q13 q16 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q17 :); have q35 := (fun (q19 : Obj.El (HEquiv I
                    (ProdObj J K))) (q20 : Reidx q9.stage) (q21 : (i : ShelfModel.Sample) → q6 (q9.run (q20.run i)) ≃ q2 (q4.run (q9.run (q20.run i))) × q11 (q20.run i)) (q22 : Rep q20.stage q19 q21) => have q23 := (Transfer.tr_fact
                    (IsHFinite K) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ K _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ K q11 q12 q20))) :); have q24 := (Transfer.Prog.models_push _
                    (fun ρ => Type) (GermKit.U.standard Type) _ K _ (fun i => q11 (q20.run i)) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx q12 q20) :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 K) _ q24 :);
                    have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard K) _ (fun i => Nat.card (q11 (q20.run i))) (@Transfer.Prog.models_empty q20.stage) q25 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _
                    (@hnatCast._proof_1 ℝ Real.instNatCast (hcard K)) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (hcard K)) _ (fun i => Nat.cast (Nat.card (q11 (q20.run i))))
                    (@Transfer.Prog.models_empty q20.stage) q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q6 (q9.run (q20.run i))) (@Transfer.Prog.models_empty q20.stage)
                    (Rep.reidx (Rep.reidx q7 q9) q20) :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 I) _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard I) _ (fun i => Nat.card (q6
                    (q9.run (q20.run i)))) (@Transfer.Prog.models_empty q20.stage) q30 :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hcard I)) _ q31 :); have q33 := (Transfer.Prog.models_push _
                    (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (hcard I)) _ (fun i => Nat.cast (Nat.card (q6 (q9.run (q20.run i))))) q28 q32 :); have q34 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q33 :);
                    (Transfer.tr_and _ _ _ _ q23 q34 :) :); have q36 := (@Transfer.tr_all q9.stage (HEquiv I (ProdObj J K)) (fun i => q6 (q9.run i) ≃ q2 (q4.run (q9.run i)) × q11 i) (fun (e : Obj.El (HEquiv I (ProdObj J K))) =>
                    HFinite K ∧ LE.le (α := Hy ℝ) (hnatCast (hcard K)) (hnatCast (hcard I))) (fun (i : ShelfModel.Sample) (e : q6 (q9.run i) ≃ q2 (q4.run (q9.run i)) × q11 i) => Finite (q11 i) ∧ LE.le (α := ℝ) (Nat.cast (Nat.card (q11 i)))
                    (Nat.cast (Nat.card (q6 (q9.run i))))) q18 q35 :); have q38 := (fun (q37 : ShelfModel.Sample) => @q0 _ (q5 (q9.run q37)) _ (q10 q37) (q11 q37) :); (Transfer.doneBase q9.stage _ (Transfer.finish _ _ q36 q38) :) :);
                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage (Type 1) Type) q40 :) :); (Transfer.dischargeProof _ _ _ i _ q8 q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage
                    (Type 1) Type) q43 :) :); (Transfer.dischargeProof _ _ _ n _ (Transfer.tr_nonempty _ _ q3) q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q47 :)
                  exact Transfer.doneClose _ _ q49); rename_i qc0; clear I J K test_right qc0 n i; intro J n I i K)
    intro e
    let f : K → I := fun k => e.symm (Classical.choice n,k)
    have h : Function.Injective f := by intro x y; simp [f]
    exact ⟨Finite.of_injective _ h, by exact_mod_cast Nat.card_le_card_of_injective _ h⟩
  exact (testable_iff_card _).mpr (by (set_option backward.isDefEq.respectTransparency false in
                                       rename_i qi1 _
                                       let q2 : (Hy ℝ) := hnatCast (hcard K)
                                       have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                       let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                       let q6 := Tropic.Step.one q5
                                       have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                       let q10 := Tropic.Op.sub q5 q2 (hnatCast (hcard I))
                                       let q11 : (Tropic.Basis q5) := { base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast (hcard I)) fun h => q10) }
                                       have q12 := Tropic.spot_intro q5 q11 2 (hnatCast (hcard I)) 7 rfl rfl
                                       have q13 := @Iff.mp _ (Tropic.Good q5 true true q10) (Tropic.Op.leSub q5 q2 (hnatCast (hcard I))) le
                                       have q14 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q5 q11 3 q10 7 rfl rfl) q13
                                       have q25 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 7 1)))))) 7 rfl rfl
                                       have q27 := fun (q1 : ¬Grow horizonH q2 1) => have q19 := (fun (q17 : Tropic.Good q5 true true q2) => have q18 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (hcard K)) q17 :);
                                         (Tropic.Step.cmp_z q5 horizonH q2 q6 q1 q18 :) :); have q21 := (fun (q9 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 (hnatCast (hcard I))) => have q15 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                         (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q12 q9) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) q14 :); have q16 := (Tropic.Lin.plus _ _ _ _ _
                                         (@Tropic.Lin.ofZero q5 _ _ q2 _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl)
                                         (@Tropic.Op.subRow q5 q2 _))) _ q15 :); (Tropic.Lin.finish q5 q11 true q2 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q16 0 (@Tropic.checked q5 q11 _ 7 rfl rfl) q19 :) :); have q22 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q21)
                                         (Tropic.Step.cmp_z q5 horizonH q2 q6 q1) :); have q23 := (Tropic.Mag.weak _ _ _ _ _ _ q12 _ _ (Tropic.spot_intro q5 q11 0 q6 7 rfl rfl) (@testable_card _ qi1) q22
                                         (Tropic.Mag.rootMark q5 horizonH) :); have q24 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q11 1 q2 7 rfl rfl) _ _ q12 (Classical.byContradiction q21)
                                         (Tropic.Step.cmp_z q5 horizonH q2 q6 q1) (Tropic.Mag.twoMark q5 horizonH) :); have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q11 0 q6 7 rfl rfl) _ _
                                         (Tropic.spot_intro q5 q11 1 q2 7 rfl rfl) q1 q8 _ (Tropic.Mag.plus _ _ _ _ q23 _ q24) q25 :); (Tropic.Mag.finish _ _ q26 :)
                                       exact Classical.byContradiction q27))

theorem reindex [Testable I] [Testable J] [Nonempty I] [Nonempty J] {p : I ⟶ᵢ J}
    (h : Balanced p) (f : J → G.R) (hf : Legal f) :
    ravg (fun i => f (p i)) = ravg f := by
  obtain ⟨K,e,r⟩ := h.witness
  have := test_right e
  have : Nonempty K := ⟨isnd (e (Classical.arbitrary I))⟩
  simp_rw [← r]
  rw [ravg_equiv (hf := by exact fun I => plot_fun fun J_1 r x a => Plot.app (hf J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push
    ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty J) K) J_1) ‹Plot x›))) e (fun z => f (ifst z)), ravg_prod (by exact fun I => plot_fun fun J_1 r x a => Plot.app (hf J_1) (Transfer.Prog.plot_read
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
    (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty J) K) J_1) ‹Plot x›)))]
  simp

end Balanced

section Product

variable [Testable I] [Testable J] [Nonempty I] [Nonempty J]

theorem ravg_pair (f : (I ×ᵢ J) → G.R) (hf : Legal f) :
    ravg f = ravg fun i => ravg fun j => f (ipair i j) :=
  ravg_prod hf

theorem ravg_pair' (f : I → J → G.R) (hf : Legal f) :
    ravg (fun i => ravg (f i)) = ravg fun z : I ×ᵢ J => f (ifst z) (isnd z) := by
  rw [ravg_prod (by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (Plot.app (hf J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push
                      ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                      (GermKit.U.standard Type) Transfer.Prog.empty I) J) J_1) ‹Plot x›))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push
    ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty I) J) J_1) ‹Plot x›)))]
  simp

theorem ravg_swap (f : I → J → G.R) (hf : Legal f) :
    ravg (fun i => ravg (f i)) = ravg fun j => ravg fun i => f i j := by
  (suffices q0 : ∀ (i : Obj.El I), ravg (f i) = ravg fun i_1 => f i i_1 from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3 qi4
      let q4 : (Space.{1}) := internalSpace Dyn
      have q12 := fun (q1 : Probe) (q2 : Obj.El q1.obj → Obj.El I) (q3 : Plot q2) => have q5 := (@legal_auto _ _ _ (instAllLegalEl (GermKit.U.standard Type)) J q1 :); have q7 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
        (@legal_ravg.{0} G q1) q5) (fun (q6 : Obj.El q1.obj) => qi2) (plot_proof (fun (q6 : Obj.El q1.obj) => qi2)) :); have q9 := (fun (q8 : Obj.El q1.obj) => @instHFiniteOfTestable _ qi2 :); have q11 := (@Plot.app _ _ _ _ _ _ _ _
        (@Plot.app _ _ _ _ _ _ _ _ q7 q9 (plot_proof q9)) (fun (q10 : Obj.El q1.obj) => qi4) (plot_proof (fun (q10 : Obj.El q1.obj) => qi4)) :); (Plot.app q11 (Plot.app (hf q1) q3) :)
      let q13 := Space.witness q4
      have q14 := @instHFiniteOfTestable _ qi2
      have q15 := @legal_fun (Obj.El I) (fun x => Scale.R G) q4 q13 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg (f i)) q12
      have q16 := @instHFiniteOfTestable _ qi1
      let q17 := HDist.measure (HDist.unif I)
      have q18 := @HMeasure.slim_of_testable _ q17 qi1
      have q19 := @instModMassMeasure I G (HDist.unif I)
      have q20 := @Sums.self (Scale.R G) Scale.instFieldR (Obj.El I) ravg (instSummatorRElReval q17) (fun i => ravg (f i)) q15
      have q29 := fun (q21 : Obj.El J) => have q26 := (fun (q22 : Probe) (q23 : Obj.El q22.obj → Obj.El I) (q24 : Plot q23) => Plot.app (Plot.app (hf q22) q24) (@legal_auto _ _ _ (instAllLegalEl J) q21 q22) :); have q27 := (@legal_fun
        (Obj.El I) (fun x => Scale.R G) q4 q13 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => f i q21) q26 :);
        (@Sums.self (Scale.R G) Scale.instFieldR (Obj.El I) ravg (instSummatorRElReval q17) (fun i => f i q21) q27 :)
      have q41 := fun (q30 : Probe) (q31 : Obj.El q30.obj → Obj.El J) (q32 : Plot q31) => have q39 := (fun (q33 : Probe) (q34 : Obj.El (Arr q33.obj q30.obj)) (q35 : Obj.El q33.obj → Obj.El I) (q36 : Plot q35) => have q37 := (Plot.app
        (@legal_ieval_const q33.obj q30.obj q34 q33) (plot_id q33) :); (Plot.app (Plot.app (hf q33) q36) (Plot.app (Plot.asLegal q32 q33) q37) :) :);
        (@plot_fun q30 (fun i => Obj.El I) (fun i x => Scale.R G) q4 q13 (fun i => instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => f i_1 (q31 i)) q39 :)
      have q42 := @legal_fun (Obj.El J) (fun x => Obj.El I → Scale.R G) q4 (Space.hom q4 q13) (instLawElInternalSpaceDyn J) (fun x => instLawForallHom) (fun i i_1 => f i_1 i) q41
      have q43 := @HMeasure.slim_of_testable _ (HDist.measure (HDist.unif J)) qi2
      have q44 := @instModMassMeasure J G (HDist.unif J)
      have q45 := @Sums.exchange _ _ _ _ _ _ ravg (instExchangeRElRevalOfSlimSupport q17 (HDist.measure (HDist.unif J))) _ _ q29 q42
      have q46 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q18 q19 _ (@instSupportSupp I q17)
      have q47 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq ravg false) _ _ _ _ q20 q45 True.intro q0))
  intro
  rfl

variable [Testable K] [Nonempty K]

theorem Balanced.into {p : (I ×ᵢ J) ⟶ᵢ K} (h : Balanced p) (f : K → G.R)
    (hf : Legal f) :
    ravg f = ravg fun i => ravg fun j => f (p (ipair i j)) := by
  rw [← h.reindex (hf := by exact fun I => hf I) f, ravg_pair (hf := by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (hf J_1) (Plot.app (legal_ieval_const p J_1) ‹Plot x›)) _]

theorem Balanced.onto {p : K ⟶ᵢ (I ×ᵢ J)} (h : Balanced p) (f : I → J → G.R)
    (hf : Legal f) :
    ravg (fun i => ravg (f i)) = ravg fun k => f (ifst (p k)) (isnd (p k)) := by
  rw [ravg_pair' (hf := by exact fun I => hf I) _, ← h.reindex (hf := by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (Plot.app (hf J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ =>
                                                                           ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push
                                                                           ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                                           (GermKit.U.standard Type) Transfer.Prog.empty I) J) J_1) ‹Plot x›))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ =>
    ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
    (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) J) J_1) ‹Plot x›))) _]

theorem ravg_expand (e : HEquiv (I ×ᵢ J) K)
    (f : K → G.R) (hf : Legal f) :
    ravg f = ravg fun i => ravg fun j => f (e (ipair i j)) := by
  rw [← ravg_equiv (hf := by exact fun I => hf I) e f, ravg_pair (hf := by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (hf J_1) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2)
    (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2)
    (HEquiv (I ×ᵢ J) K) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (I ×ᵢ J)) K) e) J_1) ‹Plot x›))) _]

theorem ravg_contract (e : HEquiv K (I ×ᵢ J))
    (f : I → J → G.R) (hf : Legal f) :
    ravg (fun i => ravg (f i)) = ravg fun k => f (ifst (e k)) (isnd (e k)) := by
  rw [ravg_pair' (hf := by exact fun I => hf I) _, ← ravg_equiv (hf := by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (Plot.app (hf J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ =>
                                                                            ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push
                                                                            ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                                            (GermKit.U.standard Type) Transfer.Prog.empty I) J) J_1) ‹Plot x›))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ =>
    ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
    (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) J) J_1) ‹Plot x›))) e _]

end Product

section Refresh

variable [Testable I] [Testable J] [Nonempty I] [Nonempty J]

/-- Refresh identity as in OAI.NumberTheory.RankCircuits/SQ/Uniform, here with an arbitrary
test (to exploit special dependence typically simplify via equations). -/
theorem ravg_refresh
    (read : I → J) (write : I → J → I)
    (undo : ∀ i j, write (write i j) (read i) = i)
    (get : ∀ i j, read (write i j) = j)
    (f : I → G.R)
    (lr : Legal read)
    (lw : Legal write)
    (lf : Legal f) :
    ravg f = ravg fun i => ravg fun j => f (write i j) := by
  let e : (I ×ᵢ J) → (I ×ᵢ J) :=
    fun p => ipair (write (ifst p) (isnd p)) (read (ifst p))
  have he : Function.Involutive e := fun p => by simp [e,undo,get]
  rw [ravg_pair' (hf := by exact fun I_1 => plot_fun fun J_1 r x a => plot_fun fun J_2 r x_1 a => Plot.app (lf J_2) (Plot.app (Plot.app (lw J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2)
    (plot_id J_2)))) ‹Plot x_1›)) _]
  have H := ravg_reindex e (by exact fun I_1 => plot_fun fun J_1 r x a => Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2))
                                 (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push
    ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) J) J_1) (Plot.app (Plot.app (lw J_1) (Transfer.Prog.plot_read
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
    (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) J) J_1) ‹Plot x›))) (Transfer.Prog.plot_read
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
    (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) J) J_1) ‹Plot x›)))) (Plot.app (lr J_1) (Transfer.Prog.plot_read
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
    (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) J) J_1) ‹Plot x›))))) he.bijective (f := fun p => f (ifst p))
    (by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (lf J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push
    ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty I) J) J_1) ‹Plot x›)))
  simp only [e,ifst_ipair] at H
  rw [H,ravg_pair (hf := by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (lf J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push
    ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty I) J) J_1) ‹Plot x›))) _]
  simp

end Refresh

/-! Coordinate refresh (cf. OAI.NumberTheory.RankCircuits/MW/Average). -/

open scoped Classical in
def put (x : I ⟶ᵢ J) (i : I) (j : J) : I ⟶ᵢ J :=
  Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ((delta% (delta% ρ.1).2) → (delta% ρ.2))) × (delta% (delta% (delta% ρ.1).1).2)) × (delta% (delta% (delta% ρ.1).1).2)) (fun ρ =>
    (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) → (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (fun ρ => Function.update (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
    ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ((delta% (delta% ρ.1).2) → (delta% ρ.2))) × (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => (delta% (delta% (delta% ρ.1).1).2)) J (Transfer.Prog.push
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ((delta% (delta% ρ.1).2) → (delta% ρ.2))) (fun ρ => (delta% (delta% (delta% ρ.1).1).2)) I (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
    (delta% (delta% ρ.1).2) → (delta% ρ.2)) (Arr I J) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty I) J) x) i) j) (Arr I J) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q34 := fun (q1 : ShelfModel.Stage) => have q32 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q30 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 J q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ q4 q6 q5 :);
         have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q29 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q2 (q9.run i) → q4 (q9.run i)) (q11 : Rep q9.stage x q10) => have q27 := (fun
         (q12 : Reidx q9.stage) (q13 : (i : ShelfModel.Sample) → q2 (q9.run (q12.run i))) (q14 : Rep q12.stage i q13) => have q25 := (fun (q15 : Reidx q12.stage) (q16 : (i : ShelfModel.Sample) → q4 (q9.run (q12.run (q15.run i))))
         (q17 : Rep q15.stage j q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q9.run (q12.run (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx
         (Rep.reidx q3 q9) q12) q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q4 (q9.run (q12.run (q15.run i)))) q18 (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q12) q15) :);
         have q20 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I J) _ x _ (fun i => q10 (q12.run (q15.run i))) q19 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q10 q11 q12) q15) :); have q21 := (Transfer.Prog.models_push _
         (fun ρ => ρ.1.1.2) I _ i _ (fun i => q13 (q15.run i)) q20 (Rep.reidx q14 q15) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ j _ q16 q21 q17 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ =>
         ρ.1.2 → ρ.2) _ _ q19 :); have q24 := (@Transfer.Prog.fits q15.stage ((ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.1.2) × ρ.1.1.2) (fun ρ => ρ.1.1.1.1.2 → ρ.1.1.1.2) (fun ρ =>
         Function.update ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) J (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2))
         (fun ρ => ρ.1.1.2) I (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr I J) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
         (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) J) x) i) j) (Arr I J) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q9.run (q12.run (q15.run i)))⟩, q4 (q9.run (q12.run (q15.run i)))⟩, q10 (q12.run
         (q15.run i))⟩, q13 (q15.run i)⟩, q16 i⟩) q22 q23 :); (Transfer.doneBase q15.stage _ q24 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q5 q9) q12) q25 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q9) q27 :) :);
         (Transfer.discharge _ _ (Arr I J) _ _ q8 q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q32 :)
       exact Transfer.doneClose _ _ q34))

@[simp] theorem put_here (x : I ⟶ᵢ J) (i : I) (j : J) : put x i j i = j := by
  (suffices q0 : ∀ {x6 : Type}, ∀ {x7 : Type}, ∀ (x8 : x7 → x6), ∀ (x9 : x7), ∀ (x10 : x6), @Eq x6 (@Function.update x7 (fun a => x6) (fun a b => Classical.propDecidable (a = b)) x8 x9 x10 x9) x10 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q13 := Arr I J
      let q47 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) J
      have q58 := fun (q22 : ShelfModel.Stage) => have q56 := (fun (q23 : ShelfModel.Sample → Type) (q24 : Rep q22 I q23) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q23 (@Transfer.Prog.models_empty q22) q24 :);
        have q54 := (fun (q25 : ShelfModel.Sample → Type) (q26 : Rep q22 J q25) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ q25 q27 q26 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q28 :); have q53 := (fun (q30 : Reidx q22) (q31 : (i : ShelfModel.Sample) → q23 (q30.run i) → q25 (q30.run i)) (q32 : Rep q30.stage x q31) => have q51 := (fun (q33 : Reidx q30.stage)
        (q34 : (i : ShelfModel.Sample) → q23 (q30.run (q33.run i))) (q35 : Rep q33.stage i q34) => have q49 := (fun (q36 : Reidx q33.stage) (q37 : (i : ShelfModel.Sample) → q25 (q30.run (q33.run (q36.run i)))) (q38 : Rep q36.stage j q37) =>
        have q39 := (Rep.reidx (Rep.reidx (Rep.reidx q24 q30) q33) q36 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q23 (q30.run (q33.run (q36.run i)))) (@Transfer.Prog.models_empty q36.stage) q39 :);
        have q41 := (Rep.reidx (Rep.reidx (Rep.reidx q26 q30) q33) q36 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q25 (q30.run (q33.run (q36.run i)))) q40 q41 :); have q43 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.2 → ρ.2) q13 _ x _ (fun i => q31 (q33.run (q36.run i))) q42 (@Rep.reidx _ q13 _ x _ (@Rep.reidx _ q13 _ x q31 q32 q33) q36) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ (fun i => q34
        (q36.run i)) q43 (Rep.reidx q35 q36) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ j _ q37 q44 q38 :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q42 :);
        have q48 := (@Transfer.Prog.fits q36.stage ((ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.1.2) × ρ.1.1.2) (fun ρ => ρ.1.1.1.1.2 → ρ.1.1.1.2) (fun
        (ρ : (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.1.2) × ρ.1.1.2) => @Function.update ρ.1.1.1.1.2 (fun a => ρ.1.1.1.2) (fun a b => Classical.propDecidable (a = b)) ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) J (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) I (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q13 q47 x) i) j) q13 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q23 (q30.run (q33.run (q36.run i)))⟩, q25 (q30.run (q33.run (q36.run i)))⟩, q31 (q33.run (q36.run i))⟩, q34
        (q36.run i)⟩, q37 i⟩) q45 q46 :); (Transfer.doneBase q36.stage _ q48 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q26 q30) q33) q49 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q24 q30) q51 :) :);
        (Transfer.discharge _ _ q13 _ _ q29 q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22 (Type 1) Type) q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22 (Type 1) Type) q56 :)
      have q80 := fun (q1 : ShelfModel.Stage) => have q78 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 J q2) => have q76 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 I q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ I _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ q2 q7 q3 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q75 := (fun
        (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → q5 (q10.run i) → q2 (q10.run i)) (q12 : Rep q10.stage x q11) => have q73 := (fun (q14 : Reidx q10.stage) (q15 : (i : ShelfModel.Sample) → q5 (q10.run (q14.run i)))
        (q16 : Rep q14.stage i q15) => have q71 := (fun (q17 : Reidx q14.stage) (q18 : (i : ShelfModel.Sample) → q2 (q10.run (q14.run (q17.run i)))) (q19 : Rep q17.stage j q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ I _ (fun i => q5 (q10.run (q14.run (q17.run i)))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx (Rep.reidx q6 q10) q14) q17) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i =>
        q2 (q10.run (q14.run (q17.run i)))) q20 (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q14) q17) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q13 _ x _ (fun i => q11 (q14.run (q17.run i))) q21
        (@Rep.reidx _ q13 _ x _ (@Rep.reidx _ q13 _ x q11 q12 q14) q17) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ (fun i => q15 (q17.run i)) q59 (Rep.reidx q16 q17) :); have q61 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.1.2) J _ j _ q18 q60 q19 :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q58) _ q61 :); have q63 := (@Transfer.Prog.models_push q17.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
        ρ.1.2 → ρ.2) q13 q47 (put x i j) (fun i => ⟨⟨PUnit.unit, q5 (q10.run (q14.run (q17.run i)))⟩, q2 (q10.run (q14.run (q17.run i)))⟩) (fun (x34 : ShelfModel.Sample) => @Function.update (q5 (q10.run (q14.run (q17.run x34)))) (fun a =>
        q2 (q10.run (q14.run (q17.run x34)))) (fun a b => Classical.propDecidable (a = b)) (q11 (q14.run (q17.run x34))) (q15 (q17.run x34)) (q18 x34)) q21 q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _
        (fun i => q15 (q17.run i)) q63 (Rep.reidx q16 q17) :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I J (put x i j) i) _ q64 :); have q66 := (Transfer.tr_eq _ _ (ieval (put x i j) i) _ _ _ q65 q19 :);
        have q69 := (fun (q67 : ShelfModel.Sample) => @q0 (q2 (q10.run (q14.run (q17.run q67)))) (q5 (q10.run (q14.run (q17.run q67)))) (q11 (q14.run (q17.run q67))) (q15 (q17.run q67)) (q18 q67) :); (Transfer.doneBase q17.stage _
        (Transfer.finish _ _ q66 q69) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q10) q14) q71 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q6 q10) q73 :) :); (Transfer.discharge _ _ q13 _ _ q9 q75 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q76 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q78 :)
      exact Transfer.doneClose _ _ q80); clear I J put_here x i j; intro J I x i j); simp

@[simp] theorem put_other (x : I ⟶ᵢ J) {i k : I} (j : J) (ne : k ≠ i) :
    put x i j k = x k := by (suffices q0 : ∀ {x8 : Type}, ∀ {x9 : x8}, ∀ {x10 : x8}, (¬x9 = x10) → ∀ {x12 : Type}, ∀ (x13 : x8 → x12), ∀ (x14 : x12), @Eq x12 (@Function.update x8 (fun a => x12) (fun a b => Classical.propDecidable
                               (a = b)) x13 x10 x14 x9) (x13 x9) from (by
                                set_option backward.isDefEq.respectTransparency false in
                                let q4 := GermKit.U.standard Type
                                let q22 := Arr I J
                                let q53 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) J
                                have q64 := fun (q28 : ShelfModel.Stage) => have q62 := (fun (q29 : ShelfModel.Sample → Type) (q30 : Rep q28 I q29) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q29
                                  (@Transfer.Prog.models_empty q28) q30 :); have q60 := (fun (q31 : ShelfModel.Sample → Type) (q32 : Rep q28 J q31) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ q31 q33 q32 :);
                                  have q35 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q34 :); have q59 := (fun (q36 : Reidx q28) (q37 : (i : ShelfModel.Sample) → q29 (q36.run i) → q31 (q36.run i))
                                  (q38 : Rep q36.stage x q37) => have q57 := (fun (q39 : Reidx q36.stage) (q40 : (i : ShelfModel.Sample) → q29 (q36.run (q39.run i))) (q41 : Rep q39.stage i q40) => have q55 := (fun (q42 : Reidx q39.stage)
                                  (q43 : (i : ShelfModel.Sample) → q31 (q36.run (q39.run (q42.run i)))) (q44 : Rep q42.stage j q43) => have q45 := (Rep.reidx (Rep.reidx (Rep.reidx q30 q36) q39) q42 :);
                                  have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q29 (q36.run (q39.run (q42.run i)))) (@Transfer.Prog.models_empty q42.stage) q45 :); have q47 := (Rep.reidx (Rep.reidx
                                  (Rep.reidx q32 q36) q39) q42 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q31 (q36.run (q39.run (q42.run i)))) q46 q47 :); have q49 := (Transfer.Prog.models_push _
                                  (fun ρ => ρ.1.2 → ρ.2) q22 _ x _ (fun i => q37 (q39.run (q42.run i))) q48 (@Rep.reidx _ q22 _ x _ (@Rep.reidx _ q22 _ x q37 q38 q39) q42) :); have q50 := (Transfer.Prog.models_push _ (fun ρ =>
                                  ρ.1.1.2) I _ i _ (fun i => q40 (q42.run i)) q49 (Rep.reidx q41 q42) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ j _ q43 q50 q44 :); have q52 := (Transfer.Prog.rep_readType _
                                  (fun ρ => ρ.1.2 → ρ.2) _ _ q48 :); have q54 := (@Transfer.Prog.fits q42.stage ((ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.1.2) × ρ.1.1.2) (fun ρ => ρ.1.1.1.1.2 → ρ.1.1.1.2)
                                  (fun (ρ : (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.1.2) × ρ.1.1.2) => @Function.update ρ.1.1.1.1.2 (fun a => ρ.1.1.1.2) (fun a b => Classical.propDecidable
                                  (a = b)) ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) J (Transfer.Prog.push
                                  ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) I (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q22 q53 x) i) j) q22 (fun i =>
                                  ⟨⟨⟨⟨⟨PUnit.unit, q29 (q36.run (q39.run (q42.run i)))⟩, q31 (q36.run (q39.run (q42.run i)))⟩, q37 (q39.run (q42.run i))⟩, q40 (q42.run i)⟩, q43 i⟩) q51 q52 :); (Transfer.doneBase q42.stage _ q54 :) :);
                                  (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q32 q36) q39) q55 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q30 q36) q57 :) :); (Transfer.discharge _ _ q22 _ _ q35 q59 :) :);
                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28 (Type 1) Type) q60 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28 (Type 1) Type) q62 :)
                                have q91 := fun (q1 : ShelfModel.Stage) => have q89 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q88 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → q2 (q5.run i))
                                  (q7 : Rep q5.stage k q6) => have q86 := (fun (q8 : Reidx q5.stage) (q9 : (i : ShelfModel.Sample) → q2 (q5.run (q8.run i))) (q10 : Rep q8.stage i q9) => have q11 := (Transfer.tr_not _ _
                                  (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx q7 q8) q10) :); have q85 := (fun (q12 : Reidx q8.stage) (q13 : ∀ (i : ShelfModel.Sample), ¬q6 (q8.run (q12.run i)) = q9 (q12.run i)) =>
                                  have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q5.run (q8.run (q12.run i)))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q8) q12) :);
                                  have q83 := (fun (q14 : ShelfModel.Sample → Type) (q15 : Rep q12.stage J q14) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ q14 q16 q15 :); have q18 := (Transfer.Prog.rep_readType _
                                  (fun ρ => ρ.1.2 → ρ.2) _ _ q17 :); have q82 := (fun (q19 : Reidx q12.stage) (q20 : (i : ShelfModel.Sample) → q2 (q5.run (q8.run (q12.run (q19.run i)))) → q14 (q19.run i)) (q21 : Rep q19.stage x q20) =>
                                  have q80 := (fun (q23 : Reidx q19.stage) (q24 : (i : ShelfModel.Sample) → q14 (q19.run (q23.run i))) (q25 : Rep q23.stage j q24) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _
                                  (fun i => q2 (q5.run (q8.run (q12.run (q19.run (q23.run i)))))) (@Transfer.Prog.models_empty q23.stage) (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ (Rep.reidx (Rep.reidx
                                  (Rep.reidx q3 q5) q8) q12) q19) q23) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q14 (q19.run (q23.run i))) q26 (Rep.reidx (Rep.reidx q15 q19) q23) :);
                                  have q65 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q22 _ x _ (fun i => q20 (q23.run i)) q27 (@Rep.reidx _ q22 _ x q20 q21 q23) :); have q66 := (Rep.reidx (Rep.reidx
                                  (Rep.reidx q10 q12) q19) q23 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ (fun i => q9 (q12.run (q19.run (q23.run i)))) q65 q66 :); have q68 := (Transfer.Prog.models_push _
                                  (fun ρ => ρ.1.1.2) J _ j _ q24 q67 q25 :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q64) _ q68 :); have q70 := (@Transfer.Prog.models_push q23.stage
                                  ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q22 q53 (put x i j) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q8.run (q12.run (q19.run (q23.run i)))))⟩, q14 (q19.run (q23.run i))⟩) (fun
                                  (x43 : ShelfModel.Sample) => @Function.update (q2 (q5.run (q8.run (q12.run (q19.run (q23.run x43)))))) (fun a => q14 (q19.run (q23.run x43))) (fun a b => Classical.propDecidable (a = b)) (q20 (q23.run x43))
                                  (q9 (q12.run (q19.run (q23.run x43)))) (q24 x43)) q27 q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ k _ (fun i => q6 (q8.run (q12.run (q19.run (q23.run i))))) q70
                                  (@Rep.reidx _ I _ k _ (@Rep.reidx _ I _ k _ (@Rep.reidx _ I _ k _ (Rep.reidx q7 q8) q12) q19) q23) :); have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I J (put x i j) k) _ q71 :);
                                  have q73 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ k _ (fun i => q6 (q8.run (q12.run (q19.run (q23.run i))))) q65 (@Rep.reidx _ I _ k _ (@Rep.reidx _ I _ k _ (@Rep.reidx _ I _ k _
                                  (Rep.reidx q7 q8) q12) q19) q23) :); have q74 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I J x k) _ q73 :); have q75 := (Transfer.tr_eq _ _ (ieval (put x i j) k) (ieval x k) _ _ q72 q74 :);
                                  have q78 := (fun (q76 : ShelfModel.Sample) => @q0 _ _ _ (q13 (q19.run (q23.run q76))) (q14 (q19.run (q23.run q76))) (q20 (q23.run q76)) (q24 q76) :); (Transfer.doneBase q23.stage _
                                  (Transfer.finish _ _ q75 q78) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q15 q19) q80 :) :); (Transfer.discharge _ _ q22 _ _ q18 q82 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                  (@Transfer.tr_std q12.stage (Type 1) Type) q83 :) :); (Transfer.dischargeProof _ _ _ ne _ q11 q85 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q5) q86 :) :);
                                  (Transfer.discharge _ _ _ _ _ q3 q88 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q89 :)
                                exact Transfer.doneClose _ _ q91); clear I J put_other x i k j ne; intro I k i ne J x j); simp [ne]

theorem ravg_put [Testable J] [Testable (I ⟶ᵢ J)] [Nonempty J]
    (i : I) (f : (I ⟶ᵢ J) → G.R) (lf : Legal f) :
    ravg f = ravg fun x => ravg fun j => f (put x i j) :=
  ravg_refresh (lr := by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (Plot.app (Plot.app (Plot.app (legal_ieval J_1) (legal_auto I J_1)) (legal_auto J J_1)) ‹Plot x›) (legal_auto i J_1))
    (lw := by exact fun I_1 => plot_fun (α := fun i => Obj.El (I ⟶ᵢ J)) (β := fun i x => Obj.El J → Obj.El (I ⟶ᵢ J)) fun J_1 r x a => plot_fun (α := fun i => Obj.El J) (β := fun i x => Obj.El (I ⟶ᵢ J)) fun J_2 r x_1 a =>
                Transfer.Prog.plot_read ((ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.1.2) × ρ.1.1.2) (fun ρ => ρ.1.1.1.1.2 → ρ.1.1.1.2) (fun ρ => @Function.update _ (fun a => ρ.1.1.1.2) (fun a b =>
                Classical.propDecidable (a = b)) ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (Transfer.Prog.plot_push
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
    Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) J) J_2) (Plot.app (α := fun i => Obj.El ↑J_1) (β := fun i x => Obj.El (I ⟶ᵢ J)) (T := internalSpace Dyn)
    (f := fun x_2 => x) (Plot.asLegal (α := fun i => Obj.El (I ⟶ᵢ J)) ‹Plot (α := fun i => Obj.El (I ⟶ᵢ J)) (S := internalSpace Dyn) x› J_2) (Plot.app (α := fun i => Obj.El ↑J_2) (β := fun i x => Obj.El ↑J_1) (legal_ieval_const r J_2)
    (plot_id J_2)))) (legal_auto i J_2)) ‹Plot (α := fun i => Obj.El J) (S := internalSpace Dyn) x_1›)) (lf := by exact fun I => lf I) (fun x : I ⟶ᵢ J => x i) (fun x j => put x i j)
    (by (suffices q0 : ∀ {x10 : Type}, ∀ {x11 : Type}, ∀ (x12 : x10), ∀ (x13 : x10 → x11), ∀ (j : x11), @Eq (x10 → x11) (@Function.update x10 (fun a => x11) (fun a b => Classical.propDecidable (a = b)) (@Function.update x10 (fun a => x11)
           (fun a b => Classical.propDecidable (a = b)) x13 x12 j) x12 (x13 x12)) x13 from (by
            set_option backward.isDefEq.respectTransparency false in
            let q4 := GermKit.U.standard Type
            let q14 := Arr I J
            let q47 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) J
            have q121 := fun (q1 : ShelfModel.Stage) => have q119 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q117 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 J q5) => have q116 := (fun (q7 : Reidx q1)
              (q8 : (i : ShelfModel.Sample) → q2 (q7.run i)) (q9 : Rep q7.stage i q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :);
              have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q5 (q7.run i)) q10 (Rep.reidx q6 q7) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q110 := (fun
              (q13 : Obj.El q14) (q15 : Reidx q7.stage) (q16 : (i : ShelfModel.Sample) → q2 (q7.run (q15.run i)) → q5 (q7.run (q15.run i))) (q17 : Rep q15.stage q13 q16) => have q108 := (fun (q18 : Obj.El J) (q19 : Reidx q15.stage)
              (q20 : (i : ShelfModel.Sample) → q5 (q7.run (q15.run (q19.run i)))) (q21 : Rep q19.stage q18 q20) => let q48 := (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) I
              (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q14 q47 (put q13 i q18)) i :); have q59 := (fun (q22 : ShelfModel.Stage) => have q57 := (fun (q23 : ShelfModel.Sample → Type)
              (q24 : Rep q22 I q23) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q23 (@Transfer.Prog.models_empty q22) q24 :); have q55 := (fun (q25 : ShelfModel.Sample → Type) (q26 : Rep q22 J q25) =>
              have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ q25 q27 q26 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q28 :); have q54 := (fun (q30 : Reidx q22)
              (q31 : (i : ShelfModel.Sample) → q23 (q30.run i) → q25 (q30.run i)) (q32 : Rep q30.stage (put q13 i q18) q31) => have q52 := (fun (q33 : Reidx q30.stage) (q34 : (i : ShelfModel.Sample) → q23 (q30.run (q33.run i)))
              (q35 : Rep q33.stage i q34) => have q50 := (fun (q36 : Reidx q33.stage) (q37 : (i : ShelfModel.Sample) → q25 (q30.run (q33.run (q36.run i)))) (q38 : Rep q36.stage (ieval q13 i) q37) => have q39 := (Rep.reidx (Rep.reidx
              (Rep.reidx q24 q30) q33) q36 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q23 (q30.run (q33.run (q36.run i)))) (@Transfer.Prog.models_empty q36.stage) q39 :); have q41 := (Rep.reidx
              (Rep.reidx (Rep.reidx q26 q30) q33) q36 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q25 (q30.run (q33.run (q36.run i)))) q40 q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ =>
              ρ.1.2 → ρ.2) q14 _ (put q13 i q18) _ (fun i => q31 (q33.run (q36.run i))) q42 (@Rep.reidx _ q14 _ _ _ (@Rep.reidx _ q14 _ _ q31 q32 q33) q36) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ (fun i =>
              q34 (q36.run i)) q43 (Rep.reidx q35 q36) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ (ieval q13 i) _ q37 q44 q38 :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q42 :);
              have q49 := (@Transfer.Prog.fits q36.stage ((ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.1.2) × ρ.1.1.2) (fun ρ => ρ.1.1.1.1.2 → ρ.1.1.1.2) (fun
              (ρ : (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.1.2) × ρ.1.1.2) => @Function.update ρ.1.1.1.1.2 (fun a => ρ.1.1.1.2) (fun a b => Classical.propDecidable (a = b)) ρ.1.1.2 ρ.1.2 ρ.2)
              (Transfer.Prog.push ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) J q48 (ieval q13 i)) q14 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q23 (q30.run (q33.run (q36.run i)))⟩, q25 (q30.run (q33.run
              (q36.run i)))⟩, q31 (q33.run (q36.run i))⟩, q34 (q36.run i)⟩, q37 i⟩) q45 q46 :); (Transfer.doneBase q36.stage _ q49 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q26 q30) q33) q50 :) :);
              (Transfer.discharge _ _ _ _ _ (Rep.reidx q24 q30) q52 :) :); (Transfer.discharge _ _ q14 _ _ q29 q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22 (Type 1) Type) q55 :) :); (Transfer.dischargeFixed _ _ _ _ _
              (@Transfer.tr_std q22 (Type 1) Type) q57 :) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q7.run (q15.run (q19.run i)))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx
              (Rep.reidx q3 q7) q15) q19) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q5 (q7.run (q15.run (q19.run i)))) q60 (Rep.reidx (Rep.reidx (Rep.reidx q6 q7) q15) q19) :); have q97 := (fun
              (q62 : ShelfModel.Stage) => have q95 := (fun (q63 : ShelfModel.Sample → Type) (q64 : Rep q62 I q63) => have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q63 (@Transfer.Prog.models_empty q62) q64 :);
              have q93 := (fun (q65 : ShelfModel.Sample → Type) (q66 : Rep q62 J q65) => have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ q65 q67 q66 :); have q69 := (Transfer.Prog.rep_readType _ (fun ρ =>
              ρ.1.2 → ρ.2) _ _ q68 :); have q92 := (fun (q70 : Reidx q62) (q71 : (i : ShelfModel.Sample) → q63 (q70.run i) → q65 (q70.run i)) (q72 : Rep q70.stage q13 q71) => have q90 := (fun (q73 : Reidx q70.stage)
              (q74 : (i : ShelfModel.Sample) → q63 (q70.run (q73.run i))) (q75 : Rep q73.stage i q74) => have q88 := (fun (q76 : Reidx q73.stage) (q77 : (i : ShelfModel.Sample) → q65 (q70.run (q73.run (q76.run i))))
              (q78 : Rep q76.stage q18 q77) => have q79 := (Rep.reidx (Rep.reidx (Rep.reidx q64 q70) q73) q76 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q63 (q70.run (q73.run (q76.run i))))
              (@Transfer.Prog.models_empty q76.stage) q79 :); have q81 := (Rep.reidx (Rep.reidx (Rep.reidx q66 q70) q73) q76 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q65 (q70.run (q73.run
              (q76.run i)))) q80 q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q14 _ q13 _ (fun i => q71 (q73.run (q76.run i))) q82 (@Rep.reidx _ q14 _ q13 _ (@Rep.reidx _ q14 _ q13 q71 q72 q73) q76) :);
              have q84 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ (fun i => q74 (q76.run i)) q83 (Rep.reidx q75 q76) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ q18 _ q77 q84 q78 :);
              have q86 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q82 :); have q87 := (@Transfer.Prog.fits q76.stage ((ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.1.2) × ρ.1.1.2) (fun ρ =>
              ρ.1.1.1.1.2 → ρ.1.1.1.2) (fun (ρ : (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.1.2) × ρ.1.1.2) => @Function.update ρ.1.1.1.1.2 (fun a => ρ.1.1.1.2) (fun a b => Classical.propDecidable
              (a = b)) ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) J (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2))
              (fun ρ => ρ.1.1.2) I (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q14 q47 q13) i) q18) q14 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q63 (q70.run (q73.run (q76.run i)))⟩, q65 (q70.run (q73.run
              (q76.run i)))⟩, q71 (q73.run (q76.run i))⟩, q74 (q76.run i)⟩, q77 i⟩) q85 q86 :); (Transfer.doneBase q76.stage _ q87 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q66 q70) q73) q88 :) :);
              (Transfer.discharge _ _ _ _ _ (Rep.reidx q64 q70) q90 :) :); (Transfer.discharge _ _ q14 _ _ q69 q92 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q62 (Type 1) Type) q93 :) :); (Transfer.dischargeFixed _ _ _ _ _
              (@Transfer.tr_std q62 (Type 1) Type) q95 :) :); have q98 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q14 _ q13 _ (fun i => q16 (q19.run i)) q61 (@Rep.reidx _ q14 _ q13 q16 q17 q19) :);
              have q99 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ (fun i => q8 (q15.run (q19.run i))) q98 (Rep.reidx (Rep.reidx q9 q15) q19) :); have q100 := (Transfer.Prog.models_push _ (fun ρ =>
              ρ.1.1.2) J _ q18 _ q20 q99 q21 :); have q101 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q97) _ q100 :); have q102 := (@Transfer.Prog.models_push q19.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
              ρ.1.2 → ρ.2) q14 q47 (put q13 i q18) (fun i => ⟨⟨PUnit.unit, q2 (q7.run (q15.run (q19.run i)))⟩, q5 (q7.run (q15.run (q19.run i)))⟩) (fun (x42 : ShelfModel.Sample) => @Function.update (q2 (q7.run (q15.run (q19.run x42))))
              (fun a => q5 (q7.run (q15.run (q19.run x42)))) (fun a b => Classical.propDecidable (a = b)) (q16 (q19.run x42)) (q8 (q15.run (q19.run x42))) (q20 x42)) q61 q101 :); have q103 := (Transfer.Prog.models_push _ (fun ρ =>
              ρ.1.1.2) I _ i _ (fun i => q8 (q15.run (q19.run i))) q102 (Rep.reidx (Rep.reidx q9 q15) q19) :); have q104 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I J q13 i) _ q99 :);
              have q105 := (@Transfer.Prog.models_push q19.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) J q48 (ieval q13 i) (fun (x45 : ShelfModel.Sample) => @Sigma.mk
              ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) (@Sigma.mk ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (⟨⟨PUnit.unit, q2 (q7.run (q15.run (q19.run x45)))⟩, q5 (q7.run (q15.run
              (q19.run x45)))⟩) (@Function.update (q2 (q7.run (q15.run (q19.run x45)))) (fun a => q5 (q7.run (q15.run (q19.run x45)))) (fun a b => Classical.propDecidable (a = b)) (q16 (q19.run x45)) (q8 (q15.run (q19.run x45))) (q20 x45)))
              (q8 (q15.run (q19.run x45)))) (fun i => q16 (q19.run i) (q8 (q15.run (q19.run i)))) q103 q104 :); have q106 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q59) _ q105 :); (Transfer.tr_eq _ _ (put
              (put q13 i q18) i (ieval q13 i)) _ _ _ q106 (@Rep.reidx _ q14 _ q13 q16 q17 q19) :) :); (@Transfer.tr_all q15.stage J (fun i => q5 (q7.run (q15.run i))) (fun j => put (put q13 i j) i (ieval q13 i) = q13) (fun
              (x30 : ShelfModel.Sample) => fun (j : q5 (q7.run (q15.run x30))) => @Eq (q2 (q7.run (q15.run x30)) → q5 (q7.run (q15.run x30))) (@Function.update (q2 (q7.run (q15.run x30))) (fun a => q5 (q7.run (q15.run x30))) (fun a b =>
              Classical.propDecidable (a = b)) (@Function.update (q2 (q7.run (q15.run x30))) (fun a => q5 (q7.run (q15.run x30))) (fun a b => Classical.propDecidable (a = b)) (q16 x30) (q8 (q15.run x30)) j) (q8 (q15.run x30)) (q16 x30 (q8
              (q15.run x30)))) (q16 x30)) (Rep.reidx (Rep.reidx q6 q7) q15) q108 :) :); have q111 := (Transfer.tr_all q14 _ (fun i_1 => ∀ (j : Obj.El J), put (put i_1 i j) i (ieval i_1 i) = i_1) (fun (x26 : ShelfModel.Sample) => fun
              (x27 : q2 (q7.run x26) → q5 (q7.run x26)) => ∀ (j : q5 (q7.run x26)), @Eq (q2 (q7.run x26) → q5 (q7.run x26)) (@Function.update (q2 (q7.run x26)) (fun a => q5 (q7.run x26)) (fun a b => Classical.propDecidable (a = b))
              (@Function.update (q2 (q7.run x26)) (fun a => q5 (q7.run x26)) (fun a b => Classical.propDecidable (a = b)) x27 (q8 x26) j) (q8 x26) (x27 (q8 x26))) x27) q12 q110 :); have q114 := (fun (q112 : ShelfModel.Sample) => @q0 (q2
              (q7.run q112)) (q5 (q7.run q112)) (q8 q112) :); (Transfer.doneBase q7.stage _ (Transfer.finish _ _ q111 q114) :) :); (Transfer.discharge _ _ _ _ _ q3 q116 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
              (Type 1) Type) q117 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q119 :)
            exact Transfer.doneClose _ _ q121); rename_i qc2 qc1 qc0; clear I J ravg_put qc2 qc1 qc0 i f lf; intro I J i); intros; simp) (fun x j => put_here x i j) f

abbrev Bit := fixed Bool
local notation "U" => HDist.unif Bit
/-- From OAI.NumberTheory.RankCircuits/Pas/Compression/Coin. -/
theorem ravg_bit (f : Bit → G.R) (h : Legal f) :
    ravg f = (f (std false) + f (std true)) / 2 := by
  unfold ravg
  obtain ⟨a,ha⟩ := h.approxRes
  have t := reval_approx (HDist.measure U) (by exact fun I => legal_ieval_const a I) ha
  have e : hexpect U (fun i => a i) = (a (std false) + a (std true)) / 2 := by
    (suffices q0 : ∀ (capture : Finite Bool) (capture_1 : ∃ (i : Bool), @Membership.mem Bool (Finset Bool) (@SetLike.instMembership (Finset Bool) Bool (@Finset.instSetLike Bool)) (@Finset.univ Bool (@Fintype.ofFinite Bool
       (HFinset.univ._proof_1 (@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finite ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
       Type) PUnit.unit Bool) capture)))) i) (a : Bool → Real), @Eq Real (@FMeasure.eval Bool (@FProb.toFMeasure Bool (@FProb.uniform Bool (@Finset.univ Bool (@Fintype.ofFinite Bool (HFinset.univ._proof_1 (@Subtype.mk (@Sigma PUnit.{1} fun
       (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finite ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Bool) capture)))) (HDist.uniform._proof_1 (@Subtype.mk (@Sigma
       (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finset ρ.2) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
       Type) => Finset ρ.2) => ∃ (i : ρ.1.2), @Membership.mem ρ.1.2 (Finset ρ.1.2) (@SetLike.instMembership (Finset ρ.1.2) ρ.1.2 (@Finset.instSetLike ρ.1.2)) ρ.2 i) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun
       (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finset ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Bool) (@Finset.univ Bool (@Fintype.ofFinite Bool (HFinset.univ._proof_1 (@Subtype.mk
       (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finite ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit Bool) capture))))) capture_1)))) fun (i : Bool) =>
       a i) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (a false) (a true)) (@Nat.cast Real Real.instNatCast (nat_lit 2))) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q5 := @instNonemptyHy _ (@instNonemptyOfInhabited Bool instInhabitedBool)
        have q6 := @HDist.unif._proof_1 _ (@instHFiniteFixedOfFinite _ Bool.instFinite) q5
        have q12 := @HFinset.univ._proof_2 _ (@instHFiniteFixedOfFinite _ Bool.instFinite)
        let q14 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Bit
        have q16 := @instHFiniteFixedOfFinite _ Bool.instFinite
        let q26 := fixed ℝ
        let q31 := HDist.measure (HDist.unif Bit)
        let q32 := opackOn (HFinset.pred (HMeasure.supp q31)) fun i => ieval a i
        let q55 := ieval a (std false) + ieval a (std true)
        have q56 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        have q57 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q55 2
        have q58 := @instAddHy._proof_1 ℝ Real.instAdd (ieval a (std false)) (ieval a (std true))
        have q74 := fun (q1 : ShelfModel.Stage) => have q2 := (Transfer.tr_fact (IsHFinite Bit) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1)
          (@Transfer.tr_std q1 Type Bool))) :); have q72 := (fun (q3 : Reidx q1) (q4 : ∀ (i : ShelfModel.Sample), Finite Bool) => have q20 := (fun (q7 : Obj.El Bit) (q8 : Reidx q3.stage) (q9 : ShelfModel.Sample → Bool)
          (q10 : Rep q8.stage q7 q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q8.stage) (@Transfer.tr_std q8.stage Type Bool) :);
          have q15 := (@Transfer.Prog.models_assumeProof q8.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _ q14 (@instHFiniteFixedOfFinite _ Bool.instFinite) (fun i => ⟨PUnit.unit, Bool⟩) (fun (q13 : ShelfModel.Sample) => q4
          (q8.run q13)) q11 :); have q17 := (@Transfer.Prog.models_push q8.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset Bit) q14 (HFinset.univ Bit) (fun i => ⟨PUnit.unit, Bool⟩) (fun (i : ShelfModel.Sample) =>
          @Finset.univ Bool (Fintype.ofFinite Bool)) q11 (Transfer.Prog.rep_read _ _ _ _ _ q12 _ q15) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) Bit _ q7 _ q9 q17 q10 :); (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.2 ∈ ρ.1.2) _ _ q18 :) :); have q21 := (@Transfer.tr_ex q3.stage Bit (fun i => Bool) (fun i => i ∈ HFinset.univ Bit) (fun (i : ShelfModel.Sample) => fun (x19 : Bool) => @Membership.mem Bool (Finset Bool) _ (@Finset.univ Bool
          (Fintype.ofFinite Bool)) x19) (@Transfer.tr_std q3.stage Type Bool) q20 :); have q71 := (fun (q22 : Reidx q3.stage) (q23 : ∀ (i : ShelfModel.Sample), @Exists Bool (fun (x21 : Bool) => @Membership.mem Bool (Finset Bool) _
          (@Finset.univ Bool (Fintype.ofFinite Bool)) x21)) => let q24 := (q22.stage :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q24)
          (@Transfer.tr_std q24 Type Bool) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q26 _ (fun i => ℝ) q25 (@Transfer.tr_std q24 Type ℝ) :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q27 :); have q34 := (fun (q33 : ShelfModel.Sample) => q4 (q22.run q33) :); have q35 := (@Transfer.Prog.models_assumeProof q24 ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _ q14 q16 (fun i =>
          ⟨PUnit.unit, Bool⟩) q34 q25 :); have q36 := (@Transfer.Prog.models_push q24 ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset Bit) q14 (HFinset.univ Bit) (fun i => ⟨PUnit.unit, Bool⟩) (fun (i : ShelfModel.Sample) =>
          @Finset.univ Bool (Fintype.ofFinite Bool)) q25 (Transfer.Prog.rep_read _ _ _ _ _ q12 _ q35) :); have q37 := (@Transfer.Prog.models_assumeProof q24 ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) _
          (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset Bit) q14 (HFinset.univ Bit)) q6 (fun (i : ShelfModel.Sample) => @Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, Bool⟩)
          (@Finset.univ Bool (Fintype.ofFinite Bool))) q23 q36 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (HDist.uniform._proof_2 _ q6) _ q37 :); have q39 := (@Transfer.Prog.models_push q24 ((_ : PUnit.{1}) × Type) (fun ρ =>
          FProb ρ.2) (HDist Bit) q14 (HDist.unif Bit) (fun i => ⟨PUnit.unit, Bool⟩) (fun (i : ShelfModel.Sample) => @FProb.uniform Bool (@Finset.univ Bool (Fintype.ofFinite Bool)) (@HDist.uniform._proof_1 (@Subtype.mk
          ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, Bool⟩) (@Finset.univ Bool (Fintype.ofFinite Bool))) (q23 i)))) q25 q38 :);
          have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@HDist.measure._proof_1 Bit (HDist.unif Bit)) _ q39 :); have q41 := (@Transfer.Prog.models_push q24 ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) (HMeasure Bit) q14 q31 (fun i =>
          ⟨PUnit.unit, Bool⟩) (fun (i : ShelfModel.Sample) => @FProb.toFMeasure Bool (@FProb.uniform Bool (@Finset.univ Bool (Fintype.ofFinite Bool)) (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2)
          (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, Bool⟩) (@Finset.univ Bool (Fintype.ofFinite Bool))) (q23 i))))) q25 q40 :); have q69 := (fun (q29 : ShelfModel.Sample → Bool → ℝ)
          (q30 : Rep q24 a q29) => have q51 := (fun (q42 : Obj.El Bit) (q43 : Reidx q24) (q44 : ShelfModel.Sample → Bool) (q45 : Rep q43.stage q42 q44) => have q46 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q43.stage) (@Transfer.tr_std q43.stage Type Bool) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q26 _
          (fun i => ℝ) q46 (@Transfer.tr_std q43.stage Type ℝ) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr Bit q26) _ a _ (fun i => q29 (q43.run i)) q47 (Rep.reidx q30 q43) :);
          have q49 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Bit _ q42 _ q44 q48 q45 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Bit q26 a q42) _ q49 :) :); have q52 := (opackOn_rep _ _ (fun i => ieval a i) _ _ _
          (@Transfer.tr_std q24 Type Bool) (@Transfer.tr_std q24 Type ℝ) q51 (HFinset.pred (HMeasure.supp q31)) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr Bit q26) _ q32 _ (fun i i_1 => q29 i i_1) q41 q52 :);
          have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.eval._proof_1 Bit q31 q32) _ q53 :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Bit q26 a (std false)) _ (@Transfer.Prog.models_push q24 _ _ _ _ _ _ _
          (@Transfer.Prog.models_push q24 _ _ _ _ a _ q29 q27 q30) (@Transfer.tr_std q24 Bool _)) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q26 _ (ieval a (std false)) _ (fun i => q29 i false)
          (@Transfer.Prog.models_empty q24) q59 :); have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Bit q26 a (std true)) _ (@Transfer.Prog.models_push q24 _ _ _ _ _ _ _
          (@Transfer.Prog.models_push q24 _ _ _ _ a _ q29 q27 q30) (@Transfer.tr_std q24 Bool _)) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q26 _ (ieval a (std true)) _ (fun i => q29 i true) q60 q61 :);
          have q63 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q26 _ q55 _ (fun i => q29 i false + q29 i true) (@Transfer.Prog.models_empty q24) (Transfer.Prog.rep_read _ _ _ _ _ q58 _ q62) :); have q64 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) q26 _ 2 _ (fun i => Nat.cast 2) q63 (@Transfer.tr_std q24 ℝ (Nat.cast 2)) :); have q65 := (Transfer.tr_eq _ _ (hexpect (HDist.unif Bit) fun i => ieval a i) _ _ _ q54 (Transfer.Prog.rep_read _ _ _ _ _ q57 _ q64) :);
          have q67 := (fun (q66 : ShelfModel.Sample) => q0 (q4 (q22.run q66)) (q23 q66) (q29 q66) :); (Transfer.doneBase q24 _ (Transfer.finish _ _ q65 q67) :) :); (Transfer.dischargeFixed _ _ (Arr Bit q26) _ _ q28 q69 :) :);
          (Transfer.dischargeProof _ _ _ (id q6) _ q21 q71 :) :); (Transfer.dischargeProof _ _ _ (id (@instHFiniteFixedOfFinite _ Bool.instFinite)) _ q2 q72 :)
        exact Transfer.doneClose _ _ q74); clear a ha t; intro capture capture a); rw [FProb.eval_uniform]
    trans ((∑ i, a i) / ↑(Fintype.card Bool))
    · unfold Fintype.card; congr!
    · simp [add_comm]
  unfold hexpect at e
  rw [e] at t
  unfold rexpect
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @instHFiniteFixedOfFinite _ Bool.instFinite
   have q3 := @instNonemptyHy _ (@instNonemptyOfInhabited Bool instInhabitedBool)
   have q4 := @instModMassMeasure Bit G (HDist.unif Bit)
   let q5 := reval (HDist.measure (HDist.unif Bit)) f
   let q6 := std false
   have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q8 := (f q6 + f (std true)) / 2
   have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q10 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q9 }
   let q11 := Tropic.Step.one q10
   let q12 := ieval a (std true)
   let q13 := Scale.R.val (f (std true))
   let q14 := q12 - q13
   have q15 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v G) q11 q14) (@Iff.refl _) (ha (std true))
   let q17 := Tropic.Step.two q10
   let q18 := Scale.R.val q5
   let q19 := @HDiv.hDiv (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (Scale.R.val (f q6 + f (std true))) (@Scale.R.val G 2)
   let q20 := Tropic.Op.sub q10 q18 q19
   let q21 := Scale.R.val (f q6)
   let q22 := ieval a q6
   let q23 := q22 + q12
   let q24 := q23 / 2
   let q25 := q24 - q18
   let q26 := q22 - q21
   let q27 : (Tropic.Basis q10) := { base := nat_lit 37, env := Tropic.fork q10 (nat_lit 6) (Tropic.fork q10 (nat_lit 2) (Tropic.fork q10 (nat_lit 0) (fun (h : ℕ) => q14) (Tropic.fork q10 (nat_lit 1) (fun (h : ℕ) => q11) fun (h : ℕ) =>
                                       q20)) (Tropic.fork q10 (nat_lit 4) (Tropic.fork q10 (nat_lit 3) (fun (h : ℕ) => q21) fun (h : ℕ) => q13) (Tropic.fork q10 (nat_lit 5) (fun (h : ℕ) => q21 + q13) fun (h : ℕ) => q19))) (Tropic.fork q10
     (nat_lit 9) (Tropic.fork q10 (nat_lit 7) (fun (h : ℕ) => q18) (Tropic.fork q10 (nat_lit 8) (fun (h : ℕ) => q22) fun (h : ℕ) => q12)) (Tropic.fork q10 (nat_lit 11) (Tropic.fork q10 (nat_lit 10) (fun (h : ℕ) => q23) fun (h : ℕ) => q24)
     (Tropic.fork q10 (nat_lit 12) (fun (h : ℕ) => q25) fun (h : ℕ) => q26))) }
   have q28 := Tropic.spot_intro q10 q27 5 (q21 + q13) 37 rfl rfl
   have q29 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q10 2)
   let q30 := Tropic.Op.inv q10 2
   have q31 := Tropic.Op.flipMul q10 (q21 + q13) q30 q19 (@Tropic.Op.divRow q10 _ _)
   have q32 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q10 q27 6 q19 37 rfl rfl) _ _ q28 _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q31 q29)
   have q33 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q10 _ _ _ (@Tropic.spot_intro q10 _ 3 _ 37 rfl rfl) q13 _ (@Tropic.spot_intro q10 _ 4 q13 37 rfl rfl) _ _ (@Tropic.spot_intro q10 _ 5 _ 37 rfl rfl) rfl) _ (Tropic.Lin.rzNeg _ _ _ q32)
   have q34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q10 q27 _ (@Tropic.Lin.radd q10 q27 q20 _ (@Tropic.spot_intro q10 q27 2 q20 37 rfl rfl) q19 _ (Tropic.spot_intro q10 q27 6 q19 37 rfl rfl) q18 _
     (@Tropic.spot_intro q10 q27 7 q18 37 rfl rfl) (@Tropic.Op.subRow q10 q18 q19)) 2) _ (@Tropic.Lin.rzNeg q10 q27 _ (@Tropic.Lin.radd q10 q27 q22 _ (@Tropic.spot_intro q10 q27 8 q22 37 rfl rfl) q12 _
     (@Tropic.spot_intro q10 q27 9 q12 37 rfl rfl) q23 _ (@Tropic.spot_intro q10 q27 10 q23 37 rfl rfl) rfl))
   have q35 := Tropic.Op.flipMul q10 q23 q30 q24 (Tropic.Op.divRow q10 q23 2)
   have q36 := Tropic.Lin.rscale q10 q27 q24 (Tropic.Pack.spot (Nat.pow 37 11)) (Tropic.spot_intro q10 q27 11 q24 37 rfl rfl) q23 (Tropic.Pack.spot (Nat.pow 37 10)) (Tropic.spot_intro q10 q27 10 q23 37 rfl rfl) 2 1
     (Tropic.Op.scaleMul q10 q30 q23 q24 2 1 q35 q29)
   have q37 := Tropic.Lin.rzPlus _ _ _ q36 _ (@Tropic.Lin.rzTimes q10 q27 _ (@Tropic.Lin.radd q10 q27 q25 _ (@Tropic.spot_intro q10 q27 12 q25 37 rfl rfl) q18 _ (@Tropic.spot_intro q10 q27 7 q18 37 rfl rfl) q24 _
     (Tropic.spot_intro q10 q27 11 q24 37 rfl rfl) (@Tropic.Op.subRow q10 q24 q18)) 2)
   have q38 := Tropic.Lin.radd q10 q27 q26 (Tropic.Pack.spot (Nat.pow 37 13)) (Tropic.spot_intro q10 q27 13 q26 37 rfl rfl) q21 (Tropic.Pack.spot (Nat.pow 37 3)) (Tropic.spot_intro q10 q27 3 q21 37 rfl rfl) q22 (Tropic.Pack.spot
     (Nat.pow 37 8)) (Tropic.spot_intro q10 q27 8 q22 37 rfl rfl) (Tropic.Op.subRow q10 q22 q21)
   have q39 := Tropic.Lin.rzNeg q10 q27 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 13)) (Tropic.Pack.spot (Nat.pow 37 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 8)))) q38
   have q40 := Tropic.Lin.radd q10 q27 q14 (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.spot_intro q10 q27 0 q14 37 rfl rfl) q13 (Tropic.Pack.spot (Nat.pow 37 4)) (Tropic.spot_intro q10 q27 4 q13 37 rfl rfl) q12 (Tropic.Pack.spot
     (Nat.pow 37 9)) (Tropic.spot_intro q10 q27 9 q12 37 rfl rfl) (Tropic.Op.subRow q10 q12 q13)
   have q41 := Tropic.Lin.rzNeg q10 q27 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.spot (Nat.pow 37 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 9)))) q40
   have q42 := Tropic.Lin.rzPlus _ _ _ q37 _ (Tropic.Lin.rzPlus _ _ _ q39 _ q41)
   have q43 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q33 _ q34) _ q42
   let q50 := Scale.R.val q8
   have q57 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v G) q11 q25) (@Iff.refl _) t
   have q58 := Tropic.checked q10 q27 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2)))))) 37 rfl rfl
   have q65 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v G) q11 q26) (@Iff.refl _) (ha q6)
   have q75 := fun (q1 : ¬q5 = q8) => have q47 := (fun (q45 : Tropic.Good q10 false false q20) => q1 (@Iff.mpr _ _ (@RTrop.eq G q5 q8) (@Iff.mpr _ _ (@Tropic.Op.eqSub q10 q18 q19) q45)) :); have q51 := (fun (q49 : q18 = q50) => q1
     (@Iff.mpr _ _ (@RTrop.eq G q5 q8) q49) :); have q52 := (Tropic.Op.impApp _ _ (@Scale.R.gap G q5 q8) (Iff.mpr (@Iff.refl _) q51) :); have q54 := (fun (q48 : ¬Tropic.Cmp q10 (Scale.v G) q11 q20) => @Iff.mp _ (¬¬Grow (Scale.v G) 1
     (q18 - q50)) (@Iff.refl _) q52 (@Iff.mpr _ _ (@Iff.refl _) q48) :); have q55 := (Tropic.Mag.weak q10 q27 (Scale.v G) (Scale.v G) q11 (Tropic.Pack.spot (Nat.pow 37 1)) (Tropic.spot_intro q10 q27 1 q11 37 rfl rfl) q20 (Tropic.Pack.spot
     (Nat.pow 37 2)) (Tropic.spot_intro q10 q27 2 q20 37 rfl rfl) (Classical.byContradiction q54) (Tropic.Step.cmp_z _ _ _ _ q15) (Tropic.Mag.rootMark q10 (Scale.v G)) :); have q60 := (fun (q44 : Tropic.Cmp q10 q17 q20 q25) =>
     have q56 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q27 2 q20 37 rfl rfl) _ _ (Tropic.spot_intro q10 q27 12 q25 37 rfl rfl) q44 q47 (Tropic.Mag.twoMark q10 (Scale.v G)) :); have q59 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q10 q27 12 q25 37 rfl rfl) _ _ (Tropic.spot_intro q10 q27 1 q11 37 rfl rfl) q57 (Tropic.Step.cmp_link _ _ _ _ q44 q47) _ (Tropic.Mag.plus _ _ _ _ q55 _ q56) q58 :); (Tropic.Mag.finish _ _ q59 :) :);
     have q61 := (Tropic.Lin.ofSmall q10 q27 false q20 true q25 (Tropic.Pack.spot (Nat.pow 37 12)) (Tropic.spot_intro q10 q27 12 q25 37 rfl rfl) q60 :); have q62 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 37 12))) q61 2 :); have q63 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q20 _ q43) _ q62 :); have q67 := (fun (q64 : Tropic.Cmp q10 q17 q20 q26) => have q66 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q10 q27 13 q26 37 rfl rfl) _ _ (Tropic.spot_intro q10 q27 1 q11 37 rfl rfl) q65 (Tropic.Step.cmp_link _ _ _ _ q64 q47) _ (@Tropic.Mag.plus q10 q27 _ _ q55 _ (@Tropic.Mag.weak q10 q27 _ q17 q20 _
     (Tropic.spot_intro q10 q27 2 q20 37 rfl rfl) q26 _ (Tropic.spot_intro q10 q27 13 q26 37 rfl rfl) q64 q47 (Tropic.Mag.twoMark q10 (Scale.v G)))) (@Tropic.checked q10 q27 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ q66 :) :);
     have q68 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q10 q27 13 q26 37 rfl rfl) q67 :); have q72 := (fun (q16 : ¬Tropic.Cmp q10 q17 q20 q14) => have q69 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q10 q27 0 q14 37 rfl rfl) q16 :); have q70 := (Tropic.Lin.plus q10 q27 false q20 (Tropic.Pack.spot (Nat.pow 37 13)) q68 (Tropic.Pack.spot (Nat.pow 37 0)) q69 :); (Tropic.Lin.finish q10 q27 false q20 false
     (Tropic.Pack.spot (Nat.pow 37 2)) (@Tropic.spot_intro q10 _ 2 q20 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 37 3)) (Tropic.Pack.spot (Nat.pow 37 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 6)) 2) (Tropic.Pack.swap (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 37 5)) 1))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 2)) (Tropic.Pack.spot (Nat.pow 37 6))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 37 7)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 8)) (Tropic.Pack.spot (Nat.pow 37 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 10))))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 11)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 10)) 1))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 37 12)) (Tropic.Pack.spot (Nat.pow 37 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 11)))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 13))
     (Tropic.Pack.spot (Nat.pow 37 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 8))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.spot (Nat.pow 37 4))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 37 9)))))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 12))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 13)) (Tropic.Pack.spot (Nat.pow 37 0))))
     (Tropic.Lin.plus _ _ _ _ _ q63 _ q70) 1 (@Tropic.checked q10 q27 _ 37 rfl rfl) q47 :) :); have q73 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q72) q47 :); have q74 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro _ _ 0 _ 37 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 37 rfl rfl) q15 q73 _ (@Tropic.Mag.plus q10 q27 _ _ q55 _ (@Tropic.Mag.weak q10 q27 _ q17 q20 _ (Tropic.spot_intro q10 q27 2 q20 37 rfl rfl) q14 _
     (Tropic.spot_intro q10 q27 0 q14 37 rfl rfl) (Classical.byContradiction q72) q47 (Tropic.Mag.twoMark q10 (Scale.v G)))) (@Tropic.checked q10 q27 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ q74 :)
   exact Classical.byContradiction q75)

end OAI.NumberTheory.EllipticRank.SAM
