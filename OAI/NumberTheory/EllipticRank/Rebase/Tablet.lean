-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Rebase.Slit
public import OAI.NumberTheory.EllipticRank.Rebase.Glaze

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096

open HX.Obj
variable {G : Scale} {κ : Sig G} {C : HX G κ} {o : Obs G}
variable {X Y Z X' Y' Z' : C.Obj}
variable {r : Trace X X'} {s : Trace Y Y'} {t : Trace Z Z'}
variable {L U : X.Sub} {K V : Y.Sub}
variable {f : X ⟶ₕ Y} {f' : X' ⟶ₕ Y'}

section
open Classical

/-- Pair the chosen sector quotient with its descent relation. -/
def tablet (h : L ≤ U) : Σ Y, Trace X Y :=
  let s : X.Sector := ⟨L,U,h⟩
  ⟨s.obj,stone s⟩

def emptyTablet (X : C.Obj) : Σ Y, Trace X Y :=
  ⟨(⊥ : X.Sub).obj,⊥⟩

theorem legal_tablet : Legal (@tablet G κ C) := by unfold tablet; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_sigma_mk (Plot.app (Plot.app
                                                     (Sector.legal_obj J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
                                                     (plot_id J_3)))))) (Plot.app (Plot.app (Plot.app (Plot.app (Sector.legal_mk J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app
                                                     (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
                                                     (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) (plot_proof fun i => x_3 i))) (Plot.app
  (Plot.app (legal_stone J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.app (Plot.app (Plot.app
  (Sector.legal_mk J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3)
  (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) (plot_proof fun i => x_3 i)))
theorem legal_emptyTablet : Legal (@emptyTablet G κ C) := by unfold emptyTablet; exact fun I => plot_fun fun J r x a => plot_sigma_mk (Plot.app (Plot.app (Sub.legal_obj J) ‹Plot x›) (Plot.app (Sub.legal_bot J) ‹Plot x›)) (Plot.app
  (Sub.legal_bot J) (Plot.app (Plot.app (legal_prod J) ‹Plot x›) (Plot.app (Plot.app (Sub.legal_obj J) ‹Plot x›) (Plot.app (Sub.legal_bot J) ‹Plot x›))))

theorem tablet_frames (h : L ≤ U) : Frames (tablet h).2 L U :=
  stone_frames (X := X) ⟨L,U,h⟩
theorem dim_empty : (emptyTablet X).1.dim = 0 :=
  Sub.dim_bot

end

def Params.Wraps (z : Params) (s t p) := ∃ k, z.Pairing s t p k

theorem Params.legal_wraps (z : Params) : Legal z.Wraps := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → Slot), Plot x → ∀ (x_1 : NSA.Obj.El ↑I → Slot), Plot x_1 → ∀ (x_2 : NSA.Obj.El ↑I → HPrime), Plot x_2 → Plot fun i => Wraps z (x i) (x_1 i) (x_2 i) from fun I => plot_fun fun J r x a =>
    plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => h J_2 (fun j => x (ieval r (ieval r_1 j))) (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) (fun j => x_1 (ieval r_1 j)) (Plot.reindex ‹Plot x_1› r_1) x_2 ‹Plot x_2›
  refine fun I s hs t ht p hp => (?_ : Plot fun i => Wraps z (s i) (t i) (p i))
  obtain ⟨_,rfl⟩ := hs.internal
  obtain ⟨_,rfl⟩ := ht.internal
  obtain ⟨_,rfl⟩ := hp.internal
  apply (plot_prop _).mpr
  unfold IsPredicate
  (suffices q0 : ∀ (capture : Type 3), ∀ (x16 : capture → Stamp), ∀ (x17 : ℝ), ∀ (x18 : capture → Stamp), ∀ (x19 : Finset Nat.Primes), ∀ (x20 : capture → Nat.Primes), @Exists (capture → Prop) (fun (q : capture → Prop) =>
     ∀ (a : capture), @Iff (@Exists ℕ (fun (k : ℕ) => @And ((x16 a).b ≤ x17 ∧ (x16 a).a⁻¹ ≤ x17 ∧ (x16 a).t ≤ x17) (@And ((x18 a).b ≤ x17 ∧ (x18 a).a⁻¹ ≤ x17 ∧ (x18 a).t ≤ x17) (@And (x20 a ∈ x19) (@And (@LT.lt ℕ _ (@OfNat.ofNat ℕ
     (nat_lit 0) Zero.toOfNat0) k) ((x18 a).a = Nat.cast (x20 a).val ^ k * (x16 a).a ∧ (x18 a).b = Nat.cast (x20 a).val ^ k * (x16 a).b)))))) (q a)) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3
      let q5 := fixed Stamp
      let q11 := Arr I.obj q5
      let q14 := fixed ℝ
      let q15 := slotCap z
      have q125 := @instMulHy._proof_1 ℝ Real.instMul
      have q154 := fun (q1 : ShelfModel.Stage) => have q152 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 I.obj q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I.obj _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _ (fun i => Stamp) q4 (@Transfer.tr_std q1 Type Stamp) :); have q7 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :); have q151 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → q2 (q8.run i) → Stamp) (q10 : Rep q8.stage qi1 q9) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
        (Type 3)) _ I.obj _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _ (fun i => Stamp) q16
        (@Transfer.tr_std q8.stage Type Stamp) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q17 :); have q149 := (fun (q12 : ShelfModel.Sample → ℝ) (q13 : Rep q8.stage q15 q12) => have q148 := (fun
        (q19 : Reidx q8.stage) (q20 : (i : ShelfModel.Sample) → q2 (q8.run (q19.run i)) → Stamp) (q21 : Rep q19.stage qi2 q20) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I.obj _ (fun i =>
        q2 (q8.run (q19.run i))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx q3 q8) q19) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ hPrimes _ (fun i => Nat.Primes) q24
        (@Transfer.tr_std q19.stage Type Nat.Primes) :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q25 :); have q146 := (fun (q22 : ShelfModel.Sample → Finset Nat.Primes) (q23 : Rep q19.stage z.primes q22) =>
        have q144 := (fun (q27 : Reidx q19.stage) (q28 : (i : ShelfModel.Sample) → q2 (q8.run (q19.run (q27.run i))) → Nat.Primes) (q29 : Rep q27.stage qi3 q28) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
        (GermKit.U.standard (Type 3)) _ I.obj _ (fun i => q2 (q8.run (q19.run (q27.run i)))) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q19) q27) :); have q31 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q30 (@Transfer.tr_std q27.stage Type Prop) :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q31 :); have q138 := (fun (q33 : NSA.Obj.El
        (IPred I.obj)) (q34 : Reidx q27.stage) (q35 : (i : ShelfModel.Sample) → q2 (q8.run (q19.run (q27.run (q34.run i)))) → Prop) (q36 : Rep q34.stage q33 q35) => have q37 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q8) q19) q27) q34 :); have q58 := (Rep.reidx (Rep.reidx (Rep.reidx q13 q19) q27) q34 :);
        have q136 : (∀ (q38 : NSA.Obj.El I.obj) (q39 : Reidx q34.stage) (q40 : (i : ShelfModel.Sample) → q2 (q8.run (q19.run (q27.run (q34.run (q39.run i)))))), Rep q39.stage (α := fun (i : ShelfModel.Sample) => q2 (q8.run (q19.run (q27.run
          (q34.run (q39.run i)))))) q38 q40 → Transfer.Tr q39.stage (Wraps z (ieval qi1 q38) (ieval qi2 q38) (ieval qi3 q38) ↔ q38 ∈ q33) fun (i : ShelfModel.Sample) => (∃ (y : ℕ), ((q9 (q19.run (q27.run (q34.run (q39.run i))))
          (q40 i)).b ≤ q12 (q19.run (q27.run (q34.run (q39.run i)))) ∧ (q9 (q19.run (q27.run (q34.run (q39.run i)))) (q40 i)).a⁻¹ ≤ q12 (q19.run (q27.run (q34.run (q39.run i)))) ∧ (q9 (q19.run (q27.run (q34.run (q39.run i))))
          (q40 i)).t ≤ q12 (q19.run (q27.run (q34.run (q39.run i))))) ∧ ((q20 (q27.run (q34.run (q39.run i))) (q40 i)).b ≤ q12 (q19.run (q27.run (q34.run (q39.run i)))) ∧ (q20 (q27.run (q34.run (q39.run i))) (q40 i)).a⁻¹ ≤ q12 (q19.run
          (q27.run (q34.run (q39.run i)))) ∧ (q20 (q27.run (q34.run (q39.run i))) (q40 i)).t ≤ q12 (q19.run (q27.run (q34.run (q39.run i))))) ∧ q28 (q34.run (q39.run i)) (q40 i) ∈ q22 (q27.run (q34.run (q39.run i))) ∧ OfNat.ofNat
          (nat_lit 0) < y ∧ (q20 (q27.run (q34.run (q39.run i))) (q40 i)).a = HPow.hPow (α := ℝ) (Nat.cast ((q28 (q34.run (q39.run i)) (q40 i)).val (p := fun (p : ℕ) => Nat.Prime p))) y * (q9 (q19.run (q27.run (q34.run (q39.run i))))
          (q40 i)).a ∧ (q20 (q27.run (q34.run (q39.run i))) (q40 i)).b = HPow.hPow (α := ℝ) (Nat.cast ((q28 (q34.run (q39.run i)) (q40 i)).val (p := fun (p : ℕ) => Nat.Prime p))) y * (q9 (q19.run (q27.run (q34.run (q39.run i))))
          (q40 i)).b) ↔ Sigma.snd (β := fun (ρ : Unit) => Prop) (Sigma.mk (β := fun (ρ : Unit) => Prop) () (q35 (q39.run i) (q40 i)))) := (fun (q38 : NSA.Obj.El I.obj) (q39 : Reidx q34.stage) (q40 : (i : ShelfModel.Sample) → q2 (q8.run
        (q19.run (q27.run (q34.run (q39.run i)))))) (q41 : Rep q39.stage q38 q40) => let q46 := (ieval qi1 q38 :); have q49 := (Rep.reidx (@Rep.reidx _ q11 _ qi1 _ (@Rep.reidx _ q11 _ qi1 _
        (@Rep.reidx _ q11 _ qi1 q9 q10 q19) q27) q34) q39 :); let q61 := (Slot.a q46 :); let q73 := (ieval qi2 q38 :); have q97 := (Rep.reidx (Rep.reidx (Rep.reidx q23 q27) q34) q39 :); let q104 := (ieval qi3 q38 :);
        have q112 := (@hnatCast._proof_1 ℝ Real.instNatCast (HPrime.nat q104) :); have q126 : (∀ (q42 : NSA.Obj.El (fixed ℕ)) (q43 : Reidx q39.stage) (q44 : ShelfModel.Sample → ℕ), Rep q43.stage (α := fun (i : ShelfModel.Sample) =>
                                                                                    ℕ) q42 q44 → Transfer.Tr q43.stage (Live z q46 ∧ Live z q73 ∧ Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset (ρ.snd (β := fun
                                                                                    (x : PUnit.{1}) => Type))) × ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))).snd (β := fun
                                                                                    (x : PUnit.{1}) => Type)) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) × ρ.fst (β := fun
                                                                                    (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))).snd (β := fun (x : PUnit.{1}) => Type)) => ρ.snd (β := fun
                                                                                    (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd
                                                                                    (β := fun (x : PUnit.{1}) => Type))).snd (β := fun (x : PUnit.{1}) => Type)) ∈ ρ.fst (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset (ρ.snd (β := fun
                                                                                    (x : PUnit.{1}) => Type))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))).snd (β := fun
                                                                                    (x : PUnit.{1}) => Type)).snd (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type)))) (Transfer.Prog.push
                                                                                    ((ρ : (_ : PUnit.{1}) × Type) × Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) (fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset (ρ.snd (β := fun
                                                                                    (x : PUnit.{1}) => Type))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))).snd (β := fun
                                                                                    (x : PUnit.{1}) => Type)) hPrimes (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun
                                                                                    (x : PUnit.{1}) => Type))) (HFinset hPrimes) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type)
                                                                                    (GermKit.U.standard Type) Transfer.Prog.empty hPrimes) z.primes) q104) ∧ Transfer.Prog.readProp ((_ : (_ : Unit) × ℕ) × ℕ) (fun
                                                                                    (ρ : (_ : (_ : Unit) × ℕ) × ℕ) => ρ.fst (β := fun (ρ : (_ : Unit) × ℕ) => ℕ).snd (β := fun (ρ : Unit) => ℕ) < ρ.snd (β := fun (ρ : (_ : Unit) × ℕ) => ℕ))
                                                                                    (Transfer.Prog.push ((_ : Unit) × ℕ) (fun (ρ : (_ : Unit) × ℕ) => ℕ) (fixed ℕ) (Transfer.Prog.push Unit (fun (ρ : Unit) => ℕ) (fixed ℕ) Transfer.Prog.empty
                                                                                    (OfNat.ofNat (nat_lit 0))) q42) ∧ Slot.a q73 = Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ℝ) (fun
                                                                                    (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => HMul.hMul (α := ℝ) ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) q14
                                                                                    (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℝ) q14 Transfer.Prog.empty (HPrime.num q104 ^ q42)) q61) q14 (q125
                                                                                    (HPrime.num q104 ^ q42) q61) ∧ Slot.b q73 = Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ℝ) (fun
                                                                                    (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => HMul.hMul (α := ℝ) ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) q14
                                                                                    (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℝ) q14 Transfer.Prog.empty (HPrime.num q104 ^ q42)) (Slot.b q46)) q14 (q125 (HPrime.num q104 ^ q42)
                                                                                    (Slot.b q46))) fun (i : ShelfModel.Sample) => (LE.le (α := ℝ) (Sigma.snd (β := fun (ρ : Unit) => ℝ) (Sigma.fst (β := fun (ρ : (_ : Unit) × ℝ) => ℝ)
                                                                                    (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (q9 (q19.run (q27.run (q34.run (q39.run (q43.run i))))) (q40
                                                                                    (q43.run i))).b) (q12 (q19.run (q27.run (q34.run (q39.run (q43.run i)))))))) : ℝ) (Sigma.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun
                                                                                    (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (q9 (q19.run (q27.run (q34.run (q39.run (q43.run i))))) (q40 (q43.run i))).b) (q12
                                                                                    (q19.run (q27.run (q34.run (q39.run (q43.run i))))))) : ℝ) ∧ LE.le (α := ℝ) (Sigma.snd (β := fun (ρ : Unit) => ℝ) (Sigma.fst (β := fun
                                                                                    (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (q9 (q19.run (q27.run (q34.run (q39.run
                                                                                    (q43.run i))))) (q40 (q43.run i))).a⁻¹) (q12 (q19.run (q27.run (q34.run (q39.run (q43.run i)))))))) : ℝ) (Sigma.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ)
                                                                                    (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (q9 (q19.run (q27.run (q34.run (q39.run (q43.run i))))) (q40
                                                                                    (q43.run i))).a⁻¹) (q12 (q19.run (q27.run (q34.run (q39.run (q43.run i))))))) : ℝ) ∧ LE.le (α := ℝ) (Sigma.snd (β := fun (ρ : Unit) => ℝ) (Sigma.fst
                                                                                    (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (q9 (q19.run (q27.run (q34.run
                                                                                    (q39.run (q43.run i))))) (q40 (q43.run i))).t) (q12 (q19.run (q27.run (q34.run (q39.run (q43.run i)))))))) : ℝ) (Sigma.snd (β := fun (ρ : (_ : Unit) × ℝ) =>
                                                                                    ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (q9 (q19.run (q27.run (q34.run (q39.run (q43.run i))))) (q40
                                                                                    (q43.run i))).t) (q12 (q19.run (q27.run (q34.run (q39.run (q43.run i))))))) : ℝ)) ∧ (LE.le (α := ℝ) (Sigma.snd (β := fun (ρ : Unit) => ℝ) (Sigma.fst
                                                                                    (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (q20 (q27.run (q34.run (q39.run
                                                                                    (q43.run i)))) (q40 (q43.run i))).b) (q12 (q19.run (q27.run (q34.run (q39.run (q43.run i)))))))) : ℝ) (Sigma.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ)
                                                                                    (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (q20 (q27.run (q34.run (q39.run (q43.run i)))) (q40 (q43.run i))).b)
                                                                                    (q12 (q19.run (q27.run (q34.run (q39.run (q43.run i))))))) : ℝ) ∧ LE.le (α := ℝ) (Sigma.snd (β := fun (ρ : Unit) => ℝ) (Sigma.fst (β := fun
                                                                                    (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (q20 (q27.run (q34.run (q39.run
                                                                                    (q43.run i)))) (q40 (q43.run i))).a⁻¹) (q12 (q19.run (q27.run (q34.run (q39.run (q43.run i)))))))) : ℝ) (Sigma.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ)
                                                                                    (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (q20 (q27.run (q34.run (q39.run (q43.run i)))) (q40
                                                                                    (q43.run i))).a⁻¹) (q12 (q19.run (q27.run (q34.run (q39.run (q43.run i))))))) : ℝ) ∧ LE.le (α := ℝ) (Sigma.snd (β := fun (ρ : Unit) => ℝ) (Sigma.fst
                                                                                    (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (q20 (q27.run (q34.run (q39.run
                                                                                    (q43.run i)))) (q40 (q43.run i))).t) (q12 (q19.run (q27.run (q34.run (q39.run (q43.run i)))))))) : ℝ) (Sigma.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ)
                                                                                    (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (q20 (q27.run (q34.run (q39.run (q43.run i)))) (q40 (q43.run i))).t)
                                                                                    (q12 (q19.run (q27.run (q34.run (q39.run (q43.run i))))))) : ℝ)) ∧ Membership.mem (α := Sigma.snd (β := fun (x : PUnit.{1}) => Type) (Sigma.fst (β := fun
                                                                                    (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) (Sigma.fst (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset (ρ.snd
                                                                                    (β := fun (x : PUnit.{1}) => Type))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))).snd (β := fun
                                                                                    (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) => ρ.fst (β := fun
                                                                                    (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun
                                                                                    (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit Nat.Primes) (q22
                                                                                    (q27.run (q34.run (q39.run (q43.run i)))))) (q28 (q34.run (q39.run (q43.run i))) (q40 (q43.run i))))))) (γ := Finset (Sigma.snd (β := fun (x : PUnit.{1}) =>
                                                                                    Type) (Sigma.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) (Sigma.fst (β := fun
                                                                                    (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd
                                                                                    (β := fun (x : PUnit.{1}) => Type))).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset (ρ.snd (β := fun
                                                                                    (x : PUnit.{1}) => Type))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))).snd (β := fun
                                                                                    (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) (Sigma.mk (β := fun
                                                                                    (x : PUnit.{1}) => Type) PUnit.unit Nat.Primes) (q22 (q27.run (q34.run (q39.run (q43.run i)))))) (q28 (q34.run (q39.run (q43.run i))) (q40
                                                                                    (q43.run i)))))))) (Sigma.snd (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) (Sigma.fst (β := fun
                                                                                    (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd
                                                                                    (β := fun (x : PUnit.{1}) => Type))).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset (ρ.snd (β := fun
                                                                                    (x : PUnit.{1}) => Type))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))).snd (β := fun
                                                                                    (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) (Sigma.mk (β := fun
                                                                                    (x : PUnit.{1}) => Type) PUnit.unit Nat.Primes) (q22 (q27.run (q34.run (q39.run (q43.run i)))))) (q28 (q34.run (q39.run (q43.run i))) (q40
                                                                                    (q43.run i))))) : Finset (Sigma.snd (β := fun (x : PUnit.{1}) => Type) (Sigma.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun
                                                                                    (x : PUnit.{1}) => Type))) (Sigma.fst (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) => ρ.fst (β := fun
                                                                                    (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun
                                                                                    (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd
                                                                                    (β := fun (x : PUnit.{1}) => Type))).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun
                                                                                    (x : PUnit.{1}) => Type))) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit Nat.Primes) (q22 (q27.run (q34.run (q39.run (q43.run i)))))) (q28
                                                                                    (q34.run (q39.run (q43.run i))) (q40 (q43.run i)))))))) (Sigma.snd (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset (ρ.snd (β := fun (x : PUnit.{1}) =>
                                                                                    Type))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))).snd (β := fun (x : PUnit.{1}) => Type))
                                                                                    (Sigma.mk (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) => ρ.fst (β := fun
                                                                                    (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun
                                                                                    (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit Nat.Primes) (q22
                                                                                    (q27.run (q34.run (q39.run (q43.run i)))))) (q28 (q34.run (q39.run (q43.run i))) (q40 (q43.run i)))) : Sigma.snd (β := fun (x : PUnit.{1}) => Type)
                                                                                    (Sigma.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) (Sigma.fst (β := fun
                                                                                    (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd
                                                                                    (β := fun (x : PUnit.{1}) => Type))).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset (ρ.snd (β := fun
                                                                                    (x : PUnit.{1}) => Type))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))).snd (β := fun
                                                                                    (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) (Sigma.mk (β := fun
                                                                                    (x : PUnit.{1}) => Type) PUnit.unit Nat.Primes) (q22 (q27.run (q34.run (q39.run (q43.run i)))))) (q28 (q34.run (q39.run (q43.run i))) (q40
                                                                                    (q43.run i))))))) ∧ LT.lt (α := ℕ) (Sigma.snd (β := fun (ρ : Unit) => ℕ) (Sigma.fst (β := fun (ρ : (_ : Unit) × ℕ) => ℕ) (Sigma.mk (β := fun
                                                                                    (ρ : (_ : Unit) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : Unit) => ℕ) () (OfNat.ofNat (nat_lit 0))) (q44 i))) : ℕ) (Sigma.snd (β := fun (ρ : (_ : Unit) × ℕ) => ℕ)
                                                                                    (Sigma.mk (β := fun (ρ : (_ : Unit) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : Unit) => ℕ) () (OfNat.ofNat (nat_lit 0))) (q44 i)) : ℕ) ∧ Band.a (Sigma.mk (β := fun
                                                                                    (ρ : Unit) => Band) () (q20 (q27.run (q34.run (q39.run (q43.run i)))) (q40 (q43.run i))).toBand).2 = HMul.hMul (α := ℝ) (Sigma.mk (β := fun
                                                                                    (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (HPow.hPow (α := ℝ) (Nat.cast ((q28 (q34.run (q39.run (q43.run i))) (q40
                                                                                    (q43.run i))).val (p := fun (p : ℕ) => Nat.Prime p))) (q44 i))) (q9 (q19.run (q27.run (q34.run (q39.run (q43.run i))))) (q40 (q43.run i))).a).1.2 (Sigma.mk
                                                                                    (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (HPow.hPow (α := ℝ) (Nat.cast ((q28 (q34.run (q39.run (q43.run i))) (q40
                                                                                    (q43.run i))).val (p := fun (p : ℕ) => Nat.Prime p))) (q44 i))) (q9 (q19.run (q27.run (q34.run (q39.run (q43.run i))))) (q40 (q43.run i))).a).2 ∧ Band.b
                                                                                    (Sigma.mk (β := fun (ρ : Unit) => Band) () (q20 (q27.run (q34.run (q39.run (q43.run i)))) (q40 (q43.run i))).toBand).2 = HMul.hMul (α := ℝ) (Sigma.mk
                                                                                    (β := fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (HPow.hPow (α := ℝ) (Nat.cast ((q28 (q34.run (q39.run (q43.run i))) (q40
                                                                                    (q43.run i))).val (p := fun (p : ℕ) => Nat.Prime p))) (q44 i))) (Band.b (Sigma.mk (β := fun (ρ : Unit) => Band) () (q9 (q19.run (q27.run (q34.run (q39.run
                                                                                    (q43.run i))))) (q40 (q43.run i))).toBand).2)).1.2 (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (HPow.hPow
                                                                                    (α := ℝ) (Nat.cast ((q28 (q34.run (q39.run (q43.run i))) (q40 (q43.run i))).val (p := fun (p : ℕ) => Nat.Prime p))) (q44 i))) (Band.b (Sigma.mk (β := fun
                                                                                    (ρ : Unit) => Band) () (q9 (q19.run (q27.run (q34.run (q39.run (q43.run i))))) (q40 (q43.run i))).toBand).2)).2 :) := (fun (q42 : NSA.Obj.El (fixed ℕ))
        (q43 : Reidx q39.stage) (q44 : ShelfModel.Sample → ℕ) (q45 : Rep q43.stage q42 q44) => have q47 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I.obj _ (fun i => q2 (q8.run (q19.run (q27.run
        (q34.run (q39.run (q43.run i))))))) (@Transfer.Prog.models_empty q43.stage) (@Rep.reidx _ _ _ I.obj _ (@Rep.reidx _ _ _ I.obj _ q37 q39) q43) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q5 _ (fun i => Stamp) q47 (@Transfer.tr_std q43.stage Type Stamp) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ qi1 _ (fun i => q9 (q19.run (q27.run (q34.run (q39.run
        (q43.run i)))))) q48 (Rep.reidx q49 q43) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I.obj _ q38 _ (fun i => q40 (q43.run i)) q50 (@Rep.reidx _ _ _ q38 q40 q41 q43) :);
        have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I.obj q5 qi1 q38) _ q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Stamp) q5 _ q46 _ (fun i => q9 (q19.run (q27.run (q34.run (q39.run (q43.run i))))) (q40
        (q43.run i))) (@Transfer.Prog.models_empty q43.stage) q52 :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 q46) _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (Slot.I q46) _
        (fun i => (q9 (q19.run (q27.run (q34.run (q39.run (q43.run i))))) (q40 (q43.run i))).toBand) (@Transfer.Prog.models_empty q43.stage) q54 :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.b._proof_1 (Slot.I q46)) _ q55 :);
        have q57 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ (Slot.b q46) _ (fun i => (q9 (q19.run (q27.run (q34.run (q39.run (q43.run i))))) (q40 (q43.run i))).b) (@Transfer.Prog.models_empty q43.stage) q56 :);
        have q59 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ q15 _ (fun i => q12 (q19.run (q27.run (q34.run (q39.run (q43.run i)))))) q57 (Rep.reidx (Rep.reidx q58 q39) q43) :); have q60 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q59 :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.a._proof_1 (Slot.I q46)) _ q55 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ q61 _ (fun i => (q9 (q19.run (q27.run (q34.run (q39.run
        (q43.run i))))) (q40 (q43.run i))).a) (@Transfer.Prog.models_empty q43.stage) q62 :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (@instInvHy._proof_1 ℝ Real.instInv q61) _ q63 :); have q65 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q14 _ (q61⁻¹) _ (fun i => (q9 (q19.run (q27.run (q34.run (q39.run (q43.run i))))) (q40 (q43.run i))).a⁻¹) (@Transfer.Prog.models_empty q43.stage) q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ q15 _
        (fun i => q12 (q19.run (q27.run (q34.run (q39.run (q43.run i)))))) q65 (Rep.reidx (Rep.reidx q58 q39) q43) :); have q67 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q66 :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _
        (Slot.t._proof_1 q46) _ q53 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ (Slot.t q46) _ (fun i => (q9 (q19.run (q27.run (q34.run (q39.run (q43.run i))))) (q40 (q43.run i))).t)
        (@Transfer.Prog.models_empty q43.stage) q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ q15 _ (fun i => q12 (q19.run (q27.run (q34.run (q39.run (q43.run i)))))) q69 (Rep.reidx (Rep.reidx q58 q39) q43) :);
        have q71 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q70 :); have q72 := (Transfer.tr_and _ _ _ _ q60 (Transfer.tr_and _ _ _ _ q67 q71) :); have q74 := (Rep.reidx (@Rep.reidx _ q11 _ qi2 _ (@Rep.reidx _ q11 _ qi2 _
        (@Rep.reidx _ q11 _ qi2 q20 q21 q27) q34) q39) q43 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ qi2 _ (fun i => q20 (q27.run (q34.run (q39.run (q43.run i))))) q48 q74 :);
        have q76 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I.obj _ q38 _ (fun i => q40 (q43.run i)) q75 (@Rep.reidx _ _ _ q38 q40 q41 q43) :); have q77 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 I.obj q5 qi2 q38) _ q76 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Stamp) q5 _ q73 _ (fun i => q20 (q27.run (q34.run (q39.run (q43.run i)))) (q40 (q43.run i)))
        (@Transfer.Prog.models_empty q43.stage) q77 :); have q79 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 q73) _ q78 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (Slot.I q73) _ (fun i => (q20
        (q27.run (q34.run (q39.run (q43.run i)))) (q40 (q43.run i))).toBand) (@Transfer.Prog.models_empty q43.stage) q79 :); have q81 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.b._proof_1 (Slot.I q73)) _ q80 :);
        have q82 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ (Slot.b q73) _ (fun i => (q20 (q27.run (q34.run (q39.run (q43.run i)))) (q40 (q43.run i))).b) (@Transfer.Prog.models_empty q43.stage) q81 :);
        have q83 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ q15 _ (fun i => q12 (q19.run (q27.run (q34.run (q39.run (q43.run i)))))) q82 (Rep.reidx (Rep.reidx q58 q39) q43) :); have q84 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q83 :); have q85 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.a._proof_1 (Slot.I q73)) _ q80 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ (Slot.a q73) _ (fun i => (q20 (q27.run (q34.run (q39.run
        (q43.run i)))) (q40 (q43.run i))).a) (@Transfer.Prog.models_empty q43.stage) q85 :); have q87 := (Transfer.Prog.rep_read _ _ _ _ _ (@instInvHy._proof_1 ℝ Real.instInv (Slot.a q73)) _ q86 :); have q88 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q14 _ ((Slot.a q73)⁻¹) _ (fun i => (q20 (q27.run (q34.run (q39.run (q43.run i)))) (q40 (q43.run i))).a⁻¹) (@Transfer.Prog.models_empty q43.stage) q87 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ q15 _
        (fun i => q12 (q19.run (q27.run (q34.run (q39.run (q43.run i)))))) q88 (Rep.reidx (Rep.reidx q58 q39) q43) :); have q90 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q89 :); have q91 := (Transfer.Prog.rep_read _ _ _ _ _
        (Slot.t._proof_1 q73) _ q78 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ (Slot.t q73) _ (fun i => (q20 (q27.run (q34.run (q39.run (q43.run i)))) (q40 (q43.run i))).t)
        (@Transfer.Prog.models_empty q43.stage) q91 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ q15 _ (fun i => q12 (q19.run (q27.run (q34.run (q39.run (q43.run i)))))) q92 (Rep.reidx (Rep.reidx q58 q39) q43) :);
        have q94 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q93 :); have q95 := (Transfer.tr_and _ _ _ _ q84 (Transfer.tr_and _ _ _ _ q90 q94) :); have q96 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ hPrimes _ (fun i => Nat.Primes) (@Transfer.Prog.models_empty q43.stage) (@Transfer.tr_std q43.stage Type Nat.Primes) :); have q98 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2)
        (HFinset hPrimes) _ z.primes _ (fun i => q22 (q27.run (q34.run (q39.run (q43.run i))))) q96 (Rep.reidx q97 q43) :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ hPrimes _ (fun i =>
        Nat.Primes) q47 (@Transfer.tr_std q43.stage Type Nat.Primes) :); have q100 := (Rep.reidx (@Rep.reidx _ _ _ qi3 _ (@Rep.reidx _ _ _ qi3 q28 q29 q34) q39) q43 :); have q101 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2)
        (Arr I.obj hPrimes) _ qi3 _ (fun i => q28 (q34.run (q39.run (q43.run i)))) q99 q100 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I.obj _ q38 _ (fun i => q40 (q43.run i)) q101
        (@Rep.reidx _ _ _ q38 q40 q41 q43) :); have q103 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I.obj hPrimes qi3 q38) _ q102 :); have q105 := (@Transfer.Prog.models_push q43.stage ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2)
        (fun ρ => ρ.1.2) hPrimes (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset hPrimes) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty hPrimes) z.primes) q104
        (fun i => ⟨⟨PUnit.unit, Nat.Primes⟩, q22 (q27.run (q34.run (q39.run (q43.run i))))⟩) (fun i => q28 (q34.run (q39.run (q43.run i))) (q40 (q43.run i))) q98 q103 :); have q106 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.2 ∈ ρ.1.2) _ _ q105 :); have q107 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q43.stage) (@Transfer.tr_std q43.stage ℕ 0) :); have q108 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ q42 _ q44 q107 q45 :); have q109 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q108 :); let q110 := (HPrime.num q104 ^ q42 :); have q111 := (@instPowHy._proof_1 ℝ ℕ NPow.toPow
        (HPrime.num q104) q42 :); have q113 := (Transfer.Prog.rep_read _ _ _ _ _ (HPrime.nat._proof_1 q104) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q104 _ _ (@Transfer.Prog.models_empty q43.stage) q103) :);
        have q114 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HPrime.nat q104) _ (fun i => (q28 (q34.run (q39.run (q43.run i))) (q40 (q43.run i))).val) (@Transfer.Prog.models_empty q43.stage) q113 :);
        have q115 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ (HPrime.num q104) _ (fun i => Nat.cast (q28 (q34.run (q39.run (q43.run i))) (q40 (q43.run i))).val) (@Transfer.Prog.models_empty q43.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q112 _ q114) :); have q116 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q42 _ q44 q115 q45 :); have q117 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ q110 _ ((fun i => Nat.cast
        (q28 (q34.run (q39.run (q43.run i))) (q40 (q43.run i))).val ^ q44 i : (ShelfModel.Sample → ℝ)) :) (@Transfer.Prog.models_empty q43.stage) (Transfer.Prog.rep_read _ _ _ _ _ q111 _ q116) :); have q118 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q14 _ q61 _ (fun i => (q9 (q19.run (q27.run (q34.run (q39.run (q43.run i))))) (q40 (q43.run i))).a) q117 q62 :); have q119 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q110 q61) _ q118 :);
        have q120 := (@instMulHy._proof_1 ℝ Real.instMul q110 (Slot.b q46) :); have q121 := (Transfer.Prog.rep_read _ _ _ _ _ q120 _ (@Transfer.Prog.models_push _ _ _ q14 _ _ _ _ q117 q56) :); have q122 := (Transfer.tr_and _ _ _ _
        (Transfer.tr_eq _ _ (Slot.a q73) _ _ _ q85 q119) (Transfer.tr_eq _ _ (Slot.b q73) _ _ _ q81 q121) :); have q123 := (Transfer.tr_and _ _ _ _ q106 (Transfer.tr_and _ _ _ _ q109 q122) :); (Transfer.tr_and (Live z q46) _ _ _ q72
        (Transfer.tr_and (Live z q73) _ _ _ q95 q123) :) :); have q127 := (@Transfer.tr_ex q39.stage (fixed ℕ) (fun i => ℕ) (fun k => Pairing z q46 q73 q104 k) (fun i k => ((q9 (q19.run (q27.run (q34.run (q39.run i)))) (q40 i)).b ≤ q12
        (q19.run (q27.run (q34.run (q39.run i)))) ∧ (q9 (q19.run (q27.run (q34.run (q39.run i)))) (q40 i)).a⁻¹ ≤ q12 (q19.run (q27.run (q34.run (q39.run i)))) ∧ (q9 (q19.run (q27.run (q34.run (q39.run i)))) (q40 i)).t ≤ q12 (q19.run
        (q27.run (q34.run (q39.run i))))) ∧ ((q20 (q27.run (q34.run (q39.run i))) (q40 i)).b ≤ q12 (q19.run (q27.run (q34.run (q39.run i)))) ∧ (q20 (q27.run (q34.run (q39.run i))) (q40 i)).a⁻¹ ≤ q12 (q19.run (q27.run (q34.run
        (q39.run i)))) ∧ (q20 (q27.run (q34.run (q39.run i))) (q40 i)).t ≤ q12 (q19.run (q27.run (q34.run (q39.run i))))) ∧ q28 (q34.run (q39.run i)) (q40 i) ∈ q22 (q27.run (q34.run (q39.run i))) ∧ 0 < k ∧ (q20 (q27.run (q34.run
        (q39.run i))) (q40 i)).a = Nat.cast (q28 (q34.run (q39.run i)) (q40 i)).val ^ k * (q9 (q19.run (q27.run (q34.run (q39.run i)))) (q40 i)).a ∧ (q20 (q27.run (q34.run (q39.run i))) (q40 i)).b = Nat.cast (q28 (q34.run (q39.run i))
        (q40 i)).val ^ k * (q9 (q19.run (q27.run (q34.run (q39.run i)))) (q40 i)).b :) (@Transfer.tr_std q39.stage Type ℕ) q126 :); have q128 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I.obj _
        (fun i => q2 (q8.run (q19.run (q27.run (q34.run (q39.run i)))))) (@Transfer.Prog.models_empty q39.stage) (@Rep.reidx _ _ _ I.obj _ q37 q39) :); have q129 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
        (fixed Prop) _ (fun i => Prop) q128 (@Transfer.tr_std q39.stage Type Prop) :); have q130 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I.obj (fixed Prop)) _ q33 _ (fun i => q35 (q39.run i)) q129 (Rep.reidx q36 q39) :);
        have q131 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I.obj _ q38 _ q40 q130 q41 :); have q132 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I.obj (fixed Prop) q33 q38) _ q131 :);
        have q133 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval q33 q38) _ (fun i => q35 (q39.run i) (q40 i)) (@Transfer.Prog.models_empty q39.stage) q132 :); have q134 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.2) _ _ q133 :); (Transfer.tr_iff (Wraps z q46 q73 q104) (q38 ∈ q33) _ _ q127 q134 :) :); (@Transfer.tr_all q34.stage I.obj (fun i => q2 (q8.run (q19.run (q27.run (q34.run i))))) (fun a => Wraps z (ieval qi1 a) (ieval qi2 a)
        (ieval qi3 a) ↔ a ∈ q33) (fun i a => (∃ k, ((q9 (q19.run (q27.run (q34.run i))) a).b ≤ q12 (q19.run (q27.run (q34.run i))) ∧ (q9 (q19.run (q27.run (q34.run i))) a).a⁻¹ ≤ q12 (q19.run (q27.run (q34.run i))) ∧ (q9 (q19.run (q27.run
        (q34.run i))) a).t ≤ q12 (q19.run (q27.run (q34.run i)))) ∧ ((q20 (q27.run (q34.run i)) a).b ≤ q12 (q19.run (q27.run (q34.run i))) ∧ (q20 (q27.run (q34.run i)) a).a⁻¹ ≤ q12 (q19.run (q27.run (q34.run i))) ∧ (q20 (q27.run
        (q34.run i)) a).t ≤ q12 (q19.run (q27.run (q34.run i)))) ∧ q28 (q34.run i) a ∈ q22 (q27.run (q34.run i)) ∧ 0 < k ∧ (q20 (q27.run (q34.run i)) a).a = Nat.cast (q28 (q34.run i) a).val ^ k * (q9 (q19.run (q27.run
        (q34.run i))) a).a ∧ (q20 (q27.run (q34.run i)) a).b = Nat.cast (q28 (q34.run i) a).val ^ k * (q9 (q19.run (q27.run (q34.run i))) a).b) ↔ q35 i a :) q37 q136 :) :); have q139 := (Transfer.tr_ex (IPred I.obj) _ (fun q =>
        ∀ (a : NSA.Obj.El I.obj), Wraps z (ieval qi1 a) (ieval qi2 a) (ieval qi3 a) ↔ a ∈ q) ((fun i q => ∀ (a : q2 (q8.run (q19.run (q27.run i)))), (∃ k, ((q9 (q19.run (q27.run i)) a).b ≤ q12 (q19.run (q27.run i)) ∧ (q9 (q19.run
        (q27.run i)) a).a⁻¹ ≤ q12 (q19.run (q27.run i)) ∧ (q9 (q19.run (q27.run i)) a).t ≤ q12 (q19.run (q27.run i))) ∧ ((q20 (q27.run i) a).b ≤ q12 (q19.run (q27.run i)) ∧ (q20 (q27.run i) a).a⁻¹ ≤ q12 (q19.run (q27.run i)) ∧ (q20
        (q27.run i) a).t ≤ q12 (q19.run (q27.run i))) ∧ q28 i a ∈ q22 (q27.run i) ∧ 0 < k ∧ (q20 (q27.run i) a).a = Nat.cast (q28 i a).val ^ k * (q9 (q19.run (q27.run i)) a).a ∧ (q20 (q27.run i) a).b = Nat.cast (q28 i a).val ^ k * (q9
        (q19.run (q27.run i)) a).b) ↔ q a : ((i : ShelfModel.Sample) → (q2 (q8.run (q19.run (q27.run i))) → Prop) → Prop)) :) q32 q138 :); have q142 := (fun (q140 : ShelfModel.Sample) => q0 (q2 (q8.run (q19.run (q27.run q140)))) (q9
        (q19.run (q27.run q140))) (q12 (q19.run (q27.run q140))) (q20 (q27.run q140)) (q22 (q27.run q140)) (q28 q140) :); (Transfer.doneBase q27.stage _ (Transfer.finish _ _ q139 q142) :) :); (Transfer.discharge _ _
        (Arr I.obj hPrimes) _ _ q26 q144 :) :); (Transfer.dischargeFixed _ _ (HFinset hPrimes) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _)
        (@Transfer.tr_std _ Type _))) q146 :) :); (Transfer.discharge _ _ q11 _ _ q18 q148 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8.stage Type ℝ) q149 :) :); (Transfer.discharge _ _ q11 _ _ q7 q151 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q152 :)
      exact Transfer.doneClose _ _ q154); rename_i qc2 qc1 qc0; clear qc2 hs qc1 ht qc0 hp; intro capture _ capture _ capture _); exact ⟨_,fun _ => Iff.rfl⟩

open HX.Obj
namespace Span
attribute [local implicit_reducible] sheets
set_option linter.unusedSectionVars false
variable {z : Plates true} [Rooted z] (b : Span z)

open Classical

/-- Single-bar slot rule. If live with selected prime, sector quotient for
all modes. If not live, take the rebased middle section here instead. -/
def yTab (s p m) : Σ W, Trace (z.Y s p m) W :=
  if z.Live s then
    if z.Has p then tablet (z.knot_mono b.le ..) else emptyTablet _
  else ⟨b.sheets.Vy s.mu p,⊥⟩

/-- Double-bar slot rule. -/
def y₂Tab (s p) : Σ W, Trace (z.Y₂ s p) W :=
  if z.Live s ∧ z.Has p then tablet (z.knot₂_mono b.le ..) else emptyTablet _

/-- Lens rule. -/
def lensTab (s t p) : Σ W, Trace (z.Lens s t p) W :=
  if z.Wraps s t p then tablet (z.glaze_mono b.le ..) else emptyTablet _

abbrev hot (s p m) := (b.yTab s p m).1
abbrev hot₂ (s p) := (b.y₂Tab s p).1
abbrev lens (s t p) := (b.lensTab s t p).1

abbrev ry (s p m) : Trace (z.Y s p m) (b.hot s p m) := (b.yTab s p m).2
abbrev ry₂ (s p) : Trace (z.Y₂ s p) (b.hot₂ s p) := (b.y₂Tab s p).2
abbrev rl (s t p) : Trace (z.Lens s t p) (b.lens s t p) := (b.lensTab s t p).2

set_option maxHeartbeats 4000000 in
theorem legal_yTab : Legal b.yTab := by unfold yTab; exact fun (I : Probe) => plot_fun fun (J : Probe) (r : NSA.Obj.El (↑J ⟶ᵢ ↑I)) (x : NSA.Obj.El ↑J → Slot) (a : Plot x) => plot_fun fun (J_1 : Probe) (r : NSA.Obj.El (↑J_1 ⟶ᵢ ↑J))
                                          (x_1 : NSA.Obj.El ↑J_1 → HPrime) (a : Plot x_1) => plot_fun fun (J_2 : Probe) (r_1 : NSA.Obj.El (↑J_2 ⟶ᵢ ↑J_1)) (x_2 : NSA.Obj.El ↑J_2 → Mode) (a : Plot x_2) => plot_ite (Plot.app (Plot.app
  (legal_and J_2) (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ)
  (Transfer.Prog.plot_push PUnit.{1} (fun (ρ : PUnit.{1}) => ℝ) (legal_auto Transfer.Prog.empty J_2) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band) (fun (ρ : (_ : PUnit.{1}) × Band) => ℝ) (fun (ρ : (_ : PUnit.{1}) × Band) => ρ.2.b)
  (Transfer.Prog.plot_push PUnit.{1} (fun (ρ : PUnit.{1}) => Band) (legal_auto Transfer.Prog.empty J_2) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun (ρ : (_ : PUnit.{1}) × Stamp) => Band) (fun (ρ : (_ : PUnit.{1}) × Stamp) =>
  ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun (ρ : PUnit.{1}) => Stamp) (legal_auto Transfer.Prog.empty J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2)
  (plot_id J_2))))))))) (legal_auto (Params.slotCap z.toParams) J_2)))) (Plot.app (Plot.app (legal_and J_2) (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ρ.1.2 ≤ ρ.2)
  (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun (ρ : PUnit.{1}) => ℝ) (legal_auto Transfer.Prog.empty J_2) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℝ) (fun
  (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (fun (ρ : (_ : PUnit.{1}) × ℝ) => ρ.2⁻¹) (Transfer.Prog.plot_push PUnit.{1} (fun (ρ : PUnit.{1}) => ℝ) (legal_auto Transfer.Prog.empty J_2) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band) (fun
  (ρ : (_ : PUnit.{1}) × Band) => ℝ) (fun (ρ : (_ : PUnit.{1}) × Band) => ρ.2.a) (Transfer.Prog.plot_push PUnit.{1} (fun (ρ : PUnit.{1}) => Band) (legal_auto Transfer.Prog.empty J_2) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun
  (ρ : (_ : PUnit.{1}) × Stamp) => Band) (fun (ρ : (_ : PUnit.{1}) × Stamp) => ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun (ρ : PUnit.{1}) => Stamp) (legal_auto Transfer.Prog.empty J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2)
  (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))))))))) (legal_auto (Params.slotCap z.toParams) J_2)))) (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun
  (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun (ρ : PUnit.{1}) => ℝ) (legal_auto Transfer.Prog.empty J_2)
  (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun
                                                   (ρ : (_ : PUnit.{1}) × Stamp) =>
                                                     ℝ) (fun (ρ : (_ : PUnit.{1}) × Stamp) => ρ.2.t) (Transfer.Prog.plot_push PUnit.{1} (fun (ρ : PUnit.{1}) => Stamp) (legal_auto Transfer.Prog.empty J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))))) (legal_auto (Params.slotCap z.toParams) J_2))))) (plot_ite (Transfer.Prog.plot_readProp ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) × ρ.1.2) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) × ρ.1.2) => ρ.2 ∈ ρ.1.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Finset ρ.2) (HFinset hPrimes) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty hPrimes) z.primes) J_2) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_tablet J_2) (Plot.app (Plot.app (Plot.app (Plates.legal_Y z J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_2›)) (Plot.app (Plot.app (Plot.app (Plot.app (Plates.legal_knot z J_2) (legal_auto b.L J_2)) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_2›)) (Plot.app (Plot.app (Plot.app (Plot.app (Plates.legal_knot z J_2) (legal_auto b.U J_2)) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_2›)) (plot_proof fun (i : NSA.Obj.El ↑J_2) => (fun {z : Plates true} (b : Span z) (s : Slot) (p : HPrime) (m : Mode) => Plates.knot_mono z b.le s p m) b (x (ieval r (ieval r_1 i))) (x_1 (ieval r_1 i)) (x_2 i))) (Plot.app (legal_emptyTablet J_2) (Plot.app (Plot.app (Plot.app (Plates.legal_Y z J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_2›))) (plot_sigma_mk (Plot.app (Plot.app (Sheets.legal_Vy (sheets b) J_2) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ℝ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun (ρ : PUnit.{1}) => ℝ)
  (legal_auto Transfer.Prog.empty J_2) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun (ρ : (_ : PUnit.{1}) × Stamp) => ℝ) (fun (ρ : (_ : PUnit.{1}) × Stamp) => ρ.2.t) (Transfer.Prog.plot_push PUnit.{1} (fun (ρ : PUnit.{1}) =>
    Stamp) (legal_auto Transfer.Prog.empty J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2)
    (plot_id J_2))))))) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band) (fun (ρ : (_ : PUnit.{1}) × Band) => ℝ) (fun (ρ : (_ : PUnit.{1}) × Band) => Band.ell ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun (ρ : PUnit.{1}) => Band) (legal_auto Transfer.Prog.empty J_2) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun (ρ : (_ : PUnit.{1}) × Stamp) => Band) (fun (ρ : (_ : PUnit.{1}) × Stamp) => ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun (ρ : PUnit.{1}) => Stamp) (legal_auto Transfer.Prog.empty J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) (Plot.app (Sub.legal_bot J_2) (Plot.app (Plot.app (legal_prod J_2) (Plot.app (Plot.app (Plot.app (Plates.legal_Y z J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_2›)) (Plot.app (Plot.app (Sheets.legal_Vy (sheets b) J_2) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ℝ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun (ρ : PUnit.{1}) => ℝ) (legal_auto Transfer.Prog.empty J_2) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun (ρ : (_ : PUnit.{1}) × Stamp) => ℝ) (fun (ρ : (_ : PUnit.{1}) × Stamp) => ρ.2.t) (Transfer.Prog.plot_push PUnit.{1} (fun (ρ : PUnit.{1}) => Stamp) (legal_auto Transfer.Prog.empty J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))))) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band) (fun (ρ : (_ : PUnit.{1}) × Band) => ℝ) (fun (ρ : (_ : PUnit.{1}) × Band) => Band.ell ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun (ρ : PUnit.{1}) => Band) (legal_auto Transfer.Prog.empty J_2) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun (ρ : (_ : PUnit.{1}) × Stamp) => Band) (fun (ρ : (_ : PUnit.{1}) × Stamp) => ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun (ρ : PUnit.{1}) => Stamp) (legal_auto Transfer.Prog.empty J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))))
set_option maxHeartbeats 4000000 in
theorem legal_y₂Tab : Legal b.y₂Tab := by unfold y₂Tab; exact fun (I : Probe) => plot_fun fun (J : Probe) (r : NSA.Obj.El (↑J ⟶ᵢ ↑I)) (x : NSA.Obj.El ↑J → Slot) (a : Plot x) => plot_fun fun (J_1 : Probe) (r : NSA.Obj.El (↑J_1 ⟶ᵢ ↑J))
                                            (x_1 : NSA.Obj.El ↑J_1 → HPrime) (a : Plot x_1) => plot_ite (Plot.app (Plot.app (legal_and J_1) (Plot.app (Plot.app (legal_and J_1) (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ)
  (fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun (ρ : PUnit.{1}) => ℝ)
  (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band) (fun (ρ : (_ : PUnit.{1}) × Band) => ℝ) (fun (ρ : (_ : PUnit.{1}) × Band) => ρ.2.b) (Transfer.Prog.plot_push PUnit.{1} (fun (ρ : PUnit.{1}) => Band)
  (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun (ρ : (_ : PUnit.{1}) × Stamp) => Band) (fun (ρ : (_ : PUnit.{1}) × Stamp) => ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun
  (ρ : PUnit.{1}) => Stamp) (legal_auto Transfer.Prog.empty J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))))) (legal_auto (Params.slotCap z.toParams) J_1)))) (Plot.app (Plot.app
  (legal_and J_1) (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ)
  (Transfer.Prog.plot_push PUnit.{1} (fun (ρ : PUnit.{1}) => ℝ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℝ) (fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (fun (ρ : (_ : PUnit.{1}) × ℝ) => ρ.2⁻¹)
  (Transfer.Prog.plot_push PUnit.{1} (fun (ρ : PUnit.{1}) => ℝ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band) (fun (ρ : (_ : PUnit.{1}) × Band) => ℝ) (fun (ρ : (_ : PUnit.{1}) × Band) => ρ.2.a)
  (Transfer.Prog.plot_push PUnit.{1} (fun (ρ : PUnit.{1}) => Band) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun (ρ : (_ : PUnit.{1}) × Stamp) => Band) (fun (ρ : (_ : PUnit.{1}) × Stamp) =>
  ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun (ρ : PUnit.{1}) => Stamp) (legal_auto Transfer.Prog.empty J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))))))) (legal_auto
  (Params.slotCap z.toParams) J_1)))) (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ)
  (Transfer.Prog.plot_push PUnit.{1} (fun (ρ : PUnit.{1}) => ℝ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun (ρ : (_ : PUnit.{1}) × Stamp) => ℝ) (fun (ρ : (_ : PUnit.{1}) × Stamp) => ρ.2.t)
  (Transfer.Prog.plot_push PUnit.{1} (fun (ρ : PUnit.{1}) => Stamp)
                                                     (legal_auto Transfer.Prog.empty J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1)
                                                       (plot_id J_1)))))) (legal_auto (Params.slotCap z.toParams) J_1)))))) (Transfer.Prog.plot_readProp ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) × ρ.1.2) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) × ρ.1.2) => ρ.2 ∈ ρ.1.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Finset ρ.2) (HFinset hPrimes) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty hPrimes) z.primes) J_1) ‹Plot x_1›))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_tablet J_1) (Plot.app (Plot.app (Plates.legal_Y₂ z J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)) (Plot.app (Plot.app (Plot.app (Plates.legal_knot₂ z J_1) (legal_auto b.L J_1)) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)) (Plot.app (Plot.app (Plot.app (Plates.legal_knot₂ z J_1) (legal_auto b.U J_1)) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)) (plot_proof fun (i : NSA.Obj.El ↑J_1) => (fun {z : Plates true} (b : Span z) (s : Slot) (p : HPrime) => Plates.knot₂_mono z b.le s p) b (x (ieval r i)) (x_1 i))) (Plot.app (legal_emptyTablet J_1) (Plot.app (Plot.app (Plates.legal_Y₂ z J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›))
set_option maxHeartbeats 4000000 in
theorem legal_lensTab : Legal b.lensTab := by unfold lensTab; exact fun (I : Probe) => plot_fun fun (J : Probe) (r : NSA.Obj.El (↑J ⟶ᵢ ↑I)) (x : NSA.Obj.El ↑J → Slot) (a : Plot x) => plot_fun fun (J_1 : Probe) (r : NSA.Obj.El (↑J_1 ⟶ᵢ ↑J))
                                                (x_1 : NSA.Obj.El ↑J_1 → Slot) (a : Plot x_1) => plot_fun fun (J_2 : Probe) (r_1 : NSA.Obj.El (↑J_2 ⟶ᵢ ↑J_1)) (x_2 : NSA.Obj.El ↑J_2 → HPrime) (a : Plot x_2) => plot_ite (Plot.app (Plot.app
                                                (Plot.app (Params.legal_wraps z.toParams J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app
                                                (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_2›) (Plot.app (Plot.app (Plot.app (Plot.app (legal_tablet J_2) (Plot.app (Plot.app (Plot.app
                                                (Plates.legal_Lens z J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app
                                                (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_2›)) (Plot.app (Plot.app (Plot.app (Plot.app (Plates.legal_glaze z J_2) (legal_auto b.L J_2))
                                                (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app
                                                (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_2›)) (Plot.app (Plot.app (Plot.app (Plot.app (Plates.legal_glaze z J_2) (legal_auto b.U J_2)) (Plot.app (Plot.asLegal ‹Plot x› J_2)
                                                (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2)
                                                (plot_id J_2)))) ‹Plot x_2›)) (plot_proof fun (i : NSA.Obj.El ↑J_2) => (fun {z : Plates true} (b : Span z) (s t : Slot) (p : HPrime) => Plates.glaze_mono z b.le s t p) b (x (ieval r
                                                (ieval r_1 i))) (x_1 (ieval r_1 i)) (x_2 i))) (Plot.app (legal_emptyTablet J_2) (Plot.app (Plot.app (Plot.app (Plates.legal_Lens z J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app
  (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_2›))
theorem legal_hot : Legal b.hot := by unfold hot; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_sigma_fst (Plot.app (Plot.app (Plot.app (legal_yTab b J_2) (Plot.app
  (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_2›)
theorem legal_hot₂ : Legal b.hot₂ := by unfold hot₂; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_sigma_fst (Plot.app (Plot.app (legal_y₂Tab b J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app
  (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)
theorem legal_lens : Legal b.lens := by unfold lens; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_sigma_fst (Plot.app (Plot.app (Plot.app (legal_lensTab b J_2) (Plot.app
  (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_2›)
theorem legal_ry : Legal b.ry := by unfold ry; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_sigma_snd (Plot.app (Plot.app (Plot.app (legal_yTab b J_2) (Plot.app
  (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_2›)
theorem legal_ry₂ : Legal b.ry₂ := by unfold ry₂; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_sigma_snd (Plot.app (Plot.app (legal_y₂Tab b J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app
  (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)
theorem legal_rl : Legal b.rl := by unfold rl; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_sigma_snd (Plot.app (Plot.app (Plot.app (legal_lensTab b J_2) (Plot.app
  (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_2›)

theorem fy {s p} (hs : z.Live s) (hp : z.Has p) (m) :
    Frames (b.ry s p m) (z.knot b.L s p m) (z.knot b.U s p m) := by
  unfold ry hot yTab
  rw [if_pos hs,if_pos hp]
  exact tablet_frames _

theorem fy₂ {s p} (hs : z.Live s) (hp : z.Has p) :
    Frames (b.ry₂ s p) (z.knot₂ b.L s p) (z.knot₂ b.U s p) := by
  unfold ry₂ hot₂ y₂Tab
  rw [if_pos (And.intro hs hp)]
  exact tablet_frames _

theorem fl {s t p k} (h : z.Pairing s t p k) :
    Frames (b.rl s t p) (z.glaze b.L s t p) (z.glaze b.U s t p) := by
  unfold rl lens lensTab
  rw [if_pos (show z.Wraps s t p from ⟨_,h⟩)]
  exact tablet_frames _

end Span

end OAI.NumberTheory.RankCircuits.Square
