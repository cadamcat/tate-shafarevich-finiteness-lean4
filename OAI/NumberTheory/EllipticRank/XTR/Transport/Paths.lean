-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.XTR.BaseSpec

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096
variable {G H D : Scale} {κ : HX.Sig G} {C : HX G κ} {κ₂ : HX.Sig H} {E : HX H κ₂}
variable {V : E.Obj} {O : C.Obj} (v : Vertical D V O)

open ScaleSeq

abbrev shelf := Scale.of (Cloud 685000000) (Cloud_below (by decide))
theorem shelf_cmp :
    shelf.Mod (Cloud 685000000) ∧ (shelf.v ≼ₐ[Cloud 685000000] 1) :=
  (Scale.v_of _ _).symm

def Script (K : NSA.Obj.{0}) (n : ℕˢ) : NSA.Obj := Transfer.Prog.readType ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => Fin (delta% (delta% ρ.1).2) → (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type)
  (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) K)
namespace Script

variable {K : NSA.Obj.{0}} {n : ℕˢ} (k : K)

instance [h : HFinite K] : HFinite (Script K n) := by (suffices q0 : ∀ {K : Type} [h : Finite K] {n : ℕ}, Finite (Fin n → K) from (by
                                                          set_option backward.isDefEq.respectTransparency false in
                                                          have q22 := fun (q1 : ShelfModel.Stage) => have q20 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 K q2) => have q4 := (Transfer.tr_fact (IsHFinite K) _
                                                            (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ K _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q19 := (fun (q5 : Reidx q1)
                                                            (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q17 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q5.stage n q7) => have q9 := (Transfer.Prog.models_push _
                                                            (fun ρ => ℕ) (fixed ℕ) _ n _ q7 (@Transfer.Prog.models_empty q5.stage) q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ K _ (fun i => q2
                                                            (q5.run i)) q9 (Rep.reidx q3 q5) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.1.2 → ρ.2) _ _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                            (GermKit.U.standard Type) _ (Script K n) _ (fun i => Fin (q7 i) → q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) q11 :); have q13 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                                            Finite ρ.2) _ _ q12 :); have q15 := (fun (q14 : ShelfModel.Sample) => @q0 _ (q6 q14) (q7 q14) :); have q16 := (Transfer.finish _ _ (Transfer.tr_fact (IsHFinite
                                                            (Script K n)) _ q13) q15 :); (Transfer.doneBase q5.stage _ q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5.stage Type ℕ) q17 :) :);
                                                            (Transfer.dischargeProof _ _ _ h _ q4 q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q20 :)
                                                          exact Transfer.doneClose _ _ q22); clear K n k instHFinite h; intro K h n); infer_instance

def constant : Script K n := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × (delta% ρ.2)) (fun ρ => Fin (delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% ρ.1).2)) (fun ρ x => (delta% ρ.2)) (Transfer.Prog.push
  ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => (delta% ρ.2)) K (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) K) k)
  (Script K n) (by
                                 (set_option backward.isDefEq.respectTransparency false in
                                  have q19 := fun (q1 : ShelfModel.Stage) => have q17 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 K q2) => have q16 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → q2 (q4.run i))
                                    (q6 : Rep q4.stage k q5) => have q14 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q4.stage n q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q7
                                    (@Transfer.Prog.models_empty q4.stage) q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ K _ (fun i => q2 (q4.run i)) q9 (Rep.reidx q3 q4) :);
                                    have q11 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) K _ k _ q5 q10 q6 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.1.2 → ρ.2) _ _ q10 :); have q13 := (@Transfer.Prog.fits q4.stage
                                    ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ρ.2) (fun ρ => Fin ρ.1.1.2 → ρ.1.2) (fun ρ x => ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => ρ.2) K (Transfer.Prog.push
                                    ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) K) k) (Script K n) (fun i => ⟨⟨⟨PUnit.unit, q7 i⟩, q2
                                    (q4.run i)⟩, q5 i⟩) q11 q12 :); (Transfer.doneBase q4.stage _ q13 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage Type ℕ) q14 :) :); (Transfer.discharge _ _ _ _ _ q3 q16 :) :);
                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q17 :)
                                  exact Transfer.doneClose _ _ q19))
def keep (t : ℕˢ) (w : Script K n) : Script K n :=
  Transfer.Prog.read ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin (delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% ρ.1).2))) × (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => Fin
    (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) → (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (fun ρ i => if i.val < (delta% (delta% (delta% ρ.1).1).2) then (delta% (delta% ρ.1).2) i else (delta% ρ.2)) (Transfer.Prog.push
    ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin (delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% ρ.1).2))) (fun ρ => (delta% (delta% (delta% ρ.1).1).2)) K (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ)
    (fun ρ => Fin (delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% ρ.1).2)) (Script K n) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type)
    (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) K) t) w) k) (Script K n) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q33 := fun (q1 : ShelfModel.Stage) => have q31 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 t q2) => have q29 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
         (fixed ℕ) _ n _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q27 := (fun (q6 : ShelfModel.Sample → Type) (q7 : Rep q1 K q6) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ K _ q6 q8 q7 :);
         have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.1.2 → ρ.2) _ _ q9 :); have q26 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → Fin (q4 (q11.run i)) → q6 (q11.run i)) (q13 : Rep q11.stage w q12) =>
         have q24 := (fun (q14 : Reidx q11.stage) (q15 : (i : ShelfModel.Sample) → q6 (q11.run (q14.run i))) (q16 : Rep q14.stage k q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q11.run
         (q14.run i))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx q5 q11) q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ K _ (fun i => q6 (q11.run (q14.run i))) q17
         (Rep.reidx (Rep.reidx q7 q11) q14) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q2 (q11.run (q14.run i))) q18 (Rep.reidx (Rep.reidx q3 q11) q14) :); have q20 := (Transfer.Prog.models_push _
         (fun ρ => Fin ρ.1.1.2 → ρ.1.2) (Script K n) _ w _ (fun i => q12 (q14.run i)) q19 (Rep.reidx q13 q14) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) K _ k _ q15 q20 q16 :); have q22 := (Transfer.Prog.rep_readType _
         (fun ρ => Fin ρ.1.2 → ρ.2) _ _ q18 :); have q23 := (@Transfer.Prog.fits q14.stage ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2)) × ρ.1.1.2) (fun ρ => Fin ρ.1.1.1.1.2 → ρ.1.1.1.2) (fun ρ i =>
         if i.val < ρ.1.1.2 then ρ.1.2 i else ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2)) (fun ρ => ρ.1.1.2) K (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ)
         (fun ρ => Fin ρ.1.1.2 → ρ.1.2) (Script K n) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) (GermKit.U.standard Type)
         (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) K) t) w) k) (Script K n) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q4 (q11.run (q14.run i))⟩, q6 (q11.run (q14.run i))⟩, q2 (q11.run (q14.run i))⟩, q12
         (q14.run i)⟩, q15 i⟩) q21 q22 :); (Transfer.doneBase q14.stage _ q23 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q7 q11) q24 :) :); (Transfer.discharge _ _ (Script K n) _ _ q10 q26 :) :); (Transfer.dischargeFixed _ _ _ _ _
         (@Transfer.tr_std q1 (Type 1) Type) q27 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q31 :)
       exact Transfer.doneClose _ _ q33))
def read (t : ℕˢ) (w : Script K n) : K :=
  Transfer.Prog.read ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (Fin (delta% ρ.2) → (delta% (delta% (delta% ρ.1).1).2))) × (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (fun ρ =>
    (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) (fun ρ => if h : (delta% (delta% (delta% (delta% ρ.1).1).1).2) < (delta% (delta% (delta% ρ.1).1).2) then (delta% (delta% ρ.1).2)
    ⟨(delta% (delta% (delta% (delta% ρ.1).1).1).2), h⟩ else (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (Fin (delta% ρ.2) → (delta% (delta% (delta% ρ.1).1).2))) (fun ρ =>
    (delta% (delta% (delta% (delta% ρ.1).1).1).2)) K (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) (fun ρ => Fin (delta% ρ.2) → (delta% (delta% (delta% ρ.1).1).2)) (Script K n) (Transfer.Prog.push
    ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty K) t) n) w) k) K
    (by
      (set_option backward.isDefEq.respectTransparency false in
       have q32 := fun (q1 : ShelfModel.Stage) => have q30 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 t q2) => have q28 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
         (fixed ℕ) _ n _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q26 := (fun (q6 : ShelfModel.Sample → Type) (q7 : Rep q1 K q6) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ K _ q6 q8 q7 :);
         have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.1.2 → ρ.2) _ _ q9 :); have q25 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → Fin (q4 (q11.run i)) → q6 (q11.run i)) (q13 : Rep q11.stage w q12) =>
         have q23 := (fun (q14 : Reidx q11.stage) (q15 : (i : ShelfModel.Sample) → q6 (q11.run (q14.run i))) (q16 : Rep q14.stage k q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ K _ (fun i =>
         q6 (q11.run (q14.run i))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx q7 q11) q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q2 (q11.run (q14.run i))) q17 (Rep.reidx
         (Rep.reidx q3 q11) q14) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q11.run (q14.run i))) q18 (Rep.reidx (Rep.reidx q5 q11) q14) :); have q20 := (Transfer.Prog.models_push _ (fun ρ =>
         Fin ρ.2 → ρ.1.1.2) (Script K n) _ w _ (fun i => q12 (q14.run i)) q19 (Rep.reidx q13 q14) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2) K _ k _ q15 q20 q16 :); have q22 := (Transfer.Prog.fits _ (fun ρ =>
         ρ.1.1.1.1.2) (fun ρ => if h : ρ.1.1.1.2 < ρ.1.1.2 then ρ.1.2 ⟨ρ.1.1.1.2, h⟩ else ρ.2) _ K _ q21 (Rep.reidx (Rep.reidx q7 q11) q14) :); (Transfer.doneBase q14.stage _ q22 :) :); (Transfer.discharge _ _ _ _ _
         (Rep.reidx q7 q11) q23 :) :); (Transfer.discharge _ _ (Script K n) _ _ q10 q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q26 :) :); (Transfer.dischargeFixed _ _ _ _ _
         (@Transfer.tr_std q1 Type ℕ) q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q30 :)
       exact Transfer.doneClose _ _ q32))

theorem extend (w : Script K n) {t} (h : t < n) (j : K) :
    ∃ u, keep k t (keep k (t+1) u) = keep k t w ∧ read k t (keep k (t+1) u) = j := by
  (suffices q0 : ∀ {x8 : ℕ}, ∀ {x9 : ℕ}, (x8 < x9) → ∀ {x11 : Type}, ∀ (x12 : x11), ∀ (x13 : Fin x9 → x11), ∀ (x14 : x11), @Exists (Fin x9 → x11) (fun (u : Fin x9 → x11) => @And (@Eq (Fin x9 → x11) (fun (i : Fin x9) => @ite x11
     (i.val < x8) _ ((fun (i : Fin x9) => @ite x11 (@LT.lt Nat instLTNat (@Fin.val x9 i) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) x8 (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (Nat.decLt (@Fin.val x9 i)
     (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) x8 (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (u i) x12) i) x12) (fun i => if i.val < x8 then x13 i else x12)) (@Eq x11 (@dite x11 (x8 < x9) _ (fun
     (x16 : x8 < x9) => (fun (i : Fin x9) => @ite x11 (@LT.lt Nat instLTNat (@Fin.val x9 i) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) x8 (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (Nat.decLt (@Fin.val x9 i)
     (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) x8 (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (u i) x12) (@Fin.mk x9 x8 x16)) (fun h => x12)) x14)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q13 := GermKit.U.standard Type
      let q23 := Script K n
      let q49 := t + 1
      have q149 := fun (q117 : ShelfModel.Stage) => have q147 := (fun (q118 : ShelfModel.Sample → ℕ) (q119 : Rep q117 t q118) => have q145 := (fun (q120 : ShelfModel.Sample → ℕ) (q121 : Rep q117 n q120) =>
        have q124 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q120 (@Transfer.Prog.models_empty q117) q121 :); have q143 := (fun (q122 : ShelfModel.Sample → Type) (q123 : Rep q117 K q122) =>
        have q125 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ K _ q122 q124 q123 :); have q126 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.1.2 → ρ.2) _ _ q125 :); have q142 := (fun (q127 : Reidx q117)
        (q128 : (i : ShelfModel.Sample) → Fin (q120 (q127.run i)) → q122 (q127.run i)) (q129 : Rep q127.stage w q128) => have q140 := (fun (q130 : Reidx q127.stage) (q131 : (i : ShelfModel.Sample) → q122 (q127.run (q130.run i)))
        (q132 : Rep q130.stage k q131) => have q133 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q120 (q127.run (q130.run i))) (@Transfer.Prog.models_empty q130.stage) (Rep.reidx (Rep.reidx q121 q127) q130) :);
        have q134 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ K _ (fun i => q122 (q127.run (q130.run i))) q133 (Rep.reidx (Rep.reidx q123 q127) q130) :); have q135 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _
        (fun i => q118 (q127.run (q130.run i))) q134 (Rep.reidx (Rep.reidx q119 q127) q130) :); have q136 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.2 → ρ.1.2) q23 _ w _ (fun i => q128 (q130.run i)) q135 (Rep.reidx q129 q130) :);
        have q137 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) K _ k _ q131 q136 q132 :); have q138 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.1.2 → ρ.2) _ _ q134 :); have q139 := (@Transfer.Prog.fits q130.stage
        ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2)) × ρ.1.1.2) (fun ρ => Fin ρ.1.1.1.1.2 → ρ.1.1.1.2) (fun ρ i => if i.val < ρ.1.1.2 then ρ.1.2 i else ρ.2) (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2)) (fun ρ => ρ.1.1.2) K (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) (fun ρ => Fin ρ.1.1.2 → ρ.1.2) q23 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) q13 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) K) t) w) k) q23 (fun i =>
        ⟨⟨⟨⟨⟨PUnit.unit, q120 (q127.run (q130.run i))⟩, q122 (q127.run (q130.run i))⟩, q118 (q127.run (q130.run i))⟩, q128 (q130.run i)⟩, q131 i⟩) q137 q138 :); (Transfer.doneBase q130.stage _ q139 :) :); (Transfer.discharge _ _ _ _ _
        (Rep.reidx q123 q127) q140 :) :); (Transfer.discharge _ _ q23 _ _ q126 q142 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q117 (Type 1) Type) q143 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q117 Type ℕ) q145 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q117 Type ℕ) q147 :)
      have q210 := fun (q1 : ShelfModel.Stage) => have q208 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 t q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q206 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :);
        have q205 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) < q4 (q9.run i)) => have q203 := (fun (q11 : ShelfModel.Sample → Type) (q12 : Rep q9.stage K q11) => have q202 := (fun (q14 : Reidx q9.stage)
        (q15 : (i : ShelfModel.Sample) → q11 (q14.run i)) (q16 : Rep q14.stage k q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q9.run (q14.run i))) (@Transfer.Prog.models_empty q14.stage)
        (Rep.reidx (Rep.reidx q5 q9) q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ K _ (fun i => q11 (q14.run i)) q17 (Rep.reidx q12 q14) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fin ρ.1.2 → ρ.2) _ _ q18 :); have q201 := (fun (q20 : Reidx q14.stage) (q21 : (i : ShelfModel.Sample) → Fin (q4 (q9.run (q14.run (q20.run i)))) → q11 (q14.run (q20.run i))) (q22 : Rep q20.stage w q21) => have q199 := (fun
        (q24 : Reidx q20.stage) (q25 : (i : ShelfModel.Sample) → q11 (q14.run (q20.run (q24.run i)))) (q26 : Rep q24.stage j q25) => have q27 := (Rep.reidx (Rep.reidx (Rep.reidx q12 q14) q20) q24 :); have q28 := (Rep.reidx (Rep.reidx
        (Rep.reidx (Rep.reidx q5 q9) q14) q20) q24 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q9.run (q14.run (q20.run (q24.run i))))) (@Transfer.Prog.models_empty q24.stage) q28 :);
        have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ K _ (fun i => q11 (q14.run (q20.run (q24.run i)))) q29 q27 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.1.2 → ρ.2) _ _ q30 :); have q71 := (Rep.reidx
        (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q14) q20) q24 :); have q193 : (∀ (q32 : NSA.Obj.El q23) (q33 : Reidx q24.stage) (q34 : (i : ShelfModel.Sample) → Fin (q4 (q9.run (q14.run (q20.run (q24.run (q33.run i)))))) → q11 (q14.run
                                                                    (q20.run (q24.run (q33.run i))))), Rep q33.stage (α := fun (i : ShelfModel.Sample) => Fin (q4 (q9.run (q14.run (q20.run (q24.run (q33.run i)))))) → q11 (q14.run (q20.run
                                                                    (q24.run (q33.run i))))) q32 q34 → Transfer.Tr q33.stage (keep k t (keep k q49 q32) = keep k t w ∧ read k t (keep k q49 q32) = j) fun (i : ShelfModel.Sample) => (Eq
                                                                    (α := Fin (Sigma.snd (β := fun (x : PUnit.{1}) => ℕ) (Sigma.fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type) (Sigma.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) =>
                                                                    ℕ) (Sigma.fst (β := fun (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) => Fin (ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).fst (β := fun
                                                                    (x : (_ : PUnit.{1}) × ℕ) => Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).snd (β := fun
                                                                    (x : (_ : PUnit.{1}) × ℕ) => Type)) (Sigma.fst (β := fun (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin (ρ.fst (β := fun
                                                                    (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ρ.fst (β := fun
                                                                    (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) => Fin
                                                                    (ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ρ.fst (β := fun
                                                                    (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type)).fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).snd (β := fun
                                                                    (x : (_ : PUnit.{1}) × ℕ) => Type)) (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin (ρ.fst (β := fun
                                                                    (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ρ.fst (β := fun
                                                                    (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) => Fin
                                                                    (ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ρ.fst (β := fun
                                                                    (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type)).fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).snd (β := fun
                                                                    (x : (_ : PUnit.{1}) × ℕ) => Type)) (Sigma.mk (β := fun (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) => Fin (ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) =>
                                                                    ℕ).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).snd (β := fun
                                                                    (x : (_ : PUnit.{1}) × ℕ) => Type)) (Sigma.mk (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type) (Sigma.mk
                                                                    (β := fun (x : PUnit.{1}) => ℕ) PUnit.unit (q4 (q9.run (q14.run (q20.run (q24.run (q33.run i))))))) (q11 (q14.run (q20.run (q24.run (q33.run i)))))) (q2 (q9.run (q14.run
                                                                    (q20.run (q24.run (q33.run i))))))) fun (i_1 : Fin (Sigma.snd (β := fun (x : PUnit.{1}) => ℕ) (Sigma.fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type) (Sigma.fst (β := fun
                                                                    (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ) (Sigma.mk (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type)
                                                                    (Sigma.mk (β := fun (x : PUnit.{1}) => ℕ) PUnit.unit (q4 (q9.run (q14.run (q20.run (q24.run (q33.run i))))))) (q11 (q14.run (q20.run (q24.run (q33.run i)))))) (q2 (q9.run
                                                                    (q14.run (q20.run (q24.run (q33.run i))))))))))) => if i_1.val < q2 (q9.run (q14.run (q20.run (q24.run (q33.run i))))) + OfNat.ofNat (nat_lit 1) then q34 i i_1 else q15
                                                                    (q20.run (q24.run (q33.run i)))) (q15 (q20.run (q24.run (q33.run i)))))))))) → Sigma.snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type) (Sigma.fst (β := fun
                                                                    (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ) (Sigma.fst (β := fun (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) => Fin (ρ.fst (β := fun
                                                                    (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ρ.fst (β := fun
                                                                    (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type)) (Sigma.fst (β := fun
                                                                    (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin (ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) =>
                                                                    Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type))) => ρ.fst
                                                                    (β := fun (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) => Fin (ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) =>
                                                                    Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type)).fst (β := fun
                                                                    (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type)) (Sigma.mk (β := fun
                                                                    (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin (ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) =>
                                                                    Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type))) => ρ.fst
                                                                    (β := fun (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) => Fin (ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) =>
                                                                    Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type)).fst (β := fun
                                                                    (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type)) (Sigma.mk (β := fun (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) => Fin
                                                                    (ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ρ.fst (β := fun
                                                                    (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type)) (Sigma.mk (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ) (Sigma.mk
                                                                    (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => ℕ) PUnit.unit (q4 (q9.run (q14.run (q20.run (q24.run (q33.run i))))))) (q11 (q14.run
                                                                    (q20.run (q24.run (q33.run i)))))) (q2 (q9.run (q14.run (q20.run (q24.run (q33.run i))))))) fun (i_1 : Fin (Sigma.snd (β := fun (x : PUnit.{1}) => ℕ) (Sigma.fst (β := fun
                                                                    (x : (_ : PUnit.{1}) × ℕ) => Type) (Sigma.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ) (Sigma.mk (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ)
                                                                    (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => ℕ) PUnit.unit (q4 (q9.run (q14.run (q20.run (q24.run (q33.run i))))))) (q11
                                                                    (q14.run (q20.run (q24.run (q33.run i)))))) (q2 (q9.run (q14.run (q20.run (q24.run (q33.run i))))))))))) => if i_1.val < q2 (q9.run (q14.run (q20.run (q24.run
                                                                    (q33.run i))))) + OfNat.ofNat (nat_lit 1) then q34 i i_1 else q15 (q20.run (q24.run (q33.run i)))) (q15 (q20.run (q24.run (q33.run i))))))))) (fun (i_1 : Fin (Sigma.snd
                                                                    (β := fun (x : PUnit.{1}) => ℕ) (Sigma.fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type) (Sigma.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ) (Sigma.fst
                                                                    (β := fun (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) => Fin (ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) =>
                                                                    Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type)) (Sigma.fst
                                                                    (β := fun (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin (ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).fst (β := fun
                                                                    (x : (_ : PUnit.{1}) × ℕ) => Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).snd (β := fun
                                                                    (x : (_ : PUnit.{1}) × ℕ) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) => Fin (ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) =>
                                                                    ℕ).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).snd (β := fun
                                                                    (x : (_ : PUnit.{1}) × ℕ) => Type)).fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type)) (Sigma.mk (β := fun
                                                                    (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin (ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) =>
                                                                    Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type))) => ρ.fst
                                                                    (β := fun (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) => Fin (ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) =>
                                                                    Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type)).fst (β := fun
                                                                    (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type)) (Sigma.mk (β := fun (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) => Fin
                                                                    (ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ρ.fst (β := fun
                                                                    (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type)) (Sigma.mk (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ) (Sigma.mk
                                                                    (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => ℕ) PUnit.unit (q4 (q9.run (q14.run (q20.run (q24.run (q33.run i))))))) (q11 (q14.run
                                                                    (q20.run (q24.run (q33.run i)))))) (q2 (q9.run (q14.run (q20.run (q24.run (q33.run i))))))) fun (i_1 : Fin (Sigma.snd (β := fun (x : PUnit.{1}) => ℕ) (Sigma.fst (β := fun
                                                                    (x : (_ : PUnit.{1}) × ℕ) => Type) (Sigma.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ) (Sigma.mk (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ)
                                                                    (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => ℕ) PUnit.unit (q4 (q9.run (q14.run (q20.run (q24.run (q33.run i))))))) (q11
                                                                    (q14.run (q20.run (q24.run (q33.run i)))))) (q2 (q9.run (q14.run (q20.run (q24.run (q33.run i))))))))))) => if i_1.val < q2 (q9.run (q14.run (q20.run (q24.run
                                                                    (q33.run i))))) + OfNat.ofNat (nat_lit 1) then q34 i i_1 else q15 (q20.run (q24.run (q33.run i)))) (q15 (q20.run (q24.run (q33.run i))))))))))) => if i_1.val < Sigma.snd
                                                                    (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ) (Sigma.fst (β := fun (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) => Fin (ρ.fst (β := fun
                                                                    (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ρ.fst (β := fun
                                                                    (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type)) (Sigma.fst (β := fun
                                                                    (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin (ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) =>
                                                                    Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type))) => ρ.fst
                                                                    (β := fun (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) => Fin (ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) =>
                                                                    Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type)).fst (β := fun
                                                                    (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type)) (Sigma.mk (β := fun
                                                                    (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin (ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) =>
                                                                    Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type))) => ρ.fst
                                                                    (β := fun (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) => Fin (ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) =>
                                                                    Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type)).fst (β := fun
                                                                    (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type)) (Sigma.mk (β := fun (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) => Fin
                                                                    (ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ρ.fst (β := fun
                                                                    (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type)) (Sigma.mk (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ) (Sigma.mk
                                                                    (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => ℕ) PUnit.unit (q4 (q9.run (q14.run (q20.run (q24.run (q33.run i))))))) (q11 (q14.run
                                                                    (q20.run (q24.run (q33.run i)))))) (q2 (q9.run (q14.run (q20.run (q24.run (q33.run i))))))) fun (i_1 : Fin (Sigma.snd (β := fun (x : PUnit.{1}) => ℕ) (Sigma.fst (β := fun
                                                                    (x : (_ : PUnit.{1}) × ℕ) => Type) (Sigma.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ) (Sigma.mk (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ)
                                                                    (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => ℕ) PUnit.unit (q4 (q9.run (q14.run (q20.run (q24.run (q33.run i))))))) (q11
                                                                    (q14.run (q20.run (q24.run (q33.run i)))))) (q2 (q9.run (q14.run (q20.run (q24.run (q33.run i))))))))))) => if i_1.val < q2 (q9.run (q14.run (q20.run (q24.run
                                                                    (q33.run i))))) + OfNat.ofNat (nat_lit 1) then q34 i i_1 else q15 (q20.run (q24.run (q33.run i)))) (q15 (q20.run (q24.run (q33.run i))))))) then Sigma.snd (β := fun
                                                                    (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) => Fin (ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type).snd
                                                                    (β := fun (x : PUnit.{1}) => ℕ)) → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type)) (Sigma.fst (β := fun
                                                                    (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin (ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) =>
                                                                    Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type))) => ρ.fst
                                                                    (β := fun (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) => Fin (ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) =>
                                                                    Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type)).fst (β := fun
                                                                    (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type)) (Sigma.mk (β := fun
                                                                    (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin (ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) =>
                                                                    Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type))) => ρ.fst
                                                                    (β := fun (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) => Fin (ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) =>
                                                                    Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type)).fst (β := fun
                                                                    (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type)) (Sigma.mk (β := fun (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) => Fin
                                                                    (ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ρ.fst (β := fun
                                                                    (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type)) (Sigma.mk (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ) (Sigma.mk
                                                                    (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => ℕ) PUnit.unit (q4 (q9.run (q14.run (q20.run (q24.run (q33.run i))))))) (q11 (q14.run
                                                                    (q20.run (q24.run (q33.run i)))))) (q2 (q9.run (q14.run (q20.run (q24.run (q33.run i))))))) fun (i_1 : Fin (Sigma.snd (β := fun (x : PUnit.{1}) => ℕ) (Sigma.fst (β := fun
                                                                    (x : (_ : PUnit.{1}) × ℕ) => Type) (Sigma.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ) (Sigma.mk (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ)
                                                                    (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => ℕ) PUnit.unit (q4 (q9.run (q14.run (q20.run (q24.run (q33.run i))))))) (q11
                                                                    (q14.run (q20.run (q24.run (q33.run i)))))) (q2 (q9.run (q14.run (q20.run (q24.run (q33.run i))))))))))) => if i_1.val < q2 (q9.run (q14.run (q20.run (q24.run
                                                                    (q33.run i))))) + OfNat.ofNat (nat_lit 1) then q34 i i_1 else q15 (q20.run (q24.run (q33.run i)))) (q15 (q20.run (q24.run (q33.run i)))))) i_1 else Sigma.snd (β := fun
                                                                    (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin (ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) =>
                                                                    Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type))) => ρ.fst
                                                                    (β := fun (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) => Fin (ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) =>
                                                                    Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type)).fst (β := fun
                                                                    (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type)) (Sigma.mk (β := fun
                                                                    (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin (ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) =>
                                                                    Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type))) => ρ.fst
                                                                    (β := fun (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) => Fin (ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) =>
                                                                    Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type)).fst (β := fun
                                                                    (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type)) (Sigma.mk (β := fun (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) => Fin
                                                                    (ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ρ.fst (β := fun
                                                                    (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type)) (Sigma.mk (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ) (Sigma.mk
                                                                    (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => ℕ) PUnit.unit (q4 (q9.run (q14.run (q20.run (q24.run (q33.run i))))))) (q11 (q14.run
                                                                    (q20.run (q24.run (q33.run i)))))) (q2 (q9.run (q14.run (q20.run (q24.run (q33.run i))))))) fun (i_1 : Fin (Sigma.snd (β := fun (x : PUnit.{1}) => ℕ) (Sigma.fst (β := fun
                                                                    (x : (_ : PUnit.{1}) × ℕ) => Type) (Sigma.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ) (Sigma.mk (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ)
                                                                    (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => ℕ) PUnit.unit (q4 (q9.run (q14.run (q20.run (q24.run (q33.run i))))))) (q11
                                                                    (q14.run (q20.run (q24.run (q33.run i)))))) (q2 (q9.run (q14.run (q20.run (q24.run (q33.run i))))))))))) => if i_1.val < q2 (q9.run (q14.run (q20.run (q24.run
                                                                    (q33.run i))))) + OfNat.ofNat (nat_lit 1) then q34 i i_1 else q15 (q20.run (q24.run (q33.run i)))) (q15 (q20.run (q24.run (q33.run i)))))) fun (i_1 : Fin (Sigma.snd
                                                                    (β := fun (x : PUnit.{1}) => ℕ) (Sigma.fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type) (Sigma.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ) (Sigma.fst
                                                                    (β := fun (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) => Fin (ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) =>
                                                                    Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type)) (Sigma.fst
                                                                    (β := fun (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin (ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).fst (β := fun
                                                                    (x : (_ : PUnit.{1}) × ℕ) => Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).snd (β := fun
                                                                    (x : (_ : PUnit.{1}) × ℕ) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) => Fin (ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) =>
                                                                    ℕ).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).snd (β := fun
                                                                    (x : (_ : PUnit.{1}) × ℕ) => Type)).fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type)) (Sigma.mk (β := fun
                                                                    (ρ : (ρ : (_ : (_ : (_ : Unit) × ℕ) × Type) × ℕ) × (Fin (ρ.fst (β := fun (ρ : (_ : (_ : Unit) × ℕ) × Type) => ℕ).fst (β := fun (ρ : (_ : Unit) × ℕ) => Type).snd (β := fun
                                                                    (ρ : Unit) => ℕ)) → ρ.fst (β := fun (ρ : (_ : (_ : Unit) × ℕ) × Type) => ℕ).snd (β := fun (ρ : (_ : Unit) × ℕ) => Type))) => ρ.fst (β := fun
                                                                    (ρ : (_ : (_ : (_ : Unit) × ℕ) × Type) × ℕ) => Fin (ρ.fst (β := fun (ρ : (_ : (_ : Unit) × ℕ) × Type) => ℕ).fst (β := fun (ρ : (_ : Unit) × ℕ) => Type).snd (β := fun
                                                                    (ρ : Unit) => ℕ)) → ρ.fst (β := fun (ρ : (_ : (_ : Unit) × ℕ) × Type) => ℕ).snd (β := fun (ρ : (_ : Unit) × ℕ) => Type)).fst (β := fun (ρ : (_ : (_ : Unit) × ℕ) × Type) =>
                                                                    ℕ).snd (β := fun (ρ : (_ : Unit) × ℕ) => Type)) (Sigma.mk (β := fun (ρ : (_ : (_ : (_ : Unit) × ℕ) × Type) × ℕ) => Fin (ρ.fst (β := fun (ρ : (_ : (_ : Unit) × ℕ) × Type) =>
                                                                    ℕ).fst (β := fun (ρ : (_ : Unit) × ℕ) => Type).snd (β := fun (ρ : Unit) => ℕ)) → ρ.fst (β := fun (ρ : (_ : (_ : Unit) × ℕ) × Type) => ℕ).snd (β := fun
                                                                    (ρ : (_ : Unit) × ℕ) => Type)) (Sigma.mk (β := fun (ρ : (_ : (_ : Unit) × ℕ) × Type) => ℕ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℕ) => Type) (Sigma.mk (β := fun
                                                                    (ρ : Unit) => ℕ) () (q4 (q9.run (q14.run (q20.run (q24.run (q33.run i))))))) (q11 (q14.run (q20.run (q24.run (q33.run i)))))) (q2 (q9.run (q14.run (q20.run (q24.run
                                                                    (q33.run i))))))) (q21 (q24.run (q33.run i)))) (q15 (q20.run (q24.run (q33.run i))))))))))) => if i_1.val < Sigma.snd (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ)
                                                                    (Sigma.fst (β := fun (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) => Fin (ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).fst (β := fun
                                                                    (x : (_ : PUnit.{1}) × ℕ) => Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).snd (β := fun
                                                                    (x : (_ : PUnit.{1}) × ℕ) => Type)) (Sigma.fst (β := fun (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin (ρ.fst (β := fun
                                                                    (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ρ.fst (β := fun
                                                                    (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) => Fin
                                                                    (ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ρ.fst (β := fun
                                                                    (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type)).fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).snd (β := fun
                                                                    (x : (_ : PUnit.{1}) × ℕ) => Type)) (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : (_ : Unit) × ℕ) × Type) × ℕ) × (Fin (ρ.fst (β := fun (ρ : (_ : (_ : Unit) × ℕ) × Type) => ℕ).fst
                                                                    (β := fun (ρ : (_ : Unit) × ℕ) => Type).snd (β := fun (ρ : Unit) => ℕ)) → ρ.fst (β := fun (ρ : (_ : (_ : Unit) × ℕ) × Type) => ℕ).snd (β := fun (ρ : (_ : Unit) × ℕ) =>
                                                                    Type))) => ρ.fst (β := fun (ρ : (_ : (_ : (_ : Unit) × ℕ) × Type) × ℕ) => Fin (ρ.fst (β := fun (ρ : (_ : (_ : Unit) × ℕ) × Type) => ℕ).fst (β := fun (ρ : (_ : Unit) × ℕ) =>
                                                                    Type).snd (β := fun (ρ : Unit) => ℕ)) → ρ.fst (β := fun (ρ : (_ : (_ : Unit) × ℕ) × Type) => ℕ).snd (β := fun (ρ : (_ : Unit) × ℕ) => Type)).fst (β := fun
                                                                    (ρ : (_ : (_ : Unit) × ℕ) × Type) => ℕ).snd (β := fun (ρ : (_ : Unit) × ℕ) => Type)) (Sigma.mk (β := fun (ρ : (_ : (_ : (_ : Unit) × ℕ) × Type) × ℕ) => Fin (ρ.fst (β := fun
                                                                    (ρ : (_ : (_ : Unit) × ℕ) × Type) => ℕ).fst (β := fun (ρ : (_ : Unit) × ℕ) => Type).snd (β := fun (ρ : Unit) => ℕ)) → ρ.fst (β := fun (ρ : (_ : (_ : Unit) × ℕ) × Type) =>
                                                                    ℕ).snd (β := fun (ρ : (_ : Unit) × ℕ) => Type)) (Sigma.mk (β := fun (ρ : (_ : (_ : Unit) × ℕ) × Type) => ℕ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℕ) => Type) (Sigma.mk
                                                                    (β := fun (ρ : Unit) => ℕ) () (q4 (q9.run (q14.run (q20.run (q24.run (q33.run i))))))) (q11 (q14.run (q20.run (q24.run (q33.run i)))))) (q2 (q9.run (q14.run (q20.run
                                                                    (q24.run (q33.run i))))))) (q21 (q24.run (q33.run i)))) (q15 (q20.run (q24.run (q33.run i))))))) then Sigma.snd (β := fun
                                                                    (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) => Fin (ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type).snd
                                                                    (β := fun (x : PUnit.{1}) => ℕ)) → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type)) (Sigma.fst (β := fun
                                                                    (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin (ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) =>
                                                                    Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type))) => ρ.fst
                                                                    (β := fun (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) => Fin (ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) =>
                                                                    Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type)).fst (β := fun
                                                                    (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type)) (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : (_ : Unit) × ℕ) × Type) × ℕ) × (Fin
                                                                    (ρ.fst (β := fun (ρ : (_ : (_ : Unit) × ℕ) × Type) => ℕ).fst (β := fun (ρ : (_ : Unit) × ℕ) => Type).snd (β := fun (ρ : Unit) => ℕ)) → ρ.fst (β := fun
                                                                    (ρ : (_ : (_ : Unit) × ℕ) × Type) => ℕ).snd (β := fun (ρ : (_ : Unit) × ℕ) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : (_ : Unit) × ℕ) × Type) × ℕ) => Fin (ρ.fst (β := fun
                                                                    (ρ : (_ : (_ : Unit) × ℕ) × Type) => ℕ).fst (β := fun (ρ : (_ : Unit) × ℕ) => Type).snd (β := fun (ρ : Unit) => ℕ)) → ρ.fst (β := fun (ρ : (_ : (_ : Unit) × ℕ) × Type) =>
                                                                    ℕ).snd (β := fun (ρ : (_ : Unit) × ℕ) => Type)).fst (β := fun (ρ : (_ : (_ : Unit) × ℕ) × Type) => ℕ).snd (β := fun (ρ : (_ : Unit) × ℕ) => Type)) (Sigma.mk (β := fun
                                                                    (ρ : (_ : (_ : (_ : Unit) × ℕ) × Type) × ℕ) => Fin (ρ.fst (β := fun (ρ : (_ : (_ : Unit) × ℕ) × Type) => ℕ).fst (β := fun (ρ : (_ : Unit) × ℕ) => Type).snd (β := fun
                                                                    (ρ : Unit) => ℕ)) → ρ.fst (β := fun (ρ : (_ : (_ : Unit) × ℕ) × Type) => ℕ).snd (β := fun (ρ : (_ : Unit) × ℕ) => Type)) (Sigma.mk (β := fun
                                                                    (ρ : (_ : (_ : Unit) × ℕ) × Type) => ℕ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℕ) => Type) (Sigma.mk (β := fun (ρ : Unit) => ℕ) () (q4 (q9.run (q14.run (q20.run (q24.run
                                                                    (q33.run i))))))) (q11 (q14.run (q20.run (q24.run (q33.run i)))))) (q2 (q9.run (q14.run (q20.run (q24.run (q33.run i))))))) (q21 (q24.run (q33.run i)))) (q15 (q20.run
                                                                    (q24.run (q33.run i)))))) i_1 else Sigma.snd (β := fun (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin (ρ.fst (β := fun
                                                                    (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ρ.fst (β := fun
                                                                    (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) => Fin
                                                                    (ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ρ.fst (β := fun
                                                                    (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type)).fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ).snd (β := fun
                                                                    (x : (_ : PUnit.{1}) × ℕ) => Type)) (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : (_ : Unit) × ℕ) × Type) × ℕ) × (Fin (ρ.fst (β := fun (ρ : (_ : (_ : Unit) × ℕ) × Type) => ℕ).fst
                                                                    (β := fun (ρ : (_ : Unit) × ℕ) => Type).snd (β := fun (ρ : Unit) => ℕ)) → ρ.fst (β := fun (ρ : (_ : (_ : Unit) × ℕ) × Type) => ℕ).snd (β := fun (ρ : (_ : Unit) × ℕ) =>
                                                                    Type))) => ρ.fst (β := fun (ρ : (_ : (_ : (_ : Unit) × ℕ) × Type) × ℕ) => Fin (ρ.fst (β := fun (ρ : (_ : (_ : Unit) × ℕ) × Type) => ℕ).fst (β := fun (ρ : (_ : Unit) × ℕ) =>
                                                                    Type).snd (β := fun (ρ : Unit) => ℕ)) → ρ.fst (β := fun (ρ : (_ : (_ : Unit) × ℕ) × Type) => ℕ).snd (β := fun (ρ : (_ : Unit) × ℕ) => Type)).fst (β := fun
                                                                    (ρ : (_ : (_ : Unit) × ℕ) × Type) => ℕ).snd (β := fun (ρ : (_ : Unit) × ℕ) => Type)) (Sigma.mk (β := fun (ρ : (_ : (_ : (_ : Unit) × ℕ) × Type) × ℕ) => Fin (ρ.fst (β := fun
                                                                    (ρ : (_ : (_ : Unit) × ℕ) × Type) => ℕ).fst (β := fun (ρ : (_ : Unit) × ℕ) => Type).snd (β := fun (ρ : Unit) => ℕ)) → ρ.fst (β := fun (ρ : (_ : (_ : Unit) × ℕ) × Type) =>
                                                                    ℕ).snd (β := fun (ρ : (_ : Unit) × ℕ) => Type)) (Sigma.mk (β := fun (ρ : (_ : (_ : Unit) × ℕ) × Type) => ℕ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℕ) => Type) (Sigma.mk
                                                                    (β := fun (ρ : Unit) => ℕ) () (q4 (q9.run (q14.run (q20.run (q24.run (q33.run i))))))) (q11 (q14.run (q20.run (q24.run (q33.run i)))))) (q2 (q9.run (q14.run (q20.run
                                                                    (q24.run (q33.run i))))))) (q21 (q24.run (q33.run i)))) (q15 (q20.run (q24.run (q33.run i)))))) ∧ Eq (α := Sigma.snd (β := fun (ρ : Unit) => Type) (Sigma.fst (β := fun
                                                                    (ρ : (_ : Unit) × Type) => ℕ) (Sigma.fst (β := fun (ρ : (_ : (_ : Unit) × Type) × ℕ) => ℕ) (Sigma.fst (β := fun (ρ : (_ : (_ : (_ : Unit) × Type) × ℕ) × ℕ) => Fin (ρ.snd
                                                                    (β := fun (ρ : (_ : (_ : Unit) × Type) × ℕ) => ℕ)) → ρ.fst (β := fun (ρ : (_ : (_ : Unit) × Type) × ℕ) => ℕ).fst (β := fun (ρ : (_ : Unit) × Type) => ℕ).snd (β := fun
                                                                    (ρ : Unit) => Type)) (Sigma.fst (β := fun (ρ : (ρ : (_ : (_ : (_ : Unit) × Type) × ℕ) × ℕ) × (Fin (ρ.snd (β := fun (ρ : (_ : (_ : Unit) × Type) × ℕ) => ℕ)) → ρ.fst
                                                                    (β := fun (ρ : (_ : (_ : Unit) × Type) × ℕ) => ℕ).fst (β := fun (ρ : (_ : Unit) × Type) => ℕ).snd (β := fun (ρ : Unit) => Type))) => ρ.fst (β := fun
                                                                    (ρ : (_ : (_ : (_ : Unit) × Type) × ℕ) × ℕ) => Fin (ρ.snd (β := fun (ρ : (_ : (_ : Unit) × Type) × ℕ) => ℕ)) → ρ.fst (β := fun (ρ : (_ : (_ : Unit) × Type) × ℕ) => ℕ).fst
                                                                    (β := fun (ρ : (_ : Unit) × Type) => ℕ).snd (β := fun (ρ : Unit) => Type)).fst (β := fun (ρ : (_ : (_ : Unit) × Type) × ℕ) => ℕ).fst (β := fun (ρ : (_ : Unit) × Type) =>
                                                                    ℕ).snd (β := fun (ρ : Unit) => Type)) (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (Fin (ρ.snd (β := fun
                                                                    (x : (_ : (_ : PUnit.{1}) × Type) × ℕ) => ℕ)) → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × Type) × ℕ) => ℕ).fst (β := fun (x : (_ : PUnit.{1}) × Type) => ℕ).snd (β := fun
                                                                    (x : PUnit.{1}) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) => Fin (ρ.snd (β := fun (x : (_ : (_ : PUnit.{1}) × Type) × ℕ) => ℕ)) → ρ.fst
                                                                    (β := fun (x : (_ : (_ : PUnit.{1}) × Type) × ℕ) => ℕ).fst (β := fun (x : (_ : PUnit.{1}) × Type) => ℕ).snd (β := fun (x : PUnit.{1}) => Type)).fst (β := fun
                                                                    (x : (_ : (_ : PUnit.{1}) × Type) × ℕ) => ℕ).fst (β := fun (x : (_ : PUnit.{1}) × Type) => ℕ).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun
                                                                    (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) => Fin (ρ.snd (β := fun (x : (_ : (_ : PUnit.{1}) × Type) × ℕ) => ℕ)) → ρ.fst (β := fun
                                                                    (x : (_ : (_ : PUnit.{1}) × Type) × ℕ) => ℕ).fst (β := fun (x : (_ : PUnit.{1}) × Type) => ℕ).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun
                                                                    (x : (_ : (_ : PUnit.{1}) × Type) × ℕ) => ℕ) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => ℕ) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (q11 (q14.run
                                                                    (q20.run (q24.run (q33.run i)))))) (q2 (q9.run (q14.run (q20.run (q24.run (q33.run i))))))) (q4 (q9.run (q14.run (q20.run (q24.run (q33.run i))))))) fun (i_1 : Fin
                                                                    (Sigma.snd (β := fun (x : (_ : (_ : PUnit.{1}) × Type) × ℕ) => ℕ) (Sigma.mk (β := fun (x : (_ : (_ : PUnit.{1}) × Type) × ℕ) => ℕ) (Sigma.mk (β := fun
                                                                    (x : (_ : PUnit.{1}) × Type) => ℕ) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (q11 (q14.run (q20.run (q24.run (q33.run i)))))) (q2 (q9.run (q14.run (q20.run
                                                                    (q24.run (q33.run i))))))) (q4 (q9.run (q14.run (q20.run (q24.run (q33.run i))))))))) => if i_1.val < q2 (q9.run (q14.run (q20.run (q24.run (q33.run i))))) + OfNat.ofNat
                                                                    (nat_lit 1) then q34 i i_1 else q15 (q20.run (q24.run (q33.run i)))) (q15 (q20.run (q24.run (q33.run i)))))))))) (if h : LT.lt (α := ℕ) (Sigma.snd (β := fun
                                                                    (ρ : (_ : Unit) × Type) => ℕ) (Sigma.fst (β := fun (ρ : (_ : (_ : Unit) × Type) × ℕ) => ℕ) (Sigma.fst (β := fun (ρ : (_ : (_ : (_ : Unit) × Type) × ℕ) × ℕ) => Fin (ρ.snd
                                                                    (β := fun (ρ : (_ : (_ : Unit) × Type) × ℕ) => ℕ)) → ρ.fst (β := fun (ρ : (_ : (_ : Unit) × Type) × ℕ) => ℕ).fst (β := fun (ρ : (_ : Unit) × Type) => ℕ).snd (β := fun
                                                                    (ρ : Unit) => Type)) (Sigma.fst (β := fun (ρ : (ρ : (_ : (_ : (_ : Unit) × Type) × ℕ) × ℕ) × (Fin (ρ.snd (β := fun (ρ : (_ : (_ : Unit) × Type) × ℕ) => ℕ)) → ρ.fst
                                                                    (β := fun (ρ : (_ : (_ : Unit) × Type) × ℕ) => ℕ).fst (β := fun (ρ : (_ : Unit) × Type) => ℕ).snd (β := fun (ρ : Unit) => Type))) => ρ.fst (β := fun
                                                                    (ρ : (_ : (_ : (_ : Unit) × Type) × ℕ) × ℕ) => Fin (ρ.snd (β := fun (ρ : (_ : (_ : Unit) × Type) × ℕ) => ℕ)) → ρ.fst (β := fun (ρ : (_ : (_ : Unit) × Type) × ℕ) => ℕ).fst
                                                                    (β := fun (ρ : (_ : Unit) × Type) => ℕ).snd (β := fun (ρ : Unit) => Type)).fst (β := fun (ρ : (_ : (_ : Unit) × Type) × ℕ) => ℕ).fst (β := fun (ρ : (_ : Unit) × Type) =>
                                                                    ℕ).snd (β := fun (ρ : Unit) => Type)) (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (Fin (ρ.snd (β := fun
                                                                    (x : (_ : (_ : PUnit.{1}) × Type) × ℕ) => ℕ)) → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × Type) × ℕ) => ℕ).fst (β := fun (x : (_ : PUnit.{1}) × Type) => ℕ).snd (β := fun
                                                                    (x : PUnit.{1}) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) => Fin (ρ.snd (β := fun (x : (_ : (_ : PUnit.{1}) × Type) × ℕ) => ℕ)) → ρ.fst
                                                                    (β := fun (x : (_ : (_ : PUnit.{1}) × Type) × ℕ) => ℕ).fst (β := fun (x : (_ : PUnit.{1}) × Type) => ℕ).snd (β := fun (x : PUnit.{1}) => Type)).fst (β := fun
                                                                    (x : (_ : (_ : PUnit.{1}) × Type) × ℕ) => ℕ).fst (β := fun (x : (_ : PUnit.{1}) × Type) => ℕ).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun
                                                                    (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) => Fin (ρ.snd (β := fun (x : (_ : (_ : PUnit.{1}) × Type) × ℕ) => ℕ)) → ρ.fst (β := fun
                                                                    (x : (_ : (_ : PUnit.{1}) × Type) × ℕ) => ℕ).fst (β := fun (x : (_ : PUnit.{1}) × Type) => ℕ).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun
                                                                    (x : (_ : (_ : PUnit.{1}) × Type) × ℕ) => ℕ) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => ℕ) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (q11 (q14.run
                                                                    (q20.run (q24.run (q33.run i)))))) (q2 (q9.run (q14.run (q20.run (q24.run (q33.run i))))))) (q4 (q9.run (q14.run (q20.run (q24.run (q33.run i))))))) fun (i_1 : Fin
                                                                    (Sigma.snd (β := fun (x : (_ : (_ : PUnit.{1}) × Type) × ℕ) => ℕ) (Sigma.mk (β := fun (x : (_ : (_ : PUnit.{1}) × Type) × ℕ) => ℕ) (Sigma.mk (β := fun
                                                                    (x : (_ : PUnit.{1}) × Type) => ℕ) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (q11 (q14.run (q20.run (q24.run (q33.run i)))))) (q2 (q9.run (q14.run (q20.run
                                                                    (q24.run (q33.run i))))))) (q4 (q9.run (q14.run (q20.run (q24.run (q33.run i))))))))) => if i_1.val < q2 (q9.run (q14.run (q20.run (q24.run (q33.run i))))) + OfNat.ofNat
                                                                    (nat_lit 1) then q34 i i_1 else q15 (q20.run (q24.run (q33.run i)))) (q15 (q20.run (q24.run (q33.run i)))))))) : ℕ) (Sigma.snd (β := fun
                                                                    (ρ : (_ : (_ : Unit) × Type) × ℕ) => ℕ) (Sigma.fst (β := fun (ρ : (_ : (_ : (_ : Unit) × Type) × ℕ) × ℕ) => Fin (ρ.snd (β := fun (ρ : (_ : (_ : Unit) × Type) × ℕ) =>
                                                                    ℕ)) → ρ.fst (β := fun (ρ : (_ : (_ : Unit) × Type) × ℕ) => ℕ).fst (β := fun (ρ : (_ : Unit) × Type) => ℕ).snd (β := fun (ρ : Unit) => Type)) (Sigma.fst (β := fun
                                                                    (ρ : (ρ : (_ : (_ : (_ : Unit) × Type) × ℕ) × ℕ) × (Fin (ρ.snd (β := fun (ρ : (_ : (_ : Unit) × Type) × ℕ) => ℕ)) → ρ.fst (β := fun (ρ : (_ : (_ : Unit) × Type) × ℕ) =>
                                                                    ℕ).fst (β := fun (ρ : (_ : Unit) × Type) => ℕ).snd (β := fun (ρ : Unit) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : (_ : Unit) × Type) × ℕ) × ℕ) => Fin (ρ.snd (β := fun
                                                                    (ρ : (_ : (_ : Unit) × Type) × ℕ) => ℕ)) → ρ.fst (β := fun (ρ : (_ : (_ : Unit) × Type) × ℕ) => ℕ).fst (β := fun (ρ : (_ : Unit) × Type) => ℕ).snd (β := fun (ρ : Unit) =>
                                                                    Type)).fst (β := fun (ρ : (_ : (_ : Unit) × Type) × ℕ) => ℕ).fst (β := fun (ρ : (_ : Unit) × Type) => ℕ).snd (β := fun (ρ : Unit) => Type)) (Sigma.mk (β := fun
                                                                    (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (Fin (ρ.snd (β := fun (x : (_ : (_ : PUnit.{1}) × Type) × ℕ) => ℕ)) → ρ.fst (β := fun
                                                                    (x : (_ : (_ : PUnit.{1}) × Type) × ℕ) => ℕ).fst (β := fun (x : (_ : PUnit.{1}) × Type) => ℕ).snd (β := fun (x : PUnit.{1}) => Type))) => ρ.fst (β := fun
                                                                    (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) => Fin (ρ.snd (β := fun (x : (_ : (_ : PUnit.{1}) × Type) × ℕ) => ℕ)) → ρ.fst (β := fun
                                                                    (x : (_ : (_ : PUnit.{1}) × Type) × ℕ) => ℕ).fst (β := fun (x : (_ : PUnit.{1}) × Type) => ℕ).snd (β := fun (x : PUnit.{1}) => Type)).fst (β := fun
                                                                    (x : (_ : (_ : PUnit.{1}) × Type) × ℕ) => ℕ).fst (β := fun (x : (_ : PUnit.{1}) × Type) => ℕ).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun
                                                                    (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) => Fin (ρ.snd (β := fun (x : (_ : (_ : PUnit.{1}) × Type) × ℕ) => ℕ)) → ρ.fst (β := fun
                                                                    (x : (_ : (_ : PUnit.{1}) × Type) × ℕ) => ℕ).fst (β := fun (x : (_ : PUnit.{1}) × Type) => ℕ).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun
                                                                    (x : (_ : (_ : PUnit.{1}) × Type) × ℕ) => ℕ) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => ℕ) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (q11 (q14.run
                                                                    (q20.run (q24.run (q33.run i)))))) (q2 (q9.run (q14.run (q20.run (q24.run (q33.run i))))))) (q4 (q9.run (q14.run (q20.run (q24.run (q33.run i))))))) fun (i_1 : Fin
                                                                    (Sigma.snd (β := fun (x : (_ : (_ : PUnit.{1}) × Type) × ℕ) => ℕ) (Sigma.mk (β := fun (x : (_ : (_ : PUnit.{1}) × Type) × ℕ) => ℕ) (Sigma.mk (β := fun
                                                                    (x : (_ : PUnit.{1}) × Type) => ℕ) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (q11 (q14.run (q20.run (q24.run (q33.run i)))))) (q2 (q9.run (q14.run (q20.run
                                                                    (q24.run (q33.run i))))))) (q4 (q9.run (q14.run (q20.run (q24.run (q33.run i))))))))) => if i_1.val < q2 (q9.run (q14.run (q20.run (q24.run (q33.run i))))) + OfNat.ofNat
                                                                    (nat_lit 1) then q34 i i_1 else q15 (q20.run (q24.run (q33.run i)))) (q15 (q20.run (q24.run (q33.run i))))))) : ℕ) then Sigma.snd (β := fun
                                                                    (ρ : (_ : (_ : (_ : Unit) × Type) × ℕ) × ℕ) => Fin (ρ.snd (β := fun (ρ : (_ : (_ : Unit) × Type) × ℕ) => ℕ)) → ρ.fst (β := fun (ρ : (_ : (_ : Unit) × Type) × ℕ) => ℕ).fst
                                                                    (β := fun (ρ : (_ : Unit) × Type) => ℕ).snd (β := fun (ρ : Unit) => Type)) (Sigma.fst (β := fun (ρ : (ρ : (_ : (_ : (_ : Unit) × Type) × ℕ) × ℕ) × (Fin (ρ.snd (β := fun
                                                                    (ρ : (_ : (_ : Unit) × Type) × ℕ) => ℕ)) → ρ.fst (β := fun (ρ : (_ : (_ : Unit) × Type) × ℕ) => ℕ).fst (β := fun (ρ : (_ : Unit) × Type) => ℕ).snd (β := fun (ρ : Unit) =>
                                                                    Type))) => ρ.fst (β := fun (ρ : (_ : (_ : (_ : Unit) × Type) × ℕ) × ℕ) => Fin (ρ.snd (β := fun (ρ : (_ : (_ : Unit) × Type) × ℕ) => ℕ)) → ρ.fst (β := fun
                                                                    (ρ : (_ : (_ : Unit) × Type) × ℕ) => ℕ).fst (β := fun (ρ : (_ : Unit) × Type) => ℕ).snd (β := fun (ρ : Unit) => Type)).fst (β := fun (ρ : (_ : (_ : Unit) × Type) × ℕ) =>
                                                                    ℕ).fst (β := fun (ρ : (_ : Unit) × Type) => ℕ).snd (β := fun (ρ : Unit) => Type)) (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (Fin (ρ.snd
                                                                    (β := fun (x : (_ : (_ : PUnit.{1}) × Type) × ℕ) => ℕ)) → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × Type) × ℕ) => ℕ).fst (β := fun (x : (_ : PUnit.{1}) × Type) => ℕ).snd
                                                                    (β := fun (x : PUnit.{1}) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) => Fin (ρ.snd (β := fun (x : (_ : (_ : PUnit.{1}) × Type) × ℕ) =>
                                                                    ℕ)) → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × Type) × ℕ) => ℕ).fst (β := fun (x : (_ : PUnit.{1}) × Type) => ℕ).snd (β := fun (x : PUnit.{1}) => Type)).fst (β := fun
                                                                    (x : (_ : (_ : PUnit.{1}) × Type) × ℕ) => ℕ).fst (β := fun (x : (_ : PUnit.{1}) × Type) => ℕ).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun
                                                                    (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) => Fin (ρ.snd (β := fun (x : (_ : (_ : PUnit.{1}) × Type) × ℕ) => ℕ)) → ρ.fst (β := fun
                                                                    (x : (_ : (_ : PUnit.{1}) × Type) × ℕ) => ℕ).fst (β := fun (x : (_ : PUnit.{1}) × Type) => ℕ).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun
                                                                    (x : (_ : (_ : PUnit.{1}) × Type) × ℕ) => ℕ) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => ℕ) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (q11 (q14.run
                                                                    (q20.run (q24.run (q33.run i)))))) (q2 (q9.run (q14.run (q20.run (q24.run (q33.run i))))))) (q4 (q9.run (q14.run (q20.run (q24.run (q33.run i))))))) fun (i_1 : Fin
                                                                    (Sigma.snd (β := fun (x : (_ : (_ : PUnit.{1}) × Type) × ℕ) => ℕ) (Sigma.mk (β := fun (x : (_ : (_ : PUnit.{1}) × Type) × ℕ) => ℕ) (Sigma.mk (β := fun
                                                                    (x : (_ : PUnit.{1}) × Type) => ℕ) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (q11 (q14.run (q20.run (q24.run (q33.run i)))))) (q2 (q9.run (q14.run (q20.run
                                                                    (q24.run (q33.run i))))))) (q4 (q9.run (q14.run (q20.run (q24.run (q33.run i))))))))) => if i_1.val < q2 (q9.run (q14.run (q20.run (q24.run (q33.run i))))) + OfNat.ofNat
                                                                    (nat_lit 1) then q34 i i_1 else q15 (q20.run (q24.run (q33.run i)))) (q15 (q20.run (q24.run (q33.run i)))))) ⟨Sigma.snd (β := fun (ρ : (_ : Unit) × Type) => ℕ) (Sigma.fst
                                                                    (β := fun (ρ : (_ : (_ : Unit) × Type) × ℕ) => ℕ) (Sigma.fst (β := fun (ρ : (_ : (_ : (_ : Unit) × Type) × ℕ) × ℕ) => Fin (ρ.snd (β := fun
                                                                    (ρ : (_ : (_ : Unit) × Type) × ℕ) => ℕ)) → ρ.fst (β := fun (ρ : (_ : (_ : Unit) × Type) × ℕ) => ℕ).fst (β := fun (ρ : (_ : Unit) × Type) => ℕ).snd (β := fun (ρ : Unit) =>
                                                                    Type)) (Sigma.fst (β := fun (ρ : (ρ : (_ : (_ : (_ : Unit) × Type) × ℕ) × ℕ) × (Fin (ρ.snd (β := fun (ρ : (_ : (_ : Unit) × Type) × ℕ) => ℕ)) → ρ.fst (β := fun
                                                                    (ρ : (_ : (_ : Unit) × Type) × ℕ) => ℕ).fst (β := fun (ρ : (_ : Unit) × Type) => ℕ).snd (β := fun (ρ : Unit) => Type))) => ρ.fst (β := fun
                                                                    (ρ : (_ : (_ : (_ : Unit) × Type) × ℕ) × ℕ) => Fin (ρ.snd (β := fun (ρ : (_ : (_ : Unit) × Type) × ℕ) => ℕ)) → ρ.fst (β := fun (ρ : (_ : (_ : Unit) × Type) × ℕ) => ℕ).fst
                                                                    (β := fun (ρ : (_ : Unit) × Type) => ℕ).snd (β := fun (ρ : Unit) => Type)).fst (β := fun (ρ : (_ : (_ : Unit) × Type) × ℕ) => ℕ).fst (β := fun (ρ : (_ : Unit) × Type) =>
                                                                    ℕ).snd (β := fun (ρ : Unit) => Type)) (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (Fin (ρ.snd (β := fun
                                                                    (x : (_ : (_ : PUnit.{1}) × Type) × ℕ) => ℕ)) → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × Type) × ℕ) => ℕ).fst (β := fun (x : (_ : PUnit.{1}) × Type) => ℕ).snd (β := fun
                                                                    (x : PUnit.{1}) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) => Fin (ρ.snd (β := fun (x : (_ : (_ : PUnit.{1}) × Type) × ℕ) => ℕ)) → ρ.fst
                                                                    (β := fun (x : (_ : (_ : PUnit.{1}) × Type) × ℕ) => ℕ).fst (β := fun (x : (_ : PUnit.{1}) × Type) => ℕ).snd (β := fun (x : PUnit.{1}) => Type)).fst (β := fun
                                                                    (x : (_ : (_ : PUnit.{1}) × Type) × ℕ) => ℕ).fst (β := fun (x : (_ : PUnit.{1}) × Type) => ℕ).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun
                                                                    (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) => Fin (ρ.snd (β := fun (x : (_ : (_ : PUnit.{1}) × Type) × ℕ) => ℕ)) → ρ.fst (β := fun
                                                                    (x : (_ : (_ : PUnit.{1}) × Type) × ℕ) => ℕ).fst (β := fun (x : (_ : PUnit.{1}) × Type) => ℕ).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun
                                                                    (x : (_ : (_ : PUnit.{1}) × Type) × ℕ) => ℕ) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => ℕ) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (q11 (q14.run
                                                                    (q20.run (q24.run (q33.run i)))))) (q2 (q9.run (q14.run (q20.run (q24.run (q33.run i))))))) (q4 (q9.run (q14.run (q20.run (q24.run (q33.run i))))))) fun (i_1 : Fin
                                                                    (Sigma.snd (β := fun (x : (_ : (_ : PUnit.{1}) × Type) × ℕ) => ℕ) (Sigma.mk (β := fun (x : (_ : (_ : PUnit.{1}) × Type) × ℕ) => ℕ) (Sigma.mk (β := fun
                                                                    (x : (_ : PUnit.{1}) × Type) => ℕ) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (q11 (q14.run (q20.run (q24.run (q33.run i)))))) (q2 (q9.run (q14.run (q20.run
                                                                    (q24.run (q33.run i))))))) (q4 (q9.run (q14.run (q20.run (q24.run (q33.run i))))))))) => if i_1.val < q2 (q9.run (q14.run (q20.run (q24.run (q33.run i))))) + OfNat.ofNat
                                                                    (nat_lit 1) then q34 i i_1 else q15 (q20.run (q24.run (q33.run i)))) (q15 (q20.run (q24.run (q33.run i)))))))), h⟩ else Sigma.snd (β := fun
                                                                    (ρ : (ρ : (_ : (_ : (_ : Unit) × Type) × ℕ) × ℕ) × (Fin (ρ.snd (β := fun (ρ : (_ : (_ : Unit) × Type) × ℕ) => ℕ)) → ρ.fst (β := fun (ρ : (_ : (_ : Unit) × Type) × ℕ) =>
                                                                    ℕ).fst (β := fun (ρ : (_ : Unit) × Type) => ℕ).snd (β := fun (ρ : Unit) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : (_ : Unit) × Type) × ℕ) × ℕ) => Fin (ρ.snd (β := fun
                                                                    (ρ : (_ : (_ : Unit) × Type) × ℕ) => ℕ)) → ρ.fst (β := fun (ρ : (_ : (_ : Unit) × Type) × ℕ) => ℕ).fst (β := fun (ρ : (_ : Unit) × Type) => ℕ).snd (β := fun (ρ : Unit) =>
                                                                    Type)).fst (β := fun (ρ : (_ : (_ : Unit) × Type) × ℕ) => ℕ).fst (β := fun (ρ : (_ : Unit) × Type) => ℕ).snd (β := fun (ρ : Unit) => Type)) (Sigma.mk (β := fun
                                                                    (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (Fin (ρ.snd (β := fun (x : (_ : (_ : PUnit.{1}) × Type) × ℕ) => ℕ)) → ρ.fst (β := fun
                                                                    (x : (_ : (_ : PUnit.{1}) × Type) × ℕ) => ℕ).fst (β := fun (x : (_ : PUnit.{1}) × Type) => ℕ).snd (β := fun (x : PUnit.{1}) => Type))) => ρ.fst (β := fun
                                                                    (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) => Fin (ρ.snd (β := fun (x : (_ : (_ : PUnit.{1}) × Type) × ℕ) => ℕ)) → ρ.fst (β := fun
                                                                    (x : (_ : (_ : PUnit.{1}) × Type) × ℕ) => ℕ).fst (β := fun (x : (_ : PUnit.{1}) × Type) => ℕ).snd (β := fun (x : PUnit.{1}) => Type)).fst (β := fun
                                                                    (x : (_ : (_ : PUnit.{1}) × Type) × ℕ) => ℕ).fst (β := fun (x : (_ : PUnit.{1}) × Type) => ℕ).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun
                                                                    (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) => Fin (ρ.snd (β := fun (x : (_ : (_ : PUnit.{1}) × Type) × ℕ) => ℕ)) → ρ.fst (β := fun
                                                                    (x : (_ : (_ : PUnit.{1}) × Type) × ℕ) => ℕ).fst (β := fun (x : (_ : PUnit.{1}) × Type) => ℕ).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun
                                                                    (x : (_ : (_ : PUnit.{1}) × Type) × ℕ) => ℕ) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => ℕ) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (q11 (q14.run
                                                                    (q20.run (q24.run (q33.run i)))))) (q2 (q9.run (q14.run (q20.run (q24.run (q33.run i))))))) (q4 (q9.run (q14.run (q20.run (q24.run (q33.run i))))))) fun (i_1 : Fin
                                                                    (Sigma.snd (β := fun (x : (_ : (_ : PUnit.{1}) × Type) × ℕ) => ℕ) (Sigma.mk (β := fun (x : (_ : (_ : PUnit.{1}) × Type) × ℕ) => ℕ) (Sigma.mk (β := fun
                                                                    (x : (_ : PUnit.{1}) × Type) => ℕ) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (q11 (q14.run (q20.run (q24.run (q33.run i)))))) (q2 (q9.run (q14.run (q20.run
                                                                    (q24.run (q33.run i))))))) (q4 (q9.run (q14.run (q20.run (q24.run (q33.run i))))))))) => if i_1.val < q2 (q9.run (q14.run (q20.run (q24.run (q33.run i))))) + OfNat.ofNat
                                                                    (nat_lit 1) then q34 i i_1 else q15 (q20.run (q24.run (q33.run i)))) (q15 (q20.run (q24.run (q33.run i)))))) (q25 (q33.run i))) := (fun (q32 : NSA.Obj.El q23)
        (q33 : Reidx q24.stage) (q34 : (i : ShelfModel.Sample) → Fin (q4 (q9.run (q14.run (q20.run (q24.run (q33.run i)))))) → q11 (q14.run (q20.run (q24.run (q33.run i))))) (q35 : Rep q33.stage q32 q34) => let q50 := (keep k q49 q32 :);
        have q70 := (fun (q36 : ShelfModel.Stage) => have q68 := (fun (q37 : ShelfModel.Sample → ℕ) (q38 : Rep q36 t q37) => have q66 := (fun (q39 : ShelfModel.Sample → ℕ) (q40 : Rep q36 n q39) => have q43 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ n _ q39 (@Transfer.Prog.models_empty q36) q40 :); have q64 := (fun (q41 : ShelfModel.Sample → Type) (q42 : Rep q36 K q41) => have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ K _ q41 q43 q42 :);
        have q45 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.1.2 → ρ.2) _ _ q44 :); have q63 := (fun (q46 : Reidx q36) (q47 : (i : ShelfModel.Sample) → Fin (q39 (q46.run i)) → q41 (q46.run i)) (q48 : Rep q46.stage q50 q47) =>
        have q61 := (fun (q51 : Reidx q46.stage) (q52 : (i : ShelfModel.Sample) → q41 (q46.run (q51.run i))) (q53 : Rep q51.stage k q52) => have q54 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q39 (q46.run
        (q51.run i))) (@Transfer.Prog.models_empty q51.stage) (Rep.reidx (Rep.reidx q40 q46) q51) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ K _ (fun i => q41 (q46.run (q51.run i))) q54 (Rep.reidx
        (Rep.reidx q42 q46) q51) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q37 (q46.run (q51.run i))) q55 (Rep.reidx (Rep.reidx q38 q46) q51) :); have q57 := (Transfer.Prog.models_push _ (fun ρ =>
        Fin ρ.1.1.2 → ρ.1.2) q23 _ q50 _ (fun i => q47 (q51.run i)) q56 (Rep.reidx q48 q51) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) K _ k _ q52 q57 q53 :); have q59 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fin ρ.1.2 → ρ.2) _ _ q55 :); have q60 := (@Transfer.Prog.fits q51.stage ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2)) × ρ.1.1.2) (fun ρ => Fin ρ.1.1.1.1.2 → ρ.1.1.1.2) (fun ρ i =>
        if i.val < ρ.1.1.2 then ρ.1.2 i else ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2)) (fun ρ => ρ.1.1.2) K (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) (fun ρ =>
        Fin ρ.1.1.2 → ρ.1.2) q23 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) q13 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
        (fixed ℕ) Transfer.Prog.empty n) K) t) q50) k) q23 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q39 (q46.run (q51.run i))⟩, q41 (q46.run (q51.run i))⟩, q37 (q46.run (q51.run i))⟩, q47 (q51.run i)⟩, q52 i⟩) q58 q59 :);
        (Transfer.doneBase q51.stage _ q60 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q42 q46) q61 :) :); (Transfer.discharge _ _ q23 _ _ q45 q63 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q36 (Type 1) Type) q64 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q36 Type ℕ) q66 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q36 Type ℕ) q68 :) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i =>
        q4 (q9.run (q14.run (q20.run (q24.run (q33.run i)))))) (@Transfer.Prog.models_empty q33.stage) (@Rep.reidx _ _ _ n _ q28 q33) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ K _ (fun i => q11 (q14.run (q20.run
        (q24.run (q33.run i))))) q72 (Rep.reidx q27 q33) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q2 (q9.run (q14.run (q20.run (q24.run (q33.run i)))))) q73 (Rep.reidx q71 q33) :);
        have q107 := (fun (q75 : ShelfModel.Stage) => have q105 := (fun (q76 : ShelfModel.Sample → ℕ) (q77 : Rep q75 q49 q76) => have q103 := (fun (q78 : ShelfModel.Sample → ℕ) (q79 : Rep q75 n q78) =>
        have q82 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q78 (@Transfer.Prog.models_empty q75) q79 :); have q101 := (fun (q80 : ShelfModel.Sample → Type) (q81 : Rep q75 K q80) => have q83 := (Transfer.Prog.models_push _
        (fun ρ => Type) q13 _ K _ q80 q82 q81 :); have q84 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.1.2 → ρ.2) _ _ q83 :); have q100 := (fun (q85 : Reidx q75) (q86 : (i : ShelfModel.Sample) → Fin (q78 (q85.run i)) → q80 (q85.run i))
        (q87 : Rep q85.stage q32 q86) => have q98 := (fun (q88 : Reidx q85.stage) (q89 : (i : ShelfModel.Sample) → q80 (q85.run (q88.run i))) (q90 : Rep q88.stage k q89) => have q91 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ n _ (fun i => q78 (q85.run (q88.run i))) (@Transfer.Prog.models_empty q88.stage) (Rep.reidx (Rep.reidx q79 q85) q88) :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ K _ (fun i => q80 (q85.run
        (q88.run i))) q91 (Rep.reidx (Rep.reidx q81 q85) q88) :); have q93 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q49 _ (fun i => q76 (q85.run (q88.run i))) q92 (Rep.reidx (Rep.reidx q77 q85) q88) :);
        have q94 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.2 → ρ.1.2) q23 _ q32 _ (fun i => q86 (q88.run i)) q93 (Rep.reidx q87 q88) :); have q95 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) K _ k _ q89 q94 q90 :);
        have q96 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.1.2 → ρ.2) _ _ q92 :); have q97 := (@Transfer.Prog.fits q88.stage ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2)) × ρ.1.1.2) (fun ρ =>
        Fin ρ.1.1.1.1.2 → ρ.1.1.1.2) (fun ρ i => if i.val < ρ.1.1.2 then ρ.1.2 i else ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2)) (fun ρ => ρ.1.1.2) K (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) (fun ρ => Fin ρ.1.1.2 → ρ.1.2) q23 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) q13
        (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) K) q49) q32) k) q23 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q78 (q85.run (q88.run i))⟩, q80 (q85.run (q88.run i))⟩, q76 (q85.run (q88.run i))⟩, q86
        (q88.run i)⟩, q89 i⟩) q95 q96 :); (Transfer.doneBase q88.stage _ q97 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q81 q85) q98 :) :); (Transfer.discharge _ _ q23 _ _ q84 q100 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q75 (Type 1) Type) q101 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q75 Type ℕ) q103 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q75 Type ℕ) q105 :) :);
        have q108 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat t 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ t _ _ (@Transfer.Prog.models_empty q33.stage)
        (Rep.reidx q71 q33)) (@Transfer.tr_std _ ℕ _)) :); have q109 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q49 _ (fun i => q2 (q9.run (q14.run (q20.run (q24.run (q33.run i))))) + 1) q73 q108 :);
        have q110 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.2 → ρ.1.2) q23 _ q32 _ q34 q109 q35 :); have q111 := (Rep.reidx (Rep.reidx (Rep.reidx q16 q20) q24) q33 :); have q112 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) K _ k _ (fun i => q15 (q20.run (q24.run (q33.run i)))) q110 q111 :); have q113 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q107) _ q112 :); have q114 := (@Transfer.Prog.models_push q33.stage
        ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) (fun ρ => Fin ρ.1.1.2 → ρ.1.2) q23 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) q13
        (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) K) t) q50 (fun i => ⟨⟨⟨PUnit.unit, q4 (q9.run (q14.run (q20.run (q24.run (q33.run i)))))⟩, q11 (q14.run (q20.run (q24.run (q33.run i))))⟩, q2 (q9.run
        (q14.run (q20.run (q24.run (q33.run i)))))⟩) (fun i i_1 => if i_1.val < q2 (q9.run (q14.run (q20.run (q24.run (q33.run i))))) + 1 then q34 i i_1 else q15 (q20.run (q24.run (q33.run i)))) q74 q113 :);
        have q115 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) K _ k _ (fun i => q15 (q20.run (q24.run (q33.run i)))) q114 q111 :); have q116 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q70) _ q115 :);
        have q150 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.2 → ρ.1.2) q23 _ w _ (fun i => q21 (q24.run (q33.run i))) q74 (@Rep.reidx _ q23 _ w _ (@Rep.reidx _ q23 _ w q21 q22 q24) q33) :);
        have q151 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) K _ k _ (fun i => q15 (q20.run (q24.run (q33.run i)))) q150 q111 :); have q152 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q149) _ q151 :);
        have q153 := (Transfer.tr_eq _ _ (keep k t q50) (keep k t w) _ _ q116 q152 :); have q185 := (fun (q154 : ShelfModel.Stage) => have q183 := (fun (q155 : ShelfModel.Sample → ℕ) (q156 : Rep q154 t q155) => have q181 := (fun
        (q157 : ShelfModel.Sample → ℕ) (q158 : Rep q154 n q157) => have q161 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q157 (@Transfer.Prog.models_empty q154) q158 :); have q179 := (fun (q159 : ShelfModel.Sample → Type)
        (q160 : Rep q154 K q159) => have q162 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ K _ q159 q161 q160 :); have q163 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.1.2 → ρ.2) _ _ q162 :); have q178 := (fun
        (q164 : Reidx q154) (q165 : (i : ShelfModel.Sample) → Fin (q157 (q164.run i)) → q159 (q164.run i)) (q166 : Rep q164.stage q50 q165) => have q176 := (fun (q167 : Reidx q164.stage) (q168 : (i : ShelfModel.Sample) → q159 (q164.run
        (q167.run i))) (q169 : Rep q167.stage k q168) => have q170 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ K _ (fun i => q159 (q164.run (q167.run i))) (@Transfer.Prog.models_empty q167.stage) (Rep.reidx
        (Rep.reidx q160 q164) q167) :); have q171 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q155 (q164.run (q167.run i))) q170 (Rep.reidx (Rep.reidx q156 q164) q167) :); have q172 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q157 (q164.run (q167.run i))) q171 (Rep.reidx (Rep.reidx q158 q164) q167) :); have q173 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2 → ρ.1.1.2) q23 _ q50 _ (fun i => q165
        (q167.run i)) q172 (Rep.reidx q166 q167) :); have q174 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2) K _ k _ q168 q173 q169 :); have q175 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.1.1.2) (fun ρ =>
        if h : ρ.1.1.1.2 < ρ.1.1.2 then ρ.1.2 ⟨ρ.1.1.1.2, h⟩ else ρ.2) _ K _ q174 (Rep.reidx (Rep.reidx q160 q164) q167) :); (Transfer.doneBase q167.stage _ q175 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q160 q164) q176 :) :);
        (Transfer.discharge _ _ q23 _ _ q163 q178 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q154 (Type 1) Type) q179 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q154 Type ℕ) q181 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q154 Type ℕ) q183 :) :); have q186 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ K _ (fun i => q11 (q14.run (q20.run (q24.run (q33.run i)))))
        (@Transfer.Prog.models_empty q33.stage) (Rep.reidx q27 q33) :); have q187 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q2 (q9.run (q14.run (q20.run (q24.run (q33.run i)))))) q186 (Rep.reidx q71 q33) :);
        have q188 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q9.run (q14.run (q20.run (q24.run (q33.run i)))))) q187 (Rep.reidx q28 q33) :); have q189 := (@Transfer.Prog.models_push q33.stage
        ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) (fun ρ => Fin ρ.2 → ρ.1.1.2) q23 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q13 Transfer.Prog.empty K) t) n) q50 (fun i => ⟨⟨⟨PUnit.unit, q11 (q14.run (q20.run (q24.run (q33.run i))))⟩, q2 (q9.run (q14.run (q20.run (q24.run (q33.run i)))))⟩, q4 (q9.run (q14.run
        (q20.run (q24.run (q33.run i)))))⟩) (fun i i_1 => if i_1.val < q2 (q9.run (q14.run (q20.run (q24.run (q33.run i))))) + 1 then q34 i i_1 else q15 (q20.run (q24.run (q33.run i)))) q188 q113 :);
        have q190 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2) K _ k _ (fun i => q15 (q20.run (q24.run (q33.run i)))) q189 q111 :); have q191 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q185) _ q190 :);
        have q192 := (Transfer.tr_eq _ _ (read k t q50) _ _ _ q191 (Rep.reidx q26 q33) :); (Transfer.tr_and _ _ _ _ q153 q192 :) :); have q194 := (@Transfer.tr_ex q24.stage q23 (fun i => Fin (q4 (q9.run (q14.run (q20.run
        (q24.run i))))) → q11 (q14.run (q20.run (q24.run i)))) (fun u => keep k t (keep k q49 u) = keep k t w ∧ read k t (keep k q49 u) = j) (fun (i : ShelfModel.Sample) (u : Fin (q4 (q9.run (q14.run (q20.run (q24.run i))))) → q11 (q14.run
        (q20.run (q24.run i)))) => (Eq (α := Fin (q4 (q9.run (q14.run (q20.run (q24.run i))))) → q11 (q14.run (q20.run (q24.run i)))) (fun (i_1 : Fin (q4 (q9.run (q14.run (q20.run (q24.run i)))))) => if i_1.val < q2 (q9.run (q14.run
        (q20.run (q24.run i)))) then if i_1.val < q2 (q9.run (q14.run (q20.run (q24.run i)))) + OfNat.ofNat (nat_lit 1) then u i_1 else q15 (q20.run (q24.run i)) else q15 (q20.run (q24.run i))) fun (i_1 : Fin (q4 (q9.run (q14.run (q20.run
        (q24.run i)))))) => if i_1.val < q2 (q9.run (q14.run (q20.run (q24.run i)))) then q21 (q24.run i) i_1 else q15 (q20.run (q24.run i))) ∧ (if h : q2 (q9.run (q14.run (q20.run (q24.run i)))) < q4 (q9.run (q14.run (q20.run
        (q24.run i)))) then if (⟨q2 (q9.run (q14.run (q20.run (q24.run i)))), h⟩ : Fin (q4 (q9.run (q14.run (q20.run (q24.run i)))))).val < q2 (q9.run (q14.run (q20.run (q24.run i)))) + OfNat.ofNat (nat_lit 1) then u ⟨q2 (q9.run (q14.run
        (q20.run (q24.run i)))), h⟩ else q15 (q20.run (q24.run i)) else q15 (q20.run (q24.run i))) = q25 i) q31 q193 :); have q197 := (fun (q195 : ShelfModel.Sample) => @q0 _ _ (q10 (q14.run (q20.run (q24.run q195)))) (q11 (q14.run (q20.run
        (q24.run q195)))) (q15 (q20.run (q24.run q195))) (q21 (q24.run q195)) (q25 q195) :); (Transfer.doneBase q24.stage _ (Transfer.finish _ _ q194 q197) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q12 q14) q20) q199 :) :);
        (Transfer.discharge _ _ q23 _ _ q19 q201 :) :); (Transfer.discharge _ _ _ _ _ q12 q202 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage (Type 1) Type) q203 :) :); (Transfer.dischargeProof _ _ _ h _ q8 q205 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q206 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q208 :)
      exact Transfer.doneClose _ _ q210); clear K n k extend w t h j; intro t n h K k w j)
  refine ⟨fun i => if i.val = t then j else w i, ?_, by simp [h]⟩
  funext i
  by_cases a : i.val < t
  · simp [a,a.ne, show i.val < t+1 by omega]
  · simp [a]

theorem script_bound [h : HFinite K] {u v : ℝˢ}
    (c : (hcard K : ℝˢ) ≤ hexp u) (b : n * u ≤ v) :
    0 ≤ (hcard (Script K n) : ℝˢ) ∧ (hcard (Script K n) : ℝˢ) ≤ hexp v := by
  (suffices q0 : ∀ {x8 : Type}, ∀ [x9 : Finite x8], ∀ {x10 : ℝ}, (Nat.cast (Nat.card x8) ≤ Real.exp x10) → ∀ {x12 : ℕ}, ∀ {x13 : ℝ}, (Nat.cast x12 * x10 ≤ x13) → @And (@LE.le ℝ _ 0 (Nat.cast (Nat.card (Fin x12 → x8)))) (Nat.cast (Nat.card
     (Fin x12 → x8)) ≤ Real.exp x13) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q9 := fixed ℝ
      have q25 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast n) u
      let q36 := Script K n
      have q37 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard q36)
      have q66 := fun (q1 : ShelfModel.Stage) => have q64 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 K q2) => have q4 := (Transfer.tr_fact (IsHFinite K) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ K _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q63 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ K _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 K) _ q10 :);
        have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard K) _ (fun i => Nat.card (q2 (q5.run i))) (@Transfer.Prog.models_empty q5.stage) q11 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast (hcard K)) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ (hnatCast (hcard K)) _ (fun i => Nat.cast (Nat.card (q2 (q5.run i))))
        (@Transfer.Prog.models_empty q5.stage) q13 :); have q61 := (fun (q7 : ShelfModel.Sample → ℝ) (q8 : Rep q5.stage u q7) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ u _ q7 (@Transfer.Prog.models_empty q5.stage) q8 :);
        have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 u) _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ (hexp u) _ (fun i => Real.exp (q7 i)) q14 q16 :); have q18 := (Transfer.Prog.tr_readProp _
        (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q17 :); have q60 := (fun (q19 : Reidx q5.stage) (q20 : ∀ (i : ShelfModel.Sample), Nat.cast (Nat.card (q2 (q5.run (q19.run i)))) ≤ Real.exp (q7 (q19.run i))) => have q58 := (fun
        (q21 : ShelfModel.Sample → ℕ) (q22 : Rep q19.stage n q21) => have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q21 (@Transfer.Prog.models_empty q19.stage) q22 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ (hnatCast n) _ (fun i => Nat.cast (q21 i)) (@Transfer.Prog.models_empty q19.stage) q27 :);
        have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ u _ (fun i => q7 (q19.run i)) q28 (Rep.reidx q8 q19) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ (hnatCast n * u) _ (fun i => Nat.cast (q21 i) * q7
        (q19.run i)) (@Transfer.Prog.models_empty q19.stage) (Transfer.Prog.rep_read _ _ _ _ _ q25 _ q29) :); have q56 := (fun (q23 : ShelfModel.Sample → ℝ) (q24 : Rep q19.stage v q23) => have q31 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q9 _ v _ q23 q30 q24 :); have q32 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q31 :); have q55 := (fun (q33 : Reidx q19.stage) (q34 : ∀ (i : ShelfModel.Sample), Nat.cast (q21 (q33.run i)) * q7 (q19.run
        (q33.run i)) ≤ q23 (q33.run i)) => have q35 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q33.stage) (@Transfer.tr_std q33.stage ℝ 0) :); have q38 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q21 (q33.run i)) (@Transfer.Prog.models_empty q33.stage) (Rep.reidx q22 q33) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ K _ (fun i => q2 (q5.run
        (q19.run (q33.run i)))) q38 (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q19) q33) :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.1.2 → ρ.2) _ _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q36 _ (fun i => Fin (q21 (q33.run i)) → q2 (q5.run (q19.run (q33.run i)))) (@Transfer.Prog.models_empty q33.stage) q40 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 q36) _ q41 :);
        have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard q36) _ (fun i => Nat.card (Fin (q21 (q33.run i)) → q2 (q5.run (q19.run (q33.run i))))) (@Transfer.Prog.models_empty q33.stage) q42 :);
        have q44 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ (hnatCast (hcard q36)) _ (fun i => Nat.cast (Nat.card (Fin (q21 (q33.run i)) → q2 (q5.run (q19.run (q33.run i)))))) q35 (Transfer.Prog.rep_read _ _ _ _ _ q37 _ q43) :);
        have q45 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ v _ (fun i => q23 (q33.run i)) (@Transfer.Prog.models_empty q33.stage) (Rep.reidx q24 q33) :);
        have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 v) _ q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ (hnatCast (hcard q36)) _ (fun i => Nat.cast (Nat.card (Fin (q21 (q33.run i)) → q2 (q5.run (q19.run
        (q33.run i)))))) (@Transfer.Prog.models_empty q33.stage) (Transfer.Prog.rep_read _ _ _ _ _ q37 _ q43) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ (hexp v) _ (fun i => Real.exp (q23 (q33.run i))) q48 q47 :);
        have q50 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q49 :); have q53 := (fun (q51 : ShelfModel.Sample) => @q0 _ (q6 (q19.run (q33.run q51))) _ (q20 (q33.run q51)) _ _ (q34 q51) :); have q54 := (Transfer.finish _ _
        (Transfer.tr_and _ _ _ _ q45 q50) q53 :); (Transfer.doneBase q33.stage _ q54 :) :); (Transfer.dischargeProof _ _ _ b _ q32 q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19.stage Type ℝ) q56 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19.stage Type ℕ) q58 :) :); (Transfer.dischargeProof _ _ _ c _ q18 q60 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5.stage Type ℝ) q61 :) :);
        (Transfer.dischargeProof _ _ _ h _ q4 q63 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q64 :)
      exact Transfer.doneClose _ _ q66); clear K n script_bound h u v c b; intro K h u c n v b)
  simp
  refine le_trans ?_ (Real.exp_le_exp.mpr b)
  rw [Real.exp_nat_mul]
  rw [Nat.card_fun]
  simp
  gcongr

theorem fit [shelf.Small K] : Testable (Script K iterCap) := by
  have := shelf.small_hFinite K
  rw [testable_iff_card]
  have c : (hcard K : ℝˢ) ≤ Cloud 680000000 := by (set_option backward.isDefEq.respectTransparency false in
                                                   rename_i qi1
                                                   let q2 := Cloud 680000000
                                                   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                   let q6 := Cloud 685000000
                                                   have q8 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Cloud_growth _))
                                                     (Tropic.Step.of_zero q5 q6 true q3)
                                                   let q9 := Tropic.Step.one q5
                                                   have q10 := Tropic.Step.cmp_link q5 (Scale.v shelf) q6 q9 (@And.left _ _ shelf_cmp) q8
                                                   let q12 := Tropic.Step.two q5
                                                   let q13 := Tropic.Step.cost q5 (Scale.v shelf)
                                                   have q14 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                   let q15 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q13) fun h => q9) (Tropic.fork q5 2 (fun h => Scale.v shelf) fun h => q2))
                                                                                      (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => hnatCast (hcard K)) fun h => q6) (Tropic.fork q5 6 (fun h => 2) (Tropic.fork q5 7 (fun h =>
                                                     Tropic.Op.sub q5 2 (Scale.v shelf)) fun h => Tropic.Op.sub q5 (hnatCast (hcard K)) q2))) }
                                                   have q16 := Tropic.spot_intro q5 q15 8 (Tropic.Op.sub q5 (hnatCast (hcard K)) q2) 11 rfl rfl
                                                   have q17 := Tropic.spot_intro q5 q15 4 (hnatCast (hcard K)) 11 rfl rfl
                                                   have q18 := Tropic.Lin.radd _ _ _ _ q16 _ _ (Tropic.spot_intro q5 q15 3 q2 11 rfl rfl) _ _ q17 (Tropic.Op.subRow q5 (hnatCast (hcard K)) q2)
                                                   have q19 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzNeg _ _ _ q18)
                                                   have q27 := @Nat.le_of_ble_eq_true (Nat.succ 680000000) 685000000 rfl
                                                   have q28 := @Iff.mp _ (¬Tropic.Cmp q5 q6 q2 q9) (@Iff.refl _) (Cloud_gap q27)
                                                   have q30 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q15 1 q9 11 rfl rfl)
                                                   have q31 := Tropic.Mag.ofUnit _ _ q6 _ (Tropic.Mag.negUnit _ _ _ q30)
                                                   have q32 := Tropic.spot_intro q5 q15 2 (Scale.v shelf) 11 rfl rfl
                                                   have q34 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 1000000000000) q6 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Cloud_growth _)))
                                                   have q35 := Tropic.Mag.ofUnit _ _ (Q 1000000000000) _ (Tropic.Mag.negUnit _ _ _ q30)
                                                   have q38 := fun (q36 : Tropic.Good q5 false false q13) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q36)
                                                   have q43 := fun (q33 : Tropic.Cmp q5 q12 q13 q9) => have q39 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 0 q13 11 rfl rfl) _ _
                                                     (Tropic.spot_intro q5 q15 1 q9 11 rfl rfl) q33 q38 (Tropic.Mag.twoMark q5 (Q 1000000000000)) :); have q40 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q15 0 q13 11 rfl rfl) _
                                                     (Tropic.Mag.plus _ _ _ _ q35 _ q39) (@Tropic.checked q5 q15 _ 11 rfl rfl) :); have q41 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 5 q6 11 rfl rfl) _ _
                                                     (Tropic.spot_intro q5 q15 1 q9 11 rfl rfl) (@And.left _ _ shelf_cmp) q8 q40 :); have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 1 q9 11 rfl rfl) _ _
                                                     (Tropic.spot_intro q5 q15 5 q6 11 rfl rfl) q34 q10 _ q41 (@Tropic.checked q5 q15 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q42 :)
                                                   have q44 := Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q5 q15 0 q13 11 rfl rfl) _ _ q32 (Tropic.Step.cost_ub _ _ q43) q38 (Tropic.Mag.twoMark q5 q6)
                                                   have q46 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzPlus q5 q15 _ (@Tropic.Lin.rscale q5 q15 _ _ (@Tropic.spot_intro q5 q15 6 _ 11 rfl rfl) q9 _
                                                     (Tropic.spot_intro q5 q15 1 q9 11 rfl rfl) 1 2 (@Tropic.Op.castRow q5 2)) _ (@Tropic.Lin.radd q5 q15 _ _ (@Tropic.spot_intro q5 q15 7 _ 11 rfl rfl) _ _ q32 _ _
                                                     (@Tropic.spot_intro q5 q15 6 _ 11 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
                                                   have q47 := Tropic.spot_intro q5 q15 7 (Tropic.Op.sub q5 2 (Scale.v shelf)) 11 rfl rfl
                                                   have q48 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 2 (Scale.v shelf))) (Tropic.Op.leSub q5 2 (Scale.v shelf)) (@Scale.two_le _)
                                                   have q51 := fun (q45 : ¬Tropic.Promo q5 true q9 (Scale.v shelf)) => have q49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))
                                                     (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q32 q45) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q47 q48) :);
                                                     (Tropic.Lin.finish q5 q15 true q9 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q5 q15 1 q9 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                        (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                        (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))))) (Tropic.Lin.plus _ _ _ _ _ q46 _ q49) 1 (@Tropic.checked q5 q15 _ 11 rfl rfl) (Tropic.Step.pos_one q5) :)
                                                   have q52 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q51)
                                                   have q53 := Tropic.Mag.weak _ _ _ _ _ _ q32 _ _ (Tropic.spot_intro q5 q15 1 q9 11 rfl rfl) (@And.right _ _ shelf_cmp) (Tropic.Step.cmp_link _ q12 _ _ q52 q10) (Tropic.Mag.rootMark q5 q6)
                                                   have q54 := Tropic.Mag.plus _ _ _ _ q31 _ (Tropic.Mag.plus _ _ _ _ q44 _ q53)
                                                   have q55 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q15 0 q13 11 rfl rfl) _ q54 (@Tropic.checked q5 q15 _ 11 rfl rfl)
                                                   have q58 := Tropic.checked q5 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap
                                                     (Tropic.Pack.spot (Nat.pow 11 3)))))) 11 rfl rfl
                                                   have q60 := fun (q1 : ¬hnatCast (hcard K) ≤ q2) => have q22 := (fun (q20 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 (hnatCast (hcard K)) q2)) => q1 (@Iff.mpr _ _
                                                     (@Tropic.Op.leSub q5 _ q2) (@Tropic.Step.sign_cover q5 _ q20)) :); have q23 := (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q16 (Classical.byContradiction q22) :); have q26 := (fun
                                                     (q11 : ¬Tropic.Cmp q5 q12 q2 (hnatCast (hcard K))) => have q24 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))
                                                     (Tropic.Lin.ofSmall _ _ true _ true _ _ q17 q11) (Tropic.Pack.spot (Nat.pow 11 8)) q23 :); (Tropic.Lin.finish q5 q15 true q2 true (Tropic.Pack.spot (Nat.pow 11 3))
                                                     (@Tropic.spot_intro q5 _ 3 q2 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.Pack.spot (Nat.pow 11 3)))
                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.spot (Nat.pow 11 8))))
                                                     (Tropic.Lin.plus _ _ _ _ _ q19 _ q24) 0 (@Tropic.checked q5 q15 _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q5 _ q2) (@And.left _ _ (@Cloud_growth _))) :) :);
                                                     have q29 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q26) (Tropic.Step.cmp_z _ _ _ _ q28) :); have q56 := (Tropic.Mag.weak _ _ _ _ _ _ q17 _ _
                                                     (Tropic.spot_intro q5 q15 1 q9 11 rfl rfl) (@Scale.small_mod _ _ qi1) q29 q55 :); have q57 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 3 q2 11 rfl rfl) _ _ q17
                                                     (Classical.byContradiction q26) (Tropic.Step.cmp_z _ _ _ _ q28) (Tropic.Mag.twoMark q5 q6) :); have q59 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 1 q9 11 rfl rfl) _ _
                                                     (Tropic.spot_intro q5 q15 3 q2 11 rfl rfl) q28 q10 _ (Tropic.Mag.plus _ _ _ _ q56 _ q57) q58 :); (Tropic.Mag.finish _ _ q59 :)
                                                   exact Classical.byContradiction q60)
  have b : (iterCap : ℝˢ) * Slack 680000000 ≤ Slack 600000000 := by unfold iterCap; (set_option backward.isDefEq.respectTransparency false in
                                                                                     let q2 : (Hy ℝ) := hnatCast (SlackN 680000000)
                                                                                     let q3 := Slack 680000000
                                                                                     let q4 := q2 * q3
                                                                                     let q5 := Slack 600000000
                                                                                     have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                     let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                                                     let q8 : (Tropic.Basis q7) := { base := 17, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => Tropic.Op.sub q7 q4 q5) fun h => q5)
                                                                                                                       (Tropic.fork q7 2 (fun h => q4) fun h => Tropic.Op.sub q7 q2 q3)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q3)
                                                                                       fun h => q2) (Tropic.fork q7 6 (fun h => Tropic.Step.one q7) fun h => Tropic.Step.cost q7 q3)) }
                                                                                     have q9 := Tropic.spot_intro q7 q8 0 (Tropic.Op.sub q7 q4 q5) 17 rfl rfl
                                                                                     have q10 := Tropic.Lin.radd _ _ _ _ q9 _ _ (Tropic.spot_intro q7 q8 1 q5 17 rfl rfl) _ _ (Tropic.spot_intro q7 q8 2 q4 17 rfl rfl)
                                                                                       (Tropic.Op.subRow q7 q4 q5)
                                                                                     have q11 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzNeg _ _ _ q10)
                                                                                     let q13 := Tropic.Step.two q7
                                                                                     have q14 := Tropic.spot_intro q7 q8 6 (Tropic.Step.one q7) 17 rfl rfl
                                                                                     have q17 := fun (q15 : Tropic.Good q7 false false (Tropic.Step.one q7)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q15)
                                                                                     have q18 := Tropic.Mag.ofUnit _ _ q3 _ (Tropic.Mag.ofOne _ _ _ q14)
                                                                                     have q19 := @Nat.le_of_ble_eq_true (Nat.succ 600000000) 680000000 rfl
                                                                                     have q20 := @Iff.mp _ (¬Tropic.Cmp q7 q3 q5 (Tropic.Step.one q7)) (@Iff.refl _) (Slack_gap q19)
                                                                                     have q23 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q8 7 _ 17 rfl rfl) (Tropic.Mag.rootMark q7 q3)
                                                                                     have q25 := Tropic.Mag.times _ _ _ _ q23 2
                                                                                     have q29 := fun (q27 : Tropic.Good q7 false false q3) => @Iff.mp (0 < q3) (¬Tropic.Good q7 true true q3) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q3)
                                                                                       (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q7 q3 true q27)
                                                                                     have q30 := Tropic.Mag.weak _ _ _ q13 _ _ (Tropic.spot_intro q7 q8 4 q3 17 rfl rfl) _ _ (@Tropic.spot_intro q7 q8 7 _ 17 rfl rfl)
                                                                                       (Tropic.Step.cost_lb q7 q3) q29 (Tropic.Mag.twoMark q7 q3)
                                                                                     have q34 := Tropic.spot_intro q7 q8 3 (Tropic.Op.sub q7 q2 q3) 17 rfl rfl
                                                                                     have q35 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q2 q3) (@SlackN_cast _))
                                                                                     have q49 := Tropic.checked q7 q8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                       (Nat.pow 17 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                       (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.times
                                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7))
                                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.swap
                                                                                       (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                       (Nat.pow 17 5)))))))) 17 rfl rfl
                                                                                     have q51 := fun (q12 : Tropic.Cmp q7 q13 q5 q4) => have q21 := (Tropic.Step.cmp_link _ _ _ _ q12 (Tropic.Step.cmp_z _ _ _ _ q20) :);
                                                                                       have q22 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q8 5 q2 17 rfl rfl) _ _ (Tropic.spot_intro q7 q8 4 q3 17 rfl rfl) _ _
                                                                                       (Tropic.spot_intro q7 q8 2 q4 17 rfl rfl) rfl q21 :); have q24 := (Tropic.Mag.ofUnit _ _ q3 _ q22 :); have q26 := (Tropic.Mag.plus _ _ _ _ q18 _
                                                                                       (Tropic.Mag.plus _ _ _ _ q24 _ q25) :); have q31 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q8 1 q5 17 rfl rfl) _ _
                                                                                       (Tropic.spot_intro q7 q8 2 q4 17 rfl rfl) q12 (Tropic.Step.cmp_z _ _ _ _ q20) (Tropic.Mag.twoMark q7 q3) :); have q41 := (fun
                                                                                       (q38 : Tropic.Good q7 true true q2) => have q39 := (Tropic.Step.sign_zero q7 q2 (trop_hnatCast (SlackN 680000000)) q38 :);
                                                                                       (Tropic.Step.cmp_link _ _ _ _ q12 (Tropic.Step.cmp_z _ _ _ _ q20) (Tropic.Step.prod_left q7 q2 q3 q4 rfl q39) :) :); have q43 := (fun
                                                                                       (q32 : ¬Tropic.Cmp q7 q13 q2 q3) => have q33 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q8 4 q3 17 rfl rfl) q32 :);
                                                                                       have q36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))) q33 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3)))
                                                                                       (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q34 q35) :); have q37 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q8 _ q2 _ (@Tropic.Lin.radd q7 q8 _ _
                                                                                       (@Tropic.spot_intro q7 q8 3 _ 17 rfl rfl) q3 _ (Tropic.spot_intro q7 q8 4 q3 17 rfl rfl) q2 _ (Tropic.spot_intro q7 q8 5 q2 17 rfl rfl)
                                                                                       (@Tropic.Op.subRow q7 q2 q3))) _ q36 :); (Tropic.Lin.finish q7 q8 true q2 true (Tropic.Pack.spot (Nat.pow 17 5))
                                                                                       (Tropic.spot_intro q7 q8 5 q2 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot
                                                                                       (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))
                                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))))) q37 0 (@Tropic.checked q7 q8 _ 17 rfl rfl) q41 :) :); have q46 := (fun
                                                                                       (q44 : Tropic.Good q7 false false q2) => Tropic.Step.cmp_link _ _ _ _ q12 (Tropic.Step.cmp_z _ _ _ _ q20) (Tropic.Step.prod_left q7 q2 q3 q4 rfl q44) :);
                                                                                       have q47 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q8 5 q2 17 rfl rfl) _ _ (Tropic.spot_intro q7 q8 4 q3 17 rfl rfl)
                                                                                       (Classical.byContradiction q43) q46 (Tropic.Mag.twoMark q7 q3) :); have q48 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q30 2) _
                                                                                       (Tropic.Mag.plus _ _ _ _ q31 _ q47) :); have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ (Tropic.spot_intro q7 q8 1 q5 17 rfl rfl) q20 q17 _
                                                                                       (Tropic.Mag.plus _ _ _ _ q26 _ q48) q49 :); (Tropic.Mag.finish _ _ q50 :)
                                                                                     have q52 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q8 2 q4 17 rfl rfl) q51
                                                                                     have q58 := Tropic.checked q7 q8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                       (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                       (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                       (Nat.pow 17 1))) 1))) 17 rfl rfl
                                                                                     have q59 := @Iff.mp (0 < q5) (¬Tropic.Good q7 true true q5) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q5) (@And.left _ _ (@Slack_growth _))
                                                                                     have q61 := fun (q1 : ¬q4 ≤ q5) => have q55 := (fun (q53 : ¬Tropic.Good q7 true false (Tropic.Op.sub q7 q4 q5)) => q1 (@Iff.mpr _ _
                                                                                       (@Tropic.Op.leSub q7 q4 q5) (@Tropic.Step.sign_cover q7 _ q53)) :); have q56 := (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q9 (Classical.byContradiction q55) :);
                                                                                       have q57 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))) q52 (Tropic.Pack.spot (Nat.pow 17 0)) q56 :);
                                                                                       (Tropic.Lin.finish q7 q8 true q5 true (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.spot_intro q7 q8 1 q5 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                          (Nat.pow 17 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.spot (Nat.pow 17 0))))
                                                                                          (Tropic.Lin.plus _ _ _ _ _ q11 _ q57) 0 q58 q59 :)
                                                                                     exact Classical.byContradiction q61)
  have r : 0 ≤ (hcard (Script K iterCap) : ℝˢ) ∧
      (hcard (Script K iterCap) : ℝˢ) ≤ Cloud 600000000 := script_bound c b
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : (Hy ℝ) := hnatCast (hcard (Script K iterCap))
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Tropic.Step.one q5
   have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
   have q9 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Cloud 600000000)) fun h => Cloud 600000000))
                                        (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Cloud 1) fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 horizonH) fun h =>
     Tropic.Op.sub q5 q2 (Cloud 600000000)))) }) 2 (Tropic.Step.cost q5 (Cloud 600000000)) 9 rfl rfl
   have q10 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 horizonH (Cloud 600000000)) (Cloud 1))
   have q11 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q10)
   have q12 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q6 9 rfl rfl))) _ (Tropic.Mag.marked _ _ _ _ _ q9 q11)
   have q13 := @Nat.le_of_ble_eq_true (Nat.succ 600000000) 680000000 rfl
   have q14 := @Iff.mp _ (¬Tropic.Cmp q5 (Cloud 680000000) (Cloud 600000000) q6) (@Iff.refl _) (Cloud_gap q13)
   let q15 := Tropic.Step.two q5
   have q16 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Cloud 600000000)) fun h => Cloud 600000000))
                                         (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Cloud 1) fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 horizonH) fun h =>
     Tropic.Op.sub q5 q2 (Cloud 600000000)))) }) 3 (Cloud 600000000) 9 rfl rfl
   have q17 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 horizonH (Cloud 600000000)) (Cloud 1))
   have q18 := Tropic.Mag.weak _ _ _ q15 _ _ q16 _ _ q9 (Tropic.Step.cost_lb q5 (Cloud 600000000)) (Tropic.Step.cmp_z _ _ _ _ q14) q17
   have q20 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Cloud 600000000)) fun h => Cloud 600000000))
                                         (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Cloud 1) fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 horizonH) fun h =>
     Tropic.Op.sub q5 q2 (Cloud 600000000)))) }) 8 (Tropic.Op.sub q5 q2 (Cloud 600000000)) 9 rfl rfl
   have q21 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 (Cloud 600000000))) (Tropic.Op.leSub q5 q2 (Cloud 600000000)) (@And.right _ _ r)
   have q31 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Cloud 600000000)) fun h => Cloud 600000000))
                                         (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Cloud 1) fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 horizonH) fun h =>
     Tropic.Op.sub q5 q2 (Cloud 600000000)))) }) 0 q6 9 rfl rfl
   have q32 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Cloud 600000000)) fun h => Cloud 600000000))
                                         (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Cloud 1) fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 horizonH) fun h =>
     Tropic.Op.sub q5 q2 (Cloud 600000000)))) }) 1 q2 9 rfl rfl
   have q33 := Tropic.checked q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Cloud 600000000)) fun h => Cloud 600000000))
                                      (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Cloud 1) fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 horizonH) fun h =>
     Tropic.Op.sub q5 q2 (Cloud 600000000)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
   have q35 := @Nat.le_of_ble_eq_true (Nat.succ 1) 600000000 rfl
   have q36 := @Iff.mp _ (¬Tropic.Cmp q5 (Cloud 600000000) (Cloud 1) q6) (@Iff.refl _) (Cloud_gap q35)
   have q37 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Cloud 600000000)) fun h => Cloud 600000000))
                                         (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Cloud 1) fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 horizonH) fun h =>
     Tropic.Op.sub q5 q2 (Cloud 600000000)))) }) 4 (Cloud 1) 9 rfl rfl
   have q38 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Cloud 600000000)) fun h => Cloud 600000000))
                                         (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Cloud 1) fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 horizonH) fun h =>
     Tropic.Op.sub q5 q2 (Cloud 600000000)))) }) 5 (Tropic.Step.cost q5 (Cloud 1)) 9 rfl rfl
   have q39 := Tropic.Mag.weak _ _ _ q15 _ _ q37 _ _ q38 (Tropic.Step.cost_lb q5 (Cloud 1)) (Tropic.Step.cmp_z _ _ _ _ q36) q17
   have q40 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 5 _ 9 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ q10)) _ q39
   have q41 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q31)) _ q40
   have q42 := Tropic.checked q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Cloud 600000000)) fun h => Cloud 600000000))
                                      (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Cloud 1) fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 horizonH) fun h =>
     Tropic.Op.sub q5 q2 (Cloud 600000000)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))))))) 9 rfl rfl
   have q43 := Tropic.Mag.forceOut _ _ _ _ _ _ q31 _ _ q37 q36 q8 _ q41 q42
   have q44 := @Iff.mp _ (¬Tropic.Cmp q5 (Cloud 1) horizonH q6) (Iff.refl (¬Grow (Cloud 1) horizonH 1)) (And.right (And.right (Cloud_growth 1)))
   have q45 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q31)) _ (@Tropic.Mag.plus q5 _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 7 _ 9 rfl rfl) (@Tropic.Mag.leftMark q5 _ _ _
     (Tropic.Mag.leftMark _ _ _ _ q10))) _ (@Tropic.Mag.weak q5 _ _ q15 _ _ (@Tropic.spot_intro q5 _ 6 _ 9 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 7 _ 9 rfl rfl) (@Tropic.Step.cost_lb q5 _) (@Tropic.Step.cmp_z q5 _ _ q6 q44) q17))
   have q46 := Tropic.Mag.forceOut _ _ _ _ _ _ q31 _ _ (@Tropic.spot_intro q5 _ 6 _ 9 rfl rfl) q44 q8 _ q45 (@Tropic.checked q5 _ _ 9 rfl rfl)
   have q48 := fun (q1 : ¬Grow horizonH q2 1) => have q26 := (fun (q24 : Tropic.Good q5 true true q2) => have q25 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (hcard (Script K iterCap))) q24 :);
     (Tropic.Step.cmp_z q5 horizonH q2 q6 q1 q25 :) :); have q28 := (fun (q19 : ¬Tropic.Cmp q5 q15 q2 (Cloud 600000000)) => have q22 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))
     (Tropic.Lin.ofSmall _ _ true _ true _ _ q16 q19) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 8))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q20 q21) :); have q23 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q2 _
     (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 8 _ 9 rfl rfl) _ _ q16 q2 _ (@Tropic.spot_intro q5 _ 1 q2 9 rfl rfl) (@Tropic.Op.subRow q5 q2 _))) _ q22 :); (Tropic.Lin.finish q5
     ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Cloud 600000000)) fun h => Cloud 600000000)) (Tropic.fork q5 5 (Tropic.fork q5 4
     (fun h => Cloud 1) fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 horizonH) fun h => Tropic.Op.sub q5 q2 (Cloud 600000000)))) }) true q2 true
     (Tropic.Pack.spot (Nat.pow 9 1)) (@Tropic.spot_intro q5 _ 1 q2 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 8)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 8))))) q23 0 (@Tropic.checked q5 _ _ 9 rfl rfl) q26 :) :); have q29 := (Tropic.Mag.weak _ _ _ _ _ _
     (@Tropic.spot_intro q5 _ 1 q2 9 rfl rfl) _ _ q16 (Classical.byContradiction q28) (Tropic.Step.cmp_z q5 horizonH q2 q6 q1) q17 :); have q30 := (Tropic.Mag.plus _ _ _ _ q12 _ (Tropic.Mag.plus _ _ _ _ q18 _ q29) :);
     have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _ q31 _ _ q32 q1 q8 _ q30 q33 :); have q47 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q34 q43) q46 :); (Tropic.Mag.finish _ _ q47 :)
   exact Classical.byContradiction q48)

end Script
end OAI.NumberTheory.RankCircuits.XTR.Vertical
