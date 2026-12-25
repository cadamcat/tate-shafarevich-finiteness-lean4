-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Wear.Deck
public import OAI.NumberTheory.ShaFiniteness.Wear.Paint

/-!
# Sleeves for a shadow
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Init.Play
open Filter OAI.NumberTheory.RankCircuits NSA Growth HX OAI.NumberTheory.RankCircuits.Square

set_option synthInstance.maxSize 4096

open Shield Pas Classical
variable (u : Play) (g : Gauge u.d)

def palButton (b : Button) : IPred u.d.S :=
  Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × (ℕ → Bool)) × ((delta% (delta% ρ.1).2) → ℕ)) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) → Prop) (fun ρ x => (delta% (delta% ρ.1).2) ((delta% ρ.2) x) = true) (Transfer.Prog.push
    ((_ : (_ : PUnit.{1}) × Type) × (ℕ → Bool)) (fun ρ => (delta% (delta% ρ.1).2) → ℕ) (Arr u.d.S (fixed ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ → Bool) Button (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty (delta% u.d.5)) b) (Gauge.index g)) (IPred u.d.S) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q25 := fun (q1 : ShelfModel.Stage) => have q23 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 u.d.S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.d.S _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q4 (@Transfer.tr_std q1 Type ℕ) :); have q6 := (Transfer.Prog.rep_readType _
         (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q21 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → ℕ) (q9 : Rep q7.stage (Gauge.index g) q8) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ u.d.S _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.d.S _ (fun i => q2
         (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q15
         (@Transfer.tr_std q7.stage Type Prop) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q16 :); have q19 := (fun (q10 : ShelfModel.Sample → ℕ → Bool) (q11 : Rep q7.stage b q10) =>
         have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ → Bool) Button _ b _ q10 q12 q11 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℕ) (Arr u.d.S (fixed ℕ)) _ (Gauge.index g) _ q8 q13 q9 :);
         have q18 := (@Transfer.Prog.fits q7.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × (ℕ → Bool)) × (ρ.1.2 → ℕ)) (fun ρ => ρ.1.1.2 → Prop) (fun ρ x => ρ.1.2 (ρ.2 x) = true) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × (ℕ → Bool))
         (fun ρ => ρ.1.2 → ℕ) (Arr u.d.S (fixed ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ → Bool) Button (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty u.d.S) b)
         (Gauge.index g)) (IPred u.d.S) (fun i => ⟨⟨⟨PUnit.unit, q2 (q7.run i)⟩, q10 i⟩, q8 i⟩) q14 q17 :); (Transfer.doneBase q7.stage _ q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage Type (ℕ → Bool)) q19 :) :);
         (Transfer.discharge _ _ (Arr u.d.S (fixed ℕ)) _ _ q6 q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q23 :)
       exact Transfer.doneClose _ _ q25))

set_option backward.isDefEq.respectTransparency false in
theorem palMask (b) :
    u.z.front (zMask (select (u.palIndex g) b)) =
      u.send (Op.mask (u.palButton g b)) := by
  rw [u.send_mask]
  unfold palButton Gauge.index palIndex pal
  (suffices q0 : ∀ (capture : Type), ∀ (x5 : Type), ∀ (x6 : DecidableEq capture), ∀ (x7 : DecidableEq x5), ∀ (x8 : ℕ → Bool), ∀ (x9 : ℕ), ∀ (x10 : Port x5 (Fin x9)), @Eq (Matrix (capture × x5) (capture × x5) (field u.d).K) (@Matrix.map
     (capture × x5) (capture × x5) ℤ ((field u.d).K) (@Matrix.diagonal (capture × x5) ℤ inferInstance _ (fun s => if (x8 ∘ fun i => ((Port.sub Port.snd x10).get i).val) s = true then 1 else 0)) (@DFunLike.coe (@RingHom ℤ ((field u.d).K) _
     (@NonAssocRing.toNonAssocSemiring ((field u.d).K) (@NonAssocCommRing.toNonAssocRing ((field u.d).K) (@CommRing.toNonAssocCommRing ((field u.d).K) ((field u.d).field.toCommRing))))) ℤ (fun x => (field u.d).K) _ (@Int.castRingHom
     ((field u.d).K) (@NonAssocCommRing.toNonAssocRing ((field u.d).K) (@CommRing.toNonAssocCommRing ((field u.d).K) ((field u.d).field.toCommRing)))))) (@Matrix.diagonal (capture × x5) ((field u.d).K) (fun (a : capture × x5) => fun
     (x12 : capture × x5) => @instDecidableEqProd capture x5 (fun a b => propDecidable (a = b)) (fun a b => propDecidable (a = b)) a x12) _ (fun (i : capture × x5) => @ite ((field u.d).K) ((fun x => x8 ((fun i =>
     (x10.get i).val) x) = true) i.2) (propDecidable ((fun x => x8 ((fun i => (x10.get i).val) x) = true) i.2)) 1 0)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q5 := u.h.I
      let q8 := u.d
      let q9 := q8.S
      let q28 := (z u).toParams
      let q29 := q28.L
      let q30 := HP q29 (HFin g.J)
      let q31 := Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ => Port (ρ.1.1.2 × ρ.1.2) (Fin ρ.2)) q30 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q5) q9) g.J) (hpSub hpSnd g.port)
      let q32 := Line q29
      have q33 := palIndex._proof_1 u g
      let q34 := Transfer.Prog.read ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × Port (ρ.1.1.2 × ρ.1.2) (Fin ρ.2)) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2 → ℕ) (fun ρ i => (ρ.2.get i).val) q31 q32 q33
      let q35 := select q34 b
      let q36 := zMask q35
      let q37 := Params.squareInt q28 q36
      let q79 := IPred q9
      let q80 := Arr q9 (fixed ℕ)
      let q81 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q9
      let q82 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ → Bool) Button q81 b
      have q83 := @Gauge.index._proof_1 q8 g
      let q84 := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Port ρ.1.2 (Fin ρ.2)) (fun ρ => ρ.1.1.2 → ℕ) (fun ρ i => (ρ.2.get i).val) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Port ρ.1.2 (Fin ρ.2))
        (HP q9 (HFin g.J)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) q81 g.J) g.port) q80 q83
      let q85 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × (ℕ → Bool)) (fun ρ => ρ.1.2 → ℕ) q80 q82 q84
      have q109 := fun (q86 : ShelfModel.Stage) => have q107 := (fun (q87 : ShelfModel.Sample → Type) (q88 : Rep q86 q9 q87) => have q89 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q9 _ q87 (@Transfer.Prog.models_empty q86) q88 :);
        have q90 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q89 (@Transfer.tr_std q86 Type ℕ) :); have q91 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q90 :); have q106 := (fun
        (q92 : Reidx q86) (q93 : (i : ShelfModel.Sample) → q87 (q92.run i) → ℕ) (q94 : Rep q92.stage (Gauge.index g) q93) => have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8.S _ (fun i => q87 (q92.run i))
        (@Transfer.Prog.models_empty q92.stage) (Rep.reidx q88 q92) :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q9 _ (fun i => q87 (q92.run i)) (@Transfer.Prog.models_empty q92.stage) (Rep.reidx q88 q92) :);
        have q101 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q100 (@Transfer.tr_std q92.stage Type Prop) :); have q102 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q101 :);
        have q104 := (fun (q95 : ShelfModel.Sample → ℕ → Bool) (q96 : Rep q92.stage b q95) => have q98 := (Transfer.Prog.models_push _ (fun ρ => ℕ → Bool) Button _ b _ q95 q97 q96 :); have q99 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → ℕ) q80 _ (Gauge.index g) _ q93 q98 q94 :); have q103 := (@Transfer.Prog.fits q92.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × (ℕ → Bool)) × (ρ.1.2 → ℕ)) (fun ρ => ρ.1.1.2 → Prop) (fun ρ x => ρ.1.2 (ρ.2 x) = true)
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × (ℕ → Bool)) (fun ρ => ρ.1.2 → ℕ) q80 q82 (Gauge.index g)) q79 (fun i => ⟨⟨⟨PUnit.unit, q87 (q92.run i)⟩, q95 i⟩, q93 i⟩) q99 q102 :); (Transfer.doneBase q92.stage _ q103 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q92.stage Type (ℕ → Bool)) q104 :) :); (Transfer.discharge _ _ q80 _ _ q91 q106 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q86 (Type 1) Type) q107 :)
      have q110 := Transfer.doneClose _ _ q109
      let q111 := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × (ℕ → Bool)) × (ρ.1.2 → ℕ)) (fun ρ => ρ.1.1.2 → Prop) (fun ρ x => ρ.1.2 (ρ.2 x) = true) q85 q79 q110
      let q117 := Setup.params u.toSetup
      have q132 := fun (q70 : ShelfModel.Stage) => have q130 := (fun (q71 : ShelfModel.Sample → Type) (q72 : Rep q70 q9 q71) => have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q9 _ q71 (@Transfer.Prog.models_empty q70) q72 :);
        have q74 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q73 (@Transfer.tr_std q70 Type Prop) :); have q75 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q74 :); have q129 := (fun
        (q76 : Reidx q70) (q77 : (i : ShelfModel.Sample) → q71 (q76.run i) → Prop) (q78 : Rep q76.stage q111 q77) => have q123 := (@Transfer.tr_std q76.stage StationField (field q8) :); have q127 := (fun (q112 : ShelfModel.Sample → Type)
        (q113 : Rep q76.stage q5 q112) => have q114 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q112 (@Transfer.Prog.models_empty q76.stage) q113 :); have q115 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8.S _
        (fun i => q71 (q76.run i)) q114 (Rep.reidx q72 q76) :); have q116 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) q79 _ q111 _ q77 q115 q78 :); have q118 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q112
        (@Transfer.Prog.models_empty q76.stage) q113 :); have q119 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q9 _ (fun i => q71 (q76.run i)) q118 (Rep.reidx q72 q76) :); have q120 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q119 :); have q121 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q117.L _ (fun i => q112 i × q71 (q76.run i)) (@Transfer.Prog.models_empty q76.stage) q120 :); have q122 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ q117.L _ (fun i => q112 i × q71 (q76.run i)) q121 q120 :); have q124 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q117.k _ (fun i => field q8) q122 q123 :);
        have q125 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q124 :); have q126 := (@Transfer.Prog.fits q76.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → Prop)) (fun ρ => Matrix (ρ.1.1.2 × ρ.1.2)
        (ρ.1.1.2 × ρ.1.2) (field q8).K) (fun ρ => Matrix.diagonal fun i => if ρ.2 i.2 then 1 else 0) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2 → Prop) q79 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
        Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q5) q9) q111) (Params.mat q117) (fun i => ⟨⟨⟨PUnit.unit, q112 i⟩, q71 (q76.run i)⟩, q77 i⟩) q116 q125 :); (Transfer.doneBase q76.stage _ q126 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q76.stage (Type 1) Type) q127 :) :); (Transfer.discharge _ _ q79 _ _ q75 q129 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q70 (Type 1) Type) q130 :)
      have q159 := fun (q1 : ShelfModel.Stage) => have q157 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q5 q2) => have q155 := (fun (q6 : ShelfModel.Sample → Type) (q7 : Rep q1 q9 q6) => have q153 := (fun (q10 : Reidx q1)
        (q11 : (i : ShelfModel.Sample) → DecidableEq (q2 (q10.run i))) (q12 : Rep q10.stage (I := DecEqObj q5) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q10.run i))) idxDec q11) => have q151 := (fun (q13 : Reidx q10.stage)
        (q14 : (i : ShelfModel.Sample) → DecidableEq (q6 (q10.run (q13.run i)))) (q15 : Rep q13.stage (I := DecEqObj q9) (α := fun (i : ShelfModel.Sample) => DecidableEq (q6 (q10.run (q13.run i)))) idxDec q14) =>
        have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q9 _ (fun i => q6 (q10.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q7 q10) q13) :); have q149 := (fun
        (q16 : ShelfModel.Sample → ℕ → Bool) (q17 : Rep q13.stage b q16) => have q147 := (fun (q18 : ShelfModel.Sample → ℕ) (q19 : Rep q13.stage g.J q18) => have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ q18
        (@Transfer.Prog.models_empty q13.stage) q19 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin g.J) _ (fun i => Fin (q18 i)) q20 q22 :);
        have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q23 :); have q145 := (fun (q25 : Reidx q13.stage) (q26 : (i : ShelfModel.Sample) → Port (q6 (q10.run (q13.run (q25.run i)))) (Fin (q18 (q25.run i))))
        (q27 : Rep q25.stage g.port q26) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q10.run (q13.run (q25.run i)))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q10) q13) q25) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q9 _ (fun i => q6 (q10.run (q13.run (q25.run i)))) q38 (Rep.reidx (Rep.reidx (Rep.reidx q7 q10) q13) q25) :);
        have q40 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q28.L _ (fun i => q2 (q10.run (q13.run (q25.run i))) × q6 (q10.run (q13.run (q25.run i))))
        (@Transfer.Prog.models_empty q25.stage) q40 :); have q42 := (@Transfer.tr_std q25.stage StationField (field q8) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q28.k _ (fun i =>
        field q8) q41 q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.1.2) (DecEqObj q5) _ idxDec _ (fun i => q11 (q13.run (q25.run i))) q39 (Rep.reidx (Rep.reidx q12 q13) q25) :);
        have q45 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.1.2) (DecEqObj q9) _ idxDec _ (fun i => q14 (q25.run i)) q44 (Rep.reidx q15 q25) :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instHIdxProdObj._proof_2 q5 q9 u.h.idx q8.idx) _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q29 _ (fun i => q2 (q10.run (q13.run (q25.run i))) × q6 (q10.run (q13.run (q25.run i))))
        (@Transfer.Prog.models_empty q25.stage) q40 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj q29) _ idxDec _ (fun i => inferInstance) q47 q46 :); have q49 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q9 _ (fun i => q6 (q10.run (q13.run (q25.run i)))) q47 (Rep.reidx (Rep.reidx (Rep.reidx q7 q10) q13) q25) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ (fun i => q18 (q25.run i))
        (@Transfer.Prog.models_empty q25.stage) (Rep.reidx q19 q25) :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin g.J) _ (fun i => Fin (q18
        (q25.run i))) q49 q51 :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpSnd._proof_1 q5 q9) _ q39 :); have q54 := (@Transfer.Prog.models_push q25.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ =>
        Port ρ.1.1.2 ρ.1.2) (HP q29 q9) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty q29) q9) (HFin g.J)) hpSnd (fun i => ⟨⟨⟨PUnit.unit, q2 (q10.run (q13.run (q25.run i))) × q6 (q10.run (q13.run (q25.run i)))⟩, q6 (q10.run (q13.run (q25.run i)))⟩, Fin (q18 (q25.run i))⟩) (fun i =>
        Port.snd) q52 q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP q9 (HFin g.J)) _ g.port _ q26 q54 q27 :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpSub._proof_1 q29 q9
        (HFin g.J) hpSnd g.port) _ q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q10.run (q13.run (q25.run i)))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q10) q13) q25) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8.S _ (fun i => q6 (q10.run (q13.run (q25.run i)))) q57 (Rep.reidx (Rep.reidx (Rep.reidx q7 q10) q13) q25) :);
        have q59 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ (fun i => q18 (q25.run i)) q58 (Rep.reidx q19 q25) :); have q60 := (@Transfer.Prog.models_push q25.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ)
        (fun ρ => Port (ρ.1.1.2 × ρ.1.2) (Fin ρ.2)) q30 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty q5) q9) g.J) (hpSub hpSnd g.port) (fun i => ⟨⟨⟨PUnit.unit, q2 (q10.run (q13.run (q25.run i)))⟩, q6 (q10.run (q13.run (q25.run i)))⟩, q18 (q25.run i)⟩) (fun i => Port.sub Port.snd (q26 i)) q59 q56 :);
        have q61 := (Transfer.Prog.models_push _ (fun ρ => ℕ → Bool) Button _ b _ (fun i => q16 (q25.run i)) q47 (Rep.reidx q17 q25) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℕ) q32 _ q34 _ (fun i i_1 =>
        ((Port.sub Port.snd (q26 i)).get i_1).val) q61 (Transfer.Prog.rep_read _ _ _ q31 _ q33 _ q60) :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (@select._proof_1 q29 q34 b) _ q62 :); have q64 := (@Transfer.Prog.models_push q25.stage
        ((ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) (fun ρ => ρ.1.2 → Bool) (Pas.Swatch q29) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => DecidableEq ρ.2) (DecEqObj q29) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty q29) idxDec) q35 (fun i => ⟨⟨PUnit.unit, q2 (q10.run (q13.run (q25.run i))) × q6 (q10.run (q13.run (q25.run i)))⟩, inferInstance⟩) (fun i => q16 (q25.run i) ∘ fun i_1 => ((Port.sub Port.snd
        (q26 i)).get i_1).val) q48 q63 :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (@zMask._proof_1 q29 instHIdxProdObj q35) _ q64 :); have q66 := (@Transfer.Prog.models_push q25.stage ((_ : PUnit.{1}) × Type) (fun ρ =>
        Matrix ρ.2 ρ.2 ℤ) (zMat q29) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q29) q36 (fun i => ⟨PUnit.unit, q2 (q10.run (q13.run (q25.run i))) × q6 (q10.run (q13.run (q25.run i)))⟩) (fun i => Matrix.diagonal
        fun s => if (q16 (q25.run i) ∘ fun i_1 => ((Port.sub Port.snd (q26 i)).get i_1).val) s = true then 1 else 0) q41 q65 :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (Params.squareInt._proof_1 q28 q36) _ q66 :);
        have q68 := (@Transfer.Prog.models_push q25.stage ((_ : (_ : PUnit.{1}) × Type) × StationField) (fun ρ => Matrix ρ.1.2 ρ.1.2 ℤ) (Params.intSquare q28) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => StationField)
        (fixed StationField) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q29) q28.k) q37 (fun i => ⟨⟨PUnit.unit, q2 (q10.run (q13.run (q25.run i))) × q6 (q10.run (q13.run (q25.run i)))⟩, field q8⟩) (fun i =>
        Matrix.diagonal fun s => if (q16 (q25.run i) ∘ fun i_1 => ((Port.sub Port.snd (q26 i)).get i_1).val) s = true then 1 else 0) q43 q67 :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (Params.fromInt._proof_1 q28 q37) _ q68 :);
        have q133 := (Transfer.Prog.rep_read _ _ _ _ _ q83 _ (@Transfer.Prog.models_push _ _ _ _ _ g.port _ q26 (@Transfer.Prog.models_push _ _ _ _ q81 g.J _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _
        (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx (Rep.reidx q7 q10) q13) q25)) (Rep.reidx q19 q25)) q27) :); have q134 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8.S _ (fun i => q6 (q10.run (q13.run
        (q25.run i)))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx (Rep.reidx q7 q10) q13) q25) :); have q135 := (Transfer.Prog.models_push _ (fun ρ => ℕ → Bool) Button _ b _ (fun i => q16 (q25.run i)) q134
        (Rep.reidx q17 q25) :); have q136 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℕ) q80 _ q84 _ (fun i i_1 => ((q26 i).get i_1).val) q135 q133 :); have q137 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) q79 _ q111 _
        (fun i x => q16 (q25.run i) ((q26 i).get x).val = true) q58 (Transfer.Prog.rep_read _ _ _ q85 _ q110 _ q136) :); have q138 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q132) _ q137 :);
        have q139 := (Transfer.tr_eq _ _ (Params.front q28 q36) _ _ _ q69 q138 :); have q143 : (∀ (q140 : ShelfModel.Sample), @Eq (Matrix (q2 (q10.run (q13.run (q25.run q140))) × q6 (q10.run (q13.run (q25.run q140)))) (q2 (q10.run (q13.run
                                                                                     (q25.run q140))) × q6 (q10.run (q13.run (q25.run q140)))) (field q8).K) (Matrix.map (Matrix.diagonal fun s => if (q16 (q25.run q140) ∘ fun i =>
                                                                                     ((Port.sub Port.snd (q26 q140)).get i).val) s = true then 1 else 0) (DFunLike.coe (Int.castRingHom (field q8).K))) (@Matrix.diagonal (q2 (q10.run (q13.run
                                                                                     (q25.run q140))) × q6 (q10.run (q13.run (q25.run q140)))) ((field q8).K) (fun (a : q2 (q10.run (q13.run (q25.run q140))) × q6 (q10.run (q13.run
                                                                                     (q25.run q140)))) => fun (x95 : q2 (q10.run (q13.run (q25.run q140))) × q6 (q10.run (q13.run (q25.run q140)))) => @instDecidableEqProd (q2 (q10.run
                                                                                     (q13.run (q25.run q140)))) (q6 (q10.run (q13.run (q25.run q140)))) (fun a b => propDecidable (a = b)) (fun a b => propDecidable (a = b)) a x95) _ (fun
                                                                                     (i : q2 (q10.run (q13.run (q25.run q140))) × q6 (q10.run (q13.run (q25.run q140)))) => @ite ((field q8).K) ((fun x => q16 (q25.run q140) ((fun i =>
                                                                                     ((q26 q140).get i).val) x) = true) i.2) (propDecidable ((fun x => q16 (q25.run q140) ((fun i => ((q26 q140).get i).val) x) = true) i.2)) 1 0))) := (fun
        (q140 : ShelfModel.Sample) => let q141 := (q25.run q140 :); (q0 (q2 (q10.run (q13.run q141))) (q6 (q10.run (q13.run q141))) (q11 (q13.run q141)) (q14 q141) (q16 q141) (q18 q141) (q26 q140) :) :); (Transfer.doneBase q25.stage _
        (Transfer.finish _ _ q139 q143) :) :); (Transfer.discharge _ _ (HP q9 (HFin g.J)) _ _ q24 q145 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13.stage Type ℕ) q147 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q13.stage Type (ℕ → Bool)) q149 :) :); (Transfer.discharge _ _ (DecEqObj q9) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q9 _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx q1 q4 _ _ q6 q7 q10))) q151 :) :); (Transfer.discharge _ _ (DecEqObj q5) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ q5 _ q2
        (@Transfer.Prog.models_empty q1) q3)) q153 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q155 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q157 :)
      exact Transfer.doneClose _ _ q159); clear b; intro capture capture capture capture b capture capture)
  simp [Matrix.diagonal_map,Port.sub,Port.snd]
  congr!

variable (s : Stamp) (p : Nat.Primes)

theorem deckMask (b) :
    (u.deck g s p).mask b = u.tint s p (u.d.lift (Op.mask (u.palButton g b))) := by
  change u.z.verY (lip s) (std p) .sep .sep (u.z.front (zMask (select (u.palIndex g) b))) = _
  rw [u.palMask, tint, u.playY_lift]

theorem deckIndex (i) : (u.deck g s p).index i = g.index (isnd i) := by
  change u.palIndex g i = _
  unfold palIndex pal Gauge.index
  (suffices q0 : ∀ (capture capture_1 : Type) (capture_2 : ℕ) (capture_3 : Port capture_1 (Fin capture_2)) (i : capture × capture_1), (fun i => ((Port.sub Port.snd capture_3).get i).val) i = (fun i => (capture_3.get i).val) i.2 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q7 := u.d.S
      let q24 := (z u).L
      let q25 := HP q24 (HFin g.J)
      let q26 := Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ => Port (ρ.1.1.2 × ρ.1.2) (Fin ρ.2)) q25 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty u.h.I) q7) g.J) (hpSub hpSnd g.port)
      have q27 := palIndex._proof_1 u g
      let q28 := Transfer.Prog.read ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × Port (ρ.1.1.2 × ρ.1.2) (Fin ρ.2)) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2 → ℕ) (fun ρ i => (ρ.2.get i).val) q26 (Line q24) q27
      have q49 := @Gauge.index._proof_1 u.d g
      let q50 := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Port ρ.1.2 (Fin ρ.2)) (fun ρ => ρ.1.1.2 → ℕ) (fun ρ i => (ρ.2.get i).val) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Port ρ.1.2 (Fin ρ.2))
        (HP q7 (HFin g.J)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q7) g.J) g.port) (Arr q7 (fixed ℕ)) q49
      have q72 := fun (q1 : ShelfModel.Stage) => have q70 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 u.h.I q2) => have q68 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 q7 q5) => have q10 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ q7 _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q66 := (fun (q8 : ShelfModel.Sample → ℕ) (q9 : Rep q1 g.J q8) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ q8
        (@Transfer.Prog.models_empty q1) q9 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin g.J) _ (fun i => Fin (q8 i)) q10 q12 :);
        have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q13 :); have q64 := (fun (q15 : Reidx q1) (q16 : (i : ShelfModel.Sample) → Port (q5 (q15.run i)) (Fin (q8 (q15.run i)))) (q17 : Rep q15.stage g.port q16) =>
        have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q3 q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _
        (fun i => q5 (q15.run i)) q18 (Rep.reidx q6 q15) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q19 :); have q63 := (fun (q21 : Reidx q15.stage) (q22 : (i : ShelfModel.Sample) → q2 (q15.run
        (q21.run i)) × q5 (q15.run (q21.run i))) (q23 : Rep q21.stage i q22) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q15.run (q21.run i))) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx
        (Rep.reidx q3 q15) q21) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ (fun i => q5 (q15.run (q21.run i))) q29 (Rep.reidx (Rep.reidx q6 q15) q21) :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q24 _ (fun i => q2 (q15.run (q21.run i)) × q5 (q15.run (q21.run i))) (@Transfer.Prog.models_empty q21.stage) q31 :);
        have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q32 (@Transfer.tr_std q21.stage Type ℕ) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ (fun i => q8 (q15.run
        (q21.run i))) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx q9 q15) q21) :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _
        (fun i => q5 (q15.run (q21.run i))) q32 (Rep.reidx (Rep.reidx q6 q15) q21) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin g.J) _ (fun i => Fin (q8 (q15.run (q21.run i)))) q36 q35 :);
        have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpSnd._proof_1 u.h.I q7) _ q30 :); have q39 := (@Transfer.Prog.models_push q21.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP q24 q7)
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q24) q7)
        (HFin g.J)) hpSnd (fun i => ⟨⟨⟨PUnit.unit, q2 (q15.run (q21.run i)) × q5 (q15.run (q21.run i))⟩, q5 (q15.run (q21.run i))⟩, Fin (q8 (q15.run (q21.run i)))⟩) (fun i => Port.snd) q37 q38 :); have q40 := (Transfer.Prog.models_push _
        (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP q7 (HFin g.J)) _ g.port _ (fun i => q16 (q21.run i)) q39 (@Rep.reidx _ _ _ g.port q16 q17 q21) :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpSub._proof_1 q24 q7
        (HFin g.J) hpSnd g.port) _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q15.run (q21.run i))) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx q3 q15) q21) :);
        have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q5 (q15.run (q21.run i))) q42 (Rep.reidx (Rep.reidx q6 q15) q21) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ (fun i =>
        q8 (q15.run (q21.run i))) q43 (Rep.reidx (Rep.reidx q9 q15) q21) :); have q45 := (@Transfer.Prog.models_push q21.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ => Port (ρ.1.1.2 × ρ.1.2) (Fin ρ.2)) q25
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty u.h.I) q7) g.J)
        (hpSub hpSnd g.port) (fun i => ⟨⟨⟨PUnit.unit, q2 (q15.run (q21.run i))⟩, q5 (q15.run (q21.run i))⟩, q8 (q15.run (q21.run i))⟩) (fun i => Port.sub Port.snd (q16 (q21.run i))) q44 q41 :); have q46 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.2 → ρ.2) (Arr q24 (fixed ℕ)) _ q28 _ (fun i i_1 => ((Port.sub Port.snd (q16 (q21.run i))).get i_1).val) q33 (Transfer.Prog.rep_read _ _ _ q26 _ q27 _ q45) :); have q47 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) q24 _ i _ q22 q46 q23 :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q24 (fixed ℕ) q28 i) _ q47 :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ q49 _ (@Transfer.Prog.models_push _ _ _ _ _ g.port _ _
        (@Transfer.Prog.models_push _ _ _ _ _ g.J _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx q6 q15) q21)) (Rep.reidx (Rep.reidx q9 q15) q21))
        (@Rep.reidx _ _ _ g.port q16 q17 q21)) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ (fun i => q5 (q15.run (q21.run i))) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx q6 q15) q21) :);
        have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q52 (@Transfer.tr_std q21.stage Type ℕ) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q7 (fixed ℕ)) _ q50 _
        (fun i i_1 => ((q16 (q21.run i)).get i_1).val) q53 q51 :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 u.h.I q7 i) _ (@Transfer.Prog.models_push _ _ _ _ _ i _ q22 q30 q23) :);
        have q56 := (@Transfer.Prog.models_push q21.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q7 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q7 (fixed ℕ))
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q7) (fixed ℕ)) q50) (isnd i) (fun i => ⟨⟨⟨PUnit.unit, q5 (q15.run (q21.run i))⟩, ℕ⟩, fun i_1 =>
        ((q16 (q21.run i)).get i_1).val⟩) (fun i => (q22 i).2) q54 q55 :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q7 (fixed ℕ) q50 (isnd i)) _ q56 :); have q58 := (Transfer.tr_eq _ _ (ieval q28 i) (ieval q50
        (isnd i)) _ _ q48 q57 :); have q61 := (fun (q59 : ShelfModel.Sample) => q0 (q2 (q15.run (q21.run q59))) (q5 (q15.run (q21.run q59))) (q8 (q15.run (q21.run q59))) (q16 (q21.run q59)) (q22 q59) :); (Transfer.doneBase q21.stage _
        (Transfer.finish _ _ q58 q61) :) :); (Transfer.discharge _ _ q24 _ _ q20 q63 :) :); (Transfer.discharge _ _ (HP q7 (HFin g.J)) _ _ q14 q64 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q66 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q68 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q70 :)
      exact Transfer.doneClose _ _ q72); clear i; intro capture capture capture capture i); rfl

theorem button_lane (b) (x : u.d.S) :
    (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → Prop)) × (delta% (delta% ρ.1).2)) (fun ρ => (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → Prop))
      (fun ρ => (delta% (delta% ρ.1).2)) u.d.S (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => (delta% ρ.2) → Prop) (IPred u.d.S) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty
      (delta% u.d.5)) (palButton u g b)) x)) →
      ∃ i, select (u.deck g s p).index b i = std true ∧ isnd i = x := by
  change _ → ∃ i, select (u.palIndex g) b i = std true ∧ isnd i = x
  have h := u.h.ne
  unfold palButton Gauge.index palIndex pal
  (suffices q0 : ∀ (capture : Type), Nonempty capture → ∀ (capture_1 : Type) (b : ℕ → Bool) (capture_2 : ℕ) (capture_3 : Port capture_1 (Fin capture_2)) (x : capture_1), (fun (x : capture_1) => b ((fun (i : capture_1) =>
     (capture_3.get i).val) x) = true) x → ∃ (i : capture × capture_1), (b ∘ fun (i : capture × capture_1) => ((Port.sub Port.snd capture_3).get i).val) i = true ∧ i.2 = x from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q5 := u.h.I
      let q11 := u.d.S
      let q24 := HP q11 (HFin g.J)
      let q38 := Arr q11 (fixed ℕ)
      let q44 := IPred q11
      let q48 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q11
      let q49 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ → Bool) Button q48 b
      have q56 := fun (q29 : ShelfModel.Stage) => have q54 := (fun (q30 : ShelfModel.Sample → Type) (q31 : Rep q29 q11 q30) => have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q11 _ q30 (@Transfer.Prog.models_empty q29) q31 :);
        have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q32 (@Transfer.tr_std q29 Type ℕ) :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q33 :); have q53 := (fun
        (q35 : Reidx q29) (q36 : (i : ShelfModel.Sample) → q30 (q35.run i) → ℕ) (q37 : Rep q35.stage (Gauge.index g) q36) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q30 (q35.run i))
        (@Transfer.Prog.models_empty q35.stage) (Rep.reidx q31 q35) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q11 _ (fun i => q30 (q35.run i)) (@Transfer.Prog.models_empty q35.stage) (Rep.reidx q31 q35) :);
        have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q45 (@Transfer.tr_std q35.stage Type Prop) :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q46 :);
        have q51 := (fun (q39 : ShelfModel.Sample → ℕ → Bool) (q40 : Rep q35.stage b q39) => have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ → Bool) Button _ b _ q39 q41 q40 :); have q43 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → ℕ) q38 _ (Gauge.index g) _ q36 q42 q37 :); have q50 := (@Transfer.Prog.fits q35.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × (ℕ → Bool)) × (ρ.1.2 → ℕ)) (fun ρ => ρ.1.1.2 → Prop) (fun ρ x => ρ.1.2 (ρ.2 x) = true)
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × (ℕ → Bool)) (fun ρ => ρ.1.2 → ℕ) q38 q49 (Gauge.index g)) q44 (fun i => ⟨⟨⟨PUnit.unit, q30 (q35.run i)⟩, q39 i⟩, q36 i⟩) q43 q47 :); (Transfer.doneBase q35.stage _ q50 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q35.stage Type (ℕ → Bool)) q51 :) :); (Transfer.discharge _ _ q38 _ _ q34 q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q29 (Type 1) Type) q54 :)
      have q60 := @Gauge.index._proof_1 u.d g
      let q61 := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Port ρ.1.2 (Fin ρ.2)) (fun ρ => ρ.1.1.2 → ℕ) (fun ρ i => (ρ.2.get i).val) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Port ρ.1.2
        (Fin ρ.2)) q24 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) q48 g.J) g.port) q38 q60
      let q64 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × (ℕ → Bool)) (fun ρ => ρ.1.2 → ℕ) q38 q49 q61
      have q66 := Transfer.doneClose _ _ q56
      let q74 := (z u).L
      let q78 := HP q74 (HFin g.J)
      let q79 := Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ => Port (ρ.1.1.2 × ρ.1.2) (Fin ρ.2)) q78 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q5) q11) g.J) (hpSub hpSnd g.port)
      let q80 := Line q74
      have q81 := palIndex._proof_1 u g
      let q82 := Transfer.Prog.read ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × Port (ρ.1.1.2 × ρ.1.2) (Fin ρ.2)) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2 → ℕ) (fun ρ i => (ρ.2.get i).val) q79 q80 q81
      let q83 := select q82 b
      have q134 := fun (q1 : ShelfModel.Stage) => have q132 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q5 q2) =>
        have q130 : (∀ (q6 : Reidx q1), (∀ (i : ShelfModel.Sample), Nonempty (q2 (q6.run i))) → Transfer.Need q6.stage (Transfer.charge (Transfer.charge (Transfer.charge ShelfModel.Stage.first (std ℕ) g.J) (std (ℕ → Bool)) b)
          (std Type) q11) (Transfer.Prog.readProp ((ρ : (ρ : (_ : Unit) × Type) × (ρ.snd → Prop)) × ρ.fst.snd) (fun ρ => ρ.fst.snd ρ.snd) (Transfer.Prog.push ((ρ : (_ : Unit) × Type) × (ρ.snd → Prop)) (fun ρ => ρ.fst.snd) q11
          (Transfer.Prog.push ((_ : Unit) × Type) (fun ρ => ρ.snd → Prop) q44 (Transfer.Prog.push Unit (fun ρ => Type) q4 Transfer.Prog.empty q11) (Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × (ℕ → Bool)) × (ρ.fst.snd → ℕ))
          (fun ρ => ρ.fst.fst.snd → Prop) (fun ρ x => ρ.fst.snd (ρ.snd x) = true) q64 q44 q66)) x) → ∃ x_1, ieval q83 x_1 = std true ∧ isnd x_1 = x)) := (fun (q6 : Reidx q1) (q7 : ∀ (i : ShelfModel.Sample), Nonempty (q2 (q6.run i))) =>
        let q8 := (q6.stage :); have q128 := (fun (q9 : ShelfModel.Sample → Type) (q10 : Rep q8 q11 q9) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q11 _ q9 (@Transfer.Prog.models_empty q8) q10 :); have q126 := (fun
        (q12 : ShelfModel.Sample → ℕ → Bool) (q13 : Rep q8 b q12) => have q124 := (fun (q14 : ShelfModel.Sample → ℕ) (q15 : Rep q8 g.J q14) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ q14
        (@Transfer.Prog.models_empty q8) q15 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin g.J) _ (fun i => Fin (q14 i)) q16 q18 :);
        have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q19 :); have q123 := (fun (q21 : Reidx q8) (q22 : (i : ShelfModel.Sample) → Port (q9 (q21.run i)) (Fin (q14 (q21.run i)))) (q23 : Rep q21.stage g.port q22) =>
        have q121 := (fun (q25 : Reidx q21.stage) (q26 : (i : ShelfModel.Sample) → q9 (q21.run (q25.run i))) (q27 : Rep q25.stage x q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q9 (q21.run
        (q25.run i))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx q10 q21) q25) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ (fun i => q14 (q21.run (q25.run i))) q28 (Rep.reidx
        (Rep.reidx q15 q21) q25) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 (Fin ρ.2)) q24 _ g.port _ (fun i => q22 (q25.run i)) q57 (Rep.reidx q23 q25) :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _
        (@Gauge.index._proof_1 u.d g) _ q58 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ℕ → Bool) Button _ b _ (fun i => q12 (q21.run (q25.run i))) q28 (Rep.reidx (Rep.reidx q13 q21) q25) :);
        have q63 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℕ) q38 _ q61 _ (fun i i_1 => ((q22 (q25.run i)).get i_1).val) q62 q59 :); have q65 := (Transfer.Prog.rep_read _ _ _ q64 _ (Transfer.doneClose _ _ q56) _ q63 :);
        have q67 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) q44 _ (Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × (ℕ → Bool)) × (ρ.1.2 → ℕ)) (fun ρ => ρ.1.1.2 → Prop) (fun ρ x => ρ.1.2 (ρ.2 x) = true) q64 q44 q66) _
        (fun i x => q12 (q21.run (q25.run i)) ((q22 (q25.run i)).get x).val = true) q28 q65 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q11 _ x _ q26 q67 q27 :); have q69 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ρ.2) _ _ q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q6.run (q21.run (q25.run i)))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q21) q25) :);
        have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q11 _ (fun i => q9 (q21.run (q25.run i))) q70 (Rep.reidx (Rep.reidx q10 q21) q25) :); have q72 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q71 :);
        have q114 := (fun (q73 : NSA.Obj.El q74) (q75 : Reidx q25.stage) (q76 : (i : ShelfModel.Sample) → q2 (q6.run (q21.run (q25.run (q75.run i)))) × q9 (q21.run (q25.run (q75.run i)))) (q77 : Rep q75.stage q73 q76) =>
        have q84 := (Rep.reidx (Rep.reidx (Rep.reidx q10 q21) q25) q75 :); have q85 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q21) q25) q75 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2
        (q6.run (q21.run (q25.run (q75.run i))))) (@Transfer.Prog.models_empty q75.stage) q85 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q11 _ (fun i => q9 (q21.run (q25.run (q75.run i)))) q86 q84 :);
        have q88 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q87 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q74 _ (fun i => q2 (q6.run (q21.run (q25.run (q75.run i)))) × q9 (q21.run (q25.run
        (q75.run i)))) (@Transfer.Prog.models_empty q75.stage) q88 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Bool) _ (fun i => Bool) q89 (@Transfer.tr_std q75.stage Type Bool) :);
        have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q11 _ (fun i => q9 (q21.run (q25.run (q75.run i)))) q89 q84 :); have q92 := (Rep.reidx (Rep.reidx (Rep.reidx q15 q21) q25) q75 :);
        have q93 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ (fun i => q14 (q21.run (q25.run (q75.run i)))) (@Transfer.Prog.models_empty q75.stage) q92 :); have q94 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fin ρ.2) _ _ q93 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin g.J) _ (fun i => Fin (q14 (q21.run (q25.run (q75.run i))))) q91 q94 :); have q96 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hpSnd._proof_1 q5 q11) _ q87 :); have q97 := (@Transfer.Prog.models_push q75.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP q74 q11) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q74) q11) (HFin g.J)) hpSnd (fun i =>
        ⟨⟨⟨PUnit.unit, q2 (q6.run (q21.run (q25.run (q75.run i)))) × q9 (q21.run (q25.run (q75.run i)))⟩, q9 (q21.run (q25.run (q75.run i)))⟩, Fin (q14 (q21.run (q25.run (q75.run i))))⟩) (fun i => Port.snd) q95 q96 :);
        have q98 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP q11 (HFin g.J)) _ g.port _ (fun i => q22 (q25.run (q75.run i))) q97 (@Rep.reidx _ q24 _ g.port _ (Rep.reidx q23 q25) q75) :);
        have q99 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpSub._proof_1 q74 q11 (HFin g.J) hpSnd g.port) _ q98 :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q6.run (q21.run (q25.run (q75.run i)))))
        (@Transfer.Prog.models_empty q75.stage) q85 :); have q101 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q9 (q21.run (q25.run (q75.run i)))) q100 q84 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ g.J _ (fun i => q14 (q21.run (q25.run (q75.run i)))) q101 q92 :); have q103 := (@Transfer.Prog.models_push q75.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ => Port (ρ.1.1.2 × ρ.1.2) (Fin ρ.2)) q78
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q5) q11) g.J)
        (hpSub hpSnd g.port) (fun i => ⟨⟨⟨PUnit.unit, q2 (q6.run (q21.run (q25.run (q75.run i))))⟩, q9 (q21.run (q25.run (q75.run i)))⟩, q14 (q21.run (q25.run (q75.run i)))⟩) (fun i => Port.sub Port.snd (q22 (q25.run
        (q75.run i)))) q102 q99 :); have q104 := (Rep.reidx (Rep.reidx (Rep.reidx q13 q21) q25) q75 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => ℕ → Bool) Button _ b _ (fun i => q12 (q21.run (q25.run (q75.run i)))) q89 q104 :);
        have q106 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℕ) q80 _ q82 _ (fun i i_1 => ((Port.sub Port.snd (q22 (q25.run (q75.run i)))).get i_1).val) q105 (Transfer.Prog.rep_read _ _ _ q79 _ q81 _ q103) :);
        have q107 := (Transfer.Prog.rep_read _ _ _ _ _ (@select._proof_1 q74 q82 b) _ q106 :); have q108 := (@Transfer.Prog.models_push q75.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q74 (fixed Bool))
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q74) (fixed Bool)) q83 (fun i => ⟨⟨PUnit.unit, q2 (q6.run (q21.run (q25.run (q75.run i)))) × q9
        (q21.run (q25.run (q75.run i)))⟩, Bool⟩) (fun i => q12 (q21.run (q25.run (q75.run i))) ∘ fun i_1 => ((Port.sub Port.snd (q22 (q25.run (q75.run i)))).get i_1).val) q90 q107 :); have q109 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) q74 _ q73 _ q76 q108 q77 :); have q110 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q74 (fixed Bool) q83 q73) _ q109 :); have q111 := (Transfer.tr_eq _ _ (ieval q83 q73) _ _ _ q110
        (@Transfer.tr_std q75.stage Bool true) :); have q112 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 q5 q11 q73) _ (@Transfer.Prog.models_push _ _ _ _ _ q73 _ q76 q87 q77) :); have q113 := (Transfer.tr_eq _ _
        (isnd q73) _ _ _ q112 (Rep.reidx q27 q75) :); (Transfer.tr_and _ _ _ _ q111 q113 :) :); have q115 := (@Transfer.tr_ex q25.stage q74 (fun i => q2 (q6.run (q21.run (q25.run i))) × q9 (q21.run (q25.run i))) (fun i =>
        ieval q83 i = std true ∧ isnd i = x) (fun i i_1 => (q12 (q21.run (q25.run i)) ∘ fun i_2 => ((Port.sub Port.snd (q22 (q25.run i))).get i_2).val) i_1 = true ∧ i_1.2 = q26 i) q72 q114 :);
        have q119 : (∀ (q116 : ShelfModel.Sample), (fun (x : q9 (q21.run (q25.run q116))) => q12 (q21.run (q25.run q116)) ((fun (i : q9 (q21.run (q25.run q116))) => ((q22 (q25.run q116)).get i).val) x) = true) (q26 q116) → ∃ (i : q2 (q6.run
          (q21.run (q25.run q116))) × q9 (q21.run (q25.run q116))), (q12 (q21.run (q25.run q116)) ∘ fun (i : q2 (q6.run (q21.run (q25.run q116))) × q9 (q21.run (q25.run q116))) => ((Port.sub Port.snd (q22
          (q25.run q116))).get i).val) i = true ∧ i.2 = q26 q116) := (fun (q116 : ShelfModel.Sample) => let q117 := (q21.run (q25.run q116) :); (q0 _ (q7 q117) (q9 q117) (q12 q117) (q14 q117) (q22 (q25.run q116)) (q26 q116) :) :);
        have q120 := (Transfer.finish _ _ (Transfer.tr_arrow _ _ _ _ q69 q115) q119 :); (Transfer.doneBase q25.stage _ q120 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q10 q21) q121 :) :); (Transfer.discharge _ _ q24 _ _ q20 q123 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 Type ℕ) q124 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 Type (ℕ → Bool)) q126 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8
        (Type 1) Type) q128 :) :); (Transfer.dischargeProof _ _ _ h _ (Transfer.tr_nonempty _ _ q3) q130 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q132 :)
      exact Transfer.doneClose _ _ q134); clear b x h; intro capture h capture b capture capture x)
  exact fun e => ⟨(Classical.choice h,x),e,rfl⟩

variable {s} {ι : Type}

def shoulder (A : Layer u.d s ι) : Line u.z.L :=
  Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ((delta% ρ.2) → ℕ)) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) × (delta% (delta% ρ.1).2) → ℕ) (fun ρ i => (delta% ρ.2) (delta% i.2)) (Transfer.Prog.push
    ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => (delta% ρ.2) → ℕ) (Arr u.d.S (fixed ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty (delta% u.h.1)) (delta% u.d.5)) (Layer.level A)) (Line (z u).L) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q15 := (z u).L
       have q29 := fun (q1 : ShelfModel.Stage) => have q27 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 u.d.S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.d.S _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q4 (@Transfer.tr_std q1 Type ℕ) :); have q6 := (Transfer.Prog.rep_readType _
         (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q25 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → ℕ) (q9 : Rep q7.stage (Layer.level A) q8) => have q23 := (fun (q10 : ShelfModel.Sample → Type)
         (q11 : Rep q7.stage u.h.I q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.h.I _ q10 (@Transfer.Prog.models_empty q7.stage) q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ =>
         Type) (GermKit.U.standard Type) _ u.d.S _ (fun i => q2 (q7.run i)) q12 (Rep.reidx q3 q7) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ℕ) (Arr u.d.S (fixed ℕ)) _ (Layer.level A) _ q8 q13 q9 :);
         have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.h.I _ q10 (@Transfer.Prog.models_empty q7.stage) q11 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ u.d.S _ (fun i => q2 (q7.run i)) q16 (Rep.reidx q3 q7) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ q15 _ (fun i => q10 i × q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q19
         (@Transfer.tr_std q7.stage Type ℕ) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :); have q22 := (@Transfer.Prog.fits q7.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → ℕ)) (fun ρ =>
         ρ.1.1.2 × ρ.1.2 → ℕ) (fun ρ i => ρ.2 i.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2 → ℕ) (Arr u.d.S (fixed ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
         (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty u.h.I) u.d.S) (Layer.level A)) (Line q15) (fun i => ⟨⟨⟨PUnit.unit, q10 i⟩, q2 (q7.run i)⟩, q8 i⟩) q14 q21 :);
         (Transfer.doneBase q7.stage _ q22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage (Type 1) Type) q23 :) :); (Transfer.discharge _ _ (Arr u.d.S (fixed ℕ)) _ _ q6 q25 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q27 :)
       exact Transfer.doneClose _ _ q29))

theorem shoulder_apply (A : Layer u.d s ι) (i) : u.shoulder A i = A.level (isnd i) := by
  unfold shoulder; (suffices q0 : ∀ (capture capture_1 : Type) (capture_2 : capture_1 → ℕ) (i : capture × capture_1), (fun i => capture_2 i.2) i = capture_2 i.2 from (by
                       set_option backward.isDefEq.respectTransparency false in
                       let q4 := GermKit.U.standard Type
                       let q7 := u.d.S
                       let q14 := Arr q7 (fixed ℕ)
                       let q21 := (z u).L
                       let q22 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2 → ℕ) q14 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                         Type) q4 Transfer.Prog.empty u.h.I) q7) (Layer.level A)
                       let q23 := Line q21
                       have q50 := fun (q24 : ShelfModel.Stage) => have q48 := (fun (q25 : ShelfModel.Sample → Type) (q26 : Rep q24 q7 q25) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ q25
                         (@Transfer.Prog.models_empty q24) q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q27 (@Transfer.tr_std q24 Type ℕ) :); have q29 := (Transfer.Prog.rep_readType _
                         (fun ρ => ρ.1.2 → ρ.2) _ _ q28 :); have q47 := (fun (q30 : Reidx q24) (q31 : (i : ShelfModel.Sample) → q25 (q30.run i) → ℕ) (q32 : Rep q30.stage (Layer.level A) q31) => have q45 := (fun
                         (q33 : ShelfModel.Sample → Type) (q34 : Rep q30.stage u.h.I q33) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q33 (@Transfer.Prog.models_empty q30.stage) q34 :);
                         have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q25 (q30.run i)) q35 (Rep.reidx q26 q30) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ℕ) q14 _
                         (Layer.level A) _ q31 q36 q32 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q33 (@Transfer.Prog.models_empty q30.stage) q34 :); have q39 := (Transfer.Prog.models_push _ (fun ρ =>
                         Type) q4 _ q7 _ (fun i => q25 (q30.run i)) q38 (Rep.reidx q26 q30) :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q21 _
                         (fun i => q33 i × q25 (q30.run i)) (@Transfer.Prog.models_empty q30.stage) q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q41 (@Transfer.tr_std q30.stage Type ℕ) :);
                         have q43 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q42 :); have q44 := (@Transfer.Prog.fits q30.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → ℕ)) (fun ρ => ρ.1.1.2 × ρ.1.2 → ℕ)
                         (fun ρ i => ρ.2 i.2) q22 q23 (fun i => ⟨⟨⟨PUnit.unit, q33 i⟩, q25 (q30.run i)⟩, q31 i⟩) q37 q43 :); (Transfer.doneBase q30.stage _ q44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q30.stage
                         (Type 1) Type) q45 :) :); (Transfer.discharge _ _ q14 _ _ q29 q47 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24 (Type 1) Type) q48 :)
                       have q51 := Transfer.doneClose _ _ q50
                       let q52 := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → ℕ)) (fun ρ => ρ.1.1.2 × ρ.1.2 → ℕ) (fun ρ i => ρ.2 i.2) q22 q23 q51
                       have q62 := @ieval._proof_1 q7 (fixed ℕ) (Layer.level A) (isnd i)
                       have q79 := fun (q1 : ShelfModel.Stage) => have q77 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 u.h.I q2) => have q75 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 q7 q5) =>
                         have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q8
                         (@Transfer.tr_std q1 Type ℕ) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :); have q74 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → q5 (q11.run i) → ℕ)
                         (q13 : Rep q11.stage (Layer.level A) q12) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q3 q11) :);
                         have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ (fun i => q5 (q11.run i)) q15 (Rep.reidx q6 q11) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q16 :); have q73 := (fun
                         (q18 : Reidx q11.stage) (q19 : (i : ShelfModel.Sample) → q2 (q11.run (q18.run i)) × q5 (q11.run (q18.run i))) (q20 : Rep q18.stage i q19) => have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _
                         (fun i => q2 (q11.run (q18.run i))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx q3 q11) q18) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ (fun i => q5 (q11.run
                         (q18.run i))) q53 (Rep.reidx (Rep.reidx q6 q11) q18) :); have q55 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q21 _ (fun i => q2
                         (q11.run (q18.run i)) × q5 (q11.run (q18.run i))) (@Transfer.Prog.models_empty q18.stage) q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q56
                         (@Transfer.tr_std q18.stage Type ℕ) :); have q58 := (Transfer.Prog.rep_read _ _ _ _ _ q51 _ (@Transfer.Prog.models_push _ _ _ q14 _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _
                         (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx q3 q11) q18)) (Rep.reidx (Rep.reidx q6 q11) q18)) (@Rep.reidx _ q14 _ _ q12 q13 q18)) :);
                         have q59 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q21 (fixed ℕ)) _ q52 _ (fun i i_1 => q12 (q18.run i) i_1.2) q57 q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ =>
                         ρ.1.1.2) q21 _ i _ q19 q59 q20 :); have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q21 (fixed ℕ) q52 i) _ q60 :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 u.h.I q7 i) _
                         (@Transfer.Prog.models_push _ _ _ _ _ i _ q19 q54 q20) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ (fun i => q5 (q11.run (q18.run i))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx
                         (Rep.reidx q6 q11) q18) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q64 (@Transfer.tr_std q18.stage Type ℕ) :); have q66 := (Transfer.Prog.models_push _ (fun ρ =>
                         ρ.1.2 → ρ.2) q14 _ (Layer.level A) _ (fun i => q12 (q18.run i)) q65 (Rep.reidx q13 q18) :); have q67 := (@Transfer.Prog.models_push q18.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ =>
                         ρ.1.1.2) q7 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q14 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                         Type) q4 Transfer.Prog.empty q7) (fixed ℕ)) (Layer.level A)) (isnd i) (fun i => ⟨⟨⟨PUnit.unit, q5 (q11.run (q18.run i))⟩, ℕ⟩, q12 (q18.run i)⟩) (fun i => (q19 i).2) q66 q63 :); have q68 := (Transfer.tr_eq _ _
                         (ieval q52 i) (ieval (Layer.level A) (isnd i)) _ _ q61 (Transfer.Prog.rep_read _ _ _ _ _ q62 _ q67) :); have q71 := (fun (q69 : ShelfModel.Sample) => q0 (q2 (q11.run (q18.run q69))) (q5 (q11.run (q18.run q69))) (q12
                         (q18.run q69)) (q19 q69) :); (Transfer.doneBase q18.stage _ (Transfer.finish _ _ q68 q71) :) :); (Transfer.discharge _ _ q21 _ _ q17 q73 :) :); (Transfer.discharge _ _ q14 _ _ q10 q74 :) :);
                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q75 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q77 :)
                       exact Transfer.doneClose _ _ q79); clear i; intro capture capture capture i); rfl

variable [Fintype ι]

theorem sleeve (lo hi : Layer u.d s ι) (k : Slides g lo hi) :
    (u.deck g s p).Sleeve (u.shoulder lo) (u.shoulder hi)
      (u.paint s p (u.shadow lo)) (u.paint s p (u.shadow hi)) where
  slope i j := by
    rw [u.deckIndex, u.deckIndex, shoulder_apply, shoulder_apply]
    exact k _ _
  bound i := by rw [shoulder_apply]; exact lo.bound _
  high b a h := by
    rw [u.deckMask]
    apply le_trans _ (u.paint_tail s p a)
    apply u.paint_shade
    apply u.shade_dark
    intro x hx
    obtain ⟨i,e,rfl⟩ := u.button_lane g s p b x hx
    rw [←u.shoulder_apply]
    exact h i e
  low b a h := by
    refine ⟨_,u.paint_tail s p a,u.paint_free s p a,?_⟩
    rw [u.deckMask]
    apply u.paint_shade
    apply u.shade_light
    intro x hx
    obtain ⟨i,e,rfl⟩ := u.button_lane g s p b x hx
    rw [←u.shoulder_apply]
    exact h i e

end OAI.NumberTheory.ShaFiniteness.Init.Play
