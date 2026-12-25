-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.Jets.Pricing
public import OAI.NumberTheory.ShaFiniteness.Jets.Drive

/- Modified from ShaFiniteness.Jets.Drive; see also credits in ShaFiniteness. -/

/-!
## Eligibility and cost of forward transfers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits EC NSA Pas Classical

lemma wheel_ndV (u : ParamV) : (wheelV u).Nodup := by
  rw [wheelV, List.nodup_cons]
  exact ⟨by simp, (List.nodup_finRange _).map (by simp [Function.Injective])⟩

lemma wheel_lengthV (u : ParamV) : (wheelV u).length = u.cap+1 := by simp [wheelV]

variable {u : ParamV} {M : Type} {D : ActDataV u} {s : ℝ}

lemma shift_commuteV (l : LayoutV u M) (f g) : Commute (l.shift f) (l.shift g) := by
  rw [Commute,SemiconjBy,← l.shift_add,← l.shift_add,add_comm]

namespace WorkshopV

variable (W : WorkshopV D s) (F : Raw.Factory D.arena) (l : LayoutV u M) (S : SwitchV D.arena M)

lemma bend_bend (i j) : Commute (W.bend l S i) (W.bend l S j) := by
  rw [Commute, SemiconjBy]
  simp only [bend,twistV,Op.inflate_control,Op.control_mul]
  apply congrArg Op.control
  (suffices q0 : ∀ (capture : Type), ∀ (x11 : ℕ), ∀ (x12 : Port capture (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast x11 * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy
     (Nat.cast x11 * ParamV.jScale u s i)))), ∀ (x13 : Port capture (ParamV.Grid u (ParamV.lvl u j) × Fin (upDy (Nat.cast x11 * ParamV.jScale u s j) ^ (u.dim + 1)) × Fin (upDy (Nat.cast x11 * ParamV.jScale u s j)))), @Eq (capture → Gate)
     (fun (x14 : capture) => @HMul.hMul Gate Gate Gate (@instHMul Gate Gate.instGroup.toMulOneClass.toMul) (((fun c => SwitchV.gatesV S l i c.1) ∘ x12.get) x14) (((fun c => SwitchV.gatesV S l j c.1) ∘ x13.get) x14)) (fun (x14 : capture) =>
     @HMul.hMul Gate Gate Gate (@instHMul Gate Gate.instGroup.toMulOneClass.toMul) (((fun c => SwitchV.gatesV S l j c.1) ∘ x13.get) x14) (((fun c => SwitchV.gatesV S l i c.1) ∘ x12.get) x14)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q5 := D.S
      let q8 := D.n
      let q10 := ParamV.lvl u i
      let q12 := u.dim + 1
      let q13 := ParamV.j u q8 s i
      have q14 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow q12 q13
      let q18 := q13 ^ q12
      let q21 := HFin q18
      let q25 := HPadV u.dim q13
      let q28 := StationV u q8 s i
      let q34 := station W i
      let q36 := ParamV.lvl u j
      let q39 := ParamV.j u q8 s j
      have q40 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow q12 q39
      let q44 := q39 ^ q12
      let q47 := HFin q44
      let q51 := HPadV u.dim q39
      let q54 := StationV u q8 s j
      let q60 := station W j
      let q65 := fixed Gate
      let q71 := Arr q5 q65
      have q72 := @ActDataV.nf u D
      have q73 := @ActDataV.gal u D
      have q74 := twistV._proof_1 u q10 q13 (SwitchV.gatesV S l i)
      let q75 := Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => ParamV.Grid u q10 × Fin (ρ.2 ^ q12) × Fin ρ.2 → Gate) (fun ρ c => SwitchV.gatesV S l i c.1) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q13)
        (Arr (HCoordV u q10 q13) q65) q74
      let q76 := icomp q75 (hpGet q34)
      have q83 := twistV._proof_1 u q36 q39 (SwitchV.gatesV S l j)
      let q84 := Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => ParamV.Grid u q36 × Fin (ρ.2 ^ q12) × Fin ρ.2 → Gate) (fun ρ c => SwitchV.gatesV S l j c.1) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q39)
        (Arr (HCoordV u q36 q39) q65) q83
      let q85 := icomp q84 (hpGet q60)
      have q96 := fun (q61 : ShelfModel.Stage) => have q94 := (fun (q62 : ShelfModel.Sample → Type) (q63 : Rep q61 q5 q62) => have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q62 (@Transfer.Prog.models_empty q61) q63 :);
        have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q65 _ (fun i => Gate) q64 (@Transfer.tr_std q61 Type Gate) :); have q67 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q66 :); have q93 := (fun
        (q68 : Reidx q61) (q69 : (i : ShelfModel.Sample) → q62 (q68.run i) → Gate) (q70 : Rep q68.stage q76 q69) => have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q62 (q68.run i))
        (@Transfer.Prog.models_empty q68.stage) (Rep.reidx q63 q68) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q65 _ (fun i => Gate) q77 (@Transfer.tr_std q68.stage Type Gate) :);
        have q79 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q78 :); have q92 := (fun (q80 : Reidx q68.stage) (q81 : (i : ShelfModel.Sample) → q62 (q68.run (q80.run i)) → Gate) (q82 : Rep q80.stage q85 q81) =>
        have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q62 (q68.run (q80.run i))) (@Transfer.Prog.models_empty q80.stage) (Rep.reidx (Rep.reidx q63 q68) q80) :); have q87 := (Transfer.Prog.models_push _
        (fun ρ => ρ.2 → Gate) q71 _ q76 _ (fun i => q69 (q80.run i)) q86 (Rep.reidx q70 q80) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Gate) q71 _ q85 _ q81 q87 q82 :); have q89 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q65 _ (fun i => Gate) q86 (@Transfer.tr_std q80.stage Type Gate) :); have q90 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q89 :); have q91 := (@Transfer.Prog.fits q80.stage
        ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Gate)) × (ρ.1.2 → Gate)) (fun ρ => ρ.1.1.2 → Gate) (fun ρ i => ρ.1.2 i * ρ.2 i) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Gate)) (fun ρ => ρ.1.2 → Gate) q71
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Gate) q71 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q5) q76) q85) q71 (fun i => ⟨⟨⟨PUnit.unit, q62 (q68.run (q80.run i))⟩, q69
        (q80.run i)⟩, q81 i⟩) q88 q90 :); (Transfer.doneBase q80.stage _ q91 :) :); (Transfer.discharge _ _ q71 _ _ q79 q92 :) :); (Transfer.discharge _ _ q71 _ _ q67 q93 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q61 (Type 1) Type) q94 :)
      have q158 := fun (q133 : ShelfModel.Stage) => have q156 := (fun (q134 : ShelfModel.Sample → Type) (q135 : Rep q133 q5 q134) => have q136 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q134
        (@Transfer.Prog.models_empty q133) q135 :); have q137 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q65 _ (fun i => Gate) q136 (@Transfer.tr_std q133 Type Gate) :); have q138 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q137 :); have q155 := (fun (q139 : Reidx q133) (q140 : (i : ShelfModel.Sample) → q134 (q139.run i) → Gate) (q141 : Rep q139.stage q85 q140) => have q142 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _
        (fun i => q134 (q139.run i)) (@Transfer.Prog.models_empty q139.stage) (Rep.reidx q135 q139) :); have q143 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q65 _ (fun i => Gate) q142 (@Transfer.tr_std q139.stage Type Gate) :);
        have q144 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q143 :); have q154 := (fun (q145 : Reidx q139.stage) (q146 : (i : ShelfModel.Sample) → q134 (q139.run (q145.run i)) → Gate) (q147 : Rep q145.stage q76 q146) =>
        have q148 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q134 (q139.run (q145.run i))) (@Transfer.Prog.models_empty q145.stage) (Rep.reidx (Rep.reidx q135 q139) q145) :);
        have q149 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Gate) q71 _ q85 _ (fun i => q140 (q145.run i)) q148 (Rep.reidx q141 q145) :); have q150 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Gate) q71 _ q76 _ q146 q149 q147 :);
        have q151 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q65 _ (fun i => Gate) q148 (@Transfer.tr_std q145.stage Type Gate) :); have q152 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q151 :);
        have q153 := (@Transfer.Prog.fits q145.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Gate)) × (ρ.1.2 → Gate)) (fun ρ => ρ.1.1.2 → Gate) (fun ρ i => ρ.1.2 i * ρ.2 i) (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Gate)) (fun ρ => ρ.1.2 → Gate) q71 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Gate) q71 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q5) q85) q76) q71
        (fun i => ⟨⟨⟨PUnit.unit, q134 (q139.run (q145.run i))⟩, q140 (q145.run i)⟩, q146 i⟩) q150 q152 :); (Transfer.doneBase q145.stage _ q153 :) :); (Transfer.discharge _ _ q71 _ _ q144 q154 :) :);
        (Transfer.discharge _ _ q71 _ _ q138 q155 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q133 (Type 1) Type) q156 :)
      have q170 := fun (q1 : ShelfModel.Stage) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed (ParamV.Grid u q10)) _ (fun i => ParamV.Grid u q10) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type
        (ParamV.Grid u q10)) :); have q168 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q5 q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q166 := (fun
        (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 q8 q6) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q8 _ q6 (@Transfer.Prog.models_empty q1) q7 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q8
        (ParamV.jScale u s i)) _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ (fun i_1 => upDy (Nat.cast (q6 i_1) * ParamV.jScale u s i)) (@Transfer.Prog.models_empty q1) q16 :);
        have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q18 _ (fun i_1 => upDy (Nat.cast (q6 i_1) * ParamV.jScale u s i) ^ q12 :) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q14 _ q17) :);
        have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q19 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q21 _ (fun i_1 => Fin (upDy (Nat.cast (q6 i_1) * ParamV.jScale u s i) ^ q12) :)
        (@Transfer.Prog.models_empty q1) q20 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin q13) _ (fun i_1 => Fin (upDy (Nat.cast (q6 i_1) * ParamV.jScale u s i))) q22
        (@Transfer.Prog.rep_readType q1 _ _ _ _ q17) :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q23 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q25 _ (fun i_1 => Fin (upDy (Nat.cast
        (q6 i_1) * ParamV.jScale u s i) ^ q12) × Fin (upDy (Nat.cast (q6 i_1) * ParamV.jScale u s i)) :) q11 q24 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q26 :); have q29 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ q28 _ (fun i_1 => ParamV.Grid u q10 × Fin (upDy (Nat.cast (q6 i_1) * ParamV.jScale u s i) ^ q12) × Fin (upDy (Nat.cast (q6 i_1) * ParamV.jScale u s i)) :) q9 q27 :); have q30 := (Transfer.Prog.rep_readType _
        (fun ρ => Port ρ.1.2 ρ.2) _ _ q29 :); have q165 := (fun (q31 : Reidx q1) (q32 : ((i_1 : ShelfModel.Sample) → Port (q2 (q31.run i_1)) (ParamV.Grid u q10 × Fin (upDy (Nat.cast (q6 (q31.run i_1)) * ParamV.jScale u s i) ^ q12) × Fin
        (upDy (Nat.cast (q6 (q31.run i_1)) * ParamV.jScale u s i))) :)) (q33 : Rep q31.stage q34 q32) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q31.run i)) (@Transfer.Prog.models_empty q31.stage)
        (Rep.reidx q3 q31) :); have q37 := (@Transfer.tr_std q31.stage Type (ParamV.Grid u q36) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed (ParamV.Grid u q36)) _ (fun i => ParamV.Grid u q36)
        (@Transfer.Prog.models_empty q31.stage) q37 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q8 _ (fun i => q6 (q31.run i)) (@Transfer.Prog.models_empty q31.stage) (Rep.reidx q7 q31) :);
        have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q8 (ParamV.jScale u s j)) _ q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q39 _ (fun i => upDy (Nat.cast (q6
        (q31.run i)) * ParamV.jScale u s j)) (@Transfer.Prog.models_empty q31.stage) q42 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q44 _ (fun i => upDy (Nat.cast (q6 (q31.run i)) * ParamV.jScale u s j) ^ q12 :)
        (@Transfer.Prog.models_empty q31.stage) (Transfer.Prog.rep_read _ _ _ _ _ q40 _ q43) :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q45 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q47 _
        (fun i => Fin (upDy (Nat.cast (q6 (q31.run i)) * ParamV.jScale u s j) ^ q12) :) (@Transfer.Prog.models_empty q31.stage) q46 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin q39) _ (fun i => Fin (upDy (Nat.cast
        (q6 (q31.run i)) * ParamV.jScale u s j))) q48 (@Transfer.Prog.rep_readType _ _ _ _ _ q43) :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q49 :); have q52 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q51 _ (fun i => Fin (upDy (Nat.cast (q6 (q31.run i)) * ParamV.jScale u s j) ^ q12) × Fin (upDy (Nat.cast (q6 (q31.run i)) * ParamV.jScale u s j)) :) q38 q50 :); have q53 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q52 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q54 _ (fun i => ParamV.Grid u q36 × Fin (upDy (Nat.cast (q6 (q31.run i)) * ParamV.jScale u s j) ^ q12) × Fin (upDy (Nat.cast (q6
        (q31.run i)) * ParamV.jScale u s j)) :) q35 q53 :); have q56 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q55 :); have q164 := (fun (q57 : Reidx q31.stage) (q58 : ((i : ShelfModel.Sample) → Port (q2 (q31.run
        (q57.run i))) (ParamV.Grid u q36 × Fin (upDy (Nat.cast (q6 (q31.run (q57.run i))) * ParamV.jScale u s j) ^ q12) × Fin (upDy (Nat.cast (q6 (q31.run (q57.run i))) * ParamV.jScale u s j))) :)) (q59 : Rep q57.stage q60 q58) =>
        have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q31.run (q57.run i))) (@Transfer.Prog.models_empty q57.stage) (Rep.reidx (Rep.reidx q3 q31) q57) :); have q98 := (@Transfer.tr_std q57.stage Type
        (ParamV.Grid u q10) :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed (ParamV.Grid u q10)) _ (fun i => ParamV.Grid u q10) (@Transfer.Prog.models_empty q57.stage) q98 :);
        have q100 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ (fun i_1 => upDy (Nat.cast (q6 (q31.run (q57.run i_1))) * ParamV.jScale u s i)) (@Transfer.Prog.models_empty q57.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _
        (dyLen._proof_1 q8 (ParamV.jScale u s i)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q8 _ _ (@Transfer.Prog.models_empty q57.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx q7 q31) q57))) :); have q101 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ q18 _ (fun i_1 => upDy (Nat.cast (q6 (q31.run (q57.run i_1))) * ParamV.jScale u s i) ^ q12 :) (@Transfer.Prog.models_empty q57.stage) (Transfer.Prog.rep_read _ _ _ _ _ q14 _ q100) :);
        have q102 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q101 :); have q103 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q21 _ (fun i_1 => Fin (upDy (Nat.cast (q6 (q31.run
        (q57.run i_1))) * ParamV.jScale u s i) ^ q12) :) (@Transfer.Prog.models_empty q57.stage) q102 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin q13) _ (fun i_1 => Fin (upDy (Nat.cast (q6 (q31.run
        (q57.run i_1))) * ParamV.jScale u s i))) q103 (@Transfer.Prog.rep_readType _ _ _ _ _ q100) :); have q105 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q104 :); have q106 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q25 _ (fun i_1 => Fin (upDy (Nat.cast (q6 (q31.run (q57.run i_1))) * ParamV.jScale u s i) ^ q12) × Fin (upDy (Nat.cast (q6 (q31.run (q57.run i_1))) * ParamV.jScale u s i)) :) q99 q105 :);
        have q107 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q106 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q28 _ (fun i_1 => ParamV.Grid u q10 × Fin (upDy (Nat.cast (q6 (q31.run
        (q57.run i_1))) * ParamV.jScale u s i) ^ q12) × Fin (upDy (Nat.cast (q6 (q31.run (q57.run i_1))) * ParamV.jScale u s i)) :) q97 q107 :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q65 _ (fun i => Gate) q108
        (@Transfer.tr_std q57.stage Type Gate) :); have q110 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q28 q65) _ q75 _ (fun i_1 c => SwitchV.gatesV S l i c.1) q109 (@Transfer.Prog.rep_read _ _ _ _ _ _ q74 _ q100) :);
        have q111 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 q5 q28 q34) _ (@Transfer.Prog.models_push _ _ _ _ _ q34 _ _ q108 (@Rep.reidx _ _ _ q34 q32 q33 q57)) :); have q112 := (@Transfer.Prog.models_push q57.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Arr q5 q28) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q28 q65)
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q5) q28) q65) q75)
        (hpGet q34) ((fun i_1 => ⟨⟨⟨⟨PUnit.unit, q2 (q31.run (q57.run i_1))⟩, ParamV.Grid u q10 × Fin (upDy (Nat.cast (q6 (q31.run (q57.run i_1))) * ParamV.jScale u s i) ^ q12) × Fin (upDy (Nat.cast (q6 (q31.run
        (q57.run i_1))) * ParamV.jScale u s i))⟩, Gate⟩, fun c => SwitchV.gatesV S l i c.1⟩ : (ShelfModel.Sample → (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.2 → ρ.2))) :) (fun i_1 => (q32
        (q57.run i_1)).get) q110 q111 :); have q113 := (Transfer.Prog.rep_read _ _ _ _ _ (@icomp._proof_1 q5 q28 q65 q75 (hpGet q34)) _ q112 :); have q114 := (@Transfer.Prog.models_push ((q57.stage : ShelfModel.Stage) :)
        ((_ : PUnit.{1}) × Type) (((fun ρ => ρ.2 → Gate) : ((_ : PUnit.{1}) × Type → Type)) :) ((q71 : Obj) :) (((Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q5) : (Transfer.Prog.Env ((_ : PUnit.{1}) × Type))) :)
        ((q76 : (Obj.El q71)) :) (((fun i => ⟨PUnit.unit, q2 (q31.run (q57.run i))⟩) : (ShelfModel.Sample → (_ : PUnit.{1}) × Type)) :) (((fun i_1 => (fun c => SwitchV.gatesV S l i c.1) ∘ (q32
        (q57.run i_1)).get) : ((i : ShelfModel.Sample) → q2 (q31.run (q57.run i)) → Gate)) :) q97 q113 :); have q115 := (@Transfer.tr_std q57.stage Type (ParamV.Grid u q36) :); have q116 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
        (fixed (ParamV.Grid u q36)) _ (fun i => ParamV.Grid u q36) (@Transfer.Prog.models_empty q57.stage) q115 :); have q117 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q39 _ (fun i => upDy (Nat.cast (q6 (q31.run
        (q57.run i))) * ParamV.jScale u s j)) (@Transfer.Prog.models_empty q57.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 q8 (ParamV.jScale u s j)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q8 _ _
        (@Transfer.Prog.models_empty q57.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx q7 q31) q57))) :); have q118 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q44 _ (fun i => upDy (Nat.cast (q6 (q31.run
        (q57.run i))) * ParamV.jScale u s j) ^ q12 :) (@Transfer.Prog.models_empty q57.stage) (Transfer.Prog.rep_read _ _ _ _ _ q40 _ q117) :); have q119 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q118 :);
        have q120 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q47 _ (fun i => Fin (upDy (Nat.cast (q6 (q31.run (q57.run i))) * ParamV.jScale u s j) ^ q12) :) (@Transfer.Prog.models_empty q57.stage) q119 :);
        have q121 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin q39) _ (fun i => Fin (upDy (Nat.cast (q6 (q31.run (q57.run i))) * ParamV.jScale u s j))) q120 (@Transfer.Prog.rep_readType _ _ _ _ _ q117) :);
        have q122 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q121 :); have q123 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q51 _ (fun i => Fin (upDy (Nat.cast (q6 (q31.run
        (q57.run i))) * ParamV.jScale u s j) ^ q12) × Fin (upDy (Nat.cast (q6 (q31.run (q57.run i))) * ParamV.jScale u s j)) :) q116 q122 :); have q124 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q123 :);
        have q125 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q54 _ (fun i => ParamV.Grid u q36 × Fin (upDy (Nat.cast (q6 (q31.run (q57.run i))) * ParamV.jScale u s j) ^ q12) × Fin (upDy (Nat.cast (q6 (q31.run
        (q57.run i))) * ParamV.jScale u s j)) :) q97 q124 :); have q126 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q65 _ (fun i => Gate) q125 (@Transfer.tr_std q57.stage Type Gate) :); have q127 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.2 → ρ.2) (Arr q54 q65) _ q84 _ (fun i c => SwitchV.gatesV S l j c.1) q126 (@Transfer.Prog.rep_read _ _ _ _ _ _ q83 _ q117) :); have q128 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 q5 q54 q60) _
        (@Transfer.Prog.models_push _ _ _ _ _ q60 _ q58 q125 q59) :); have q129 := (@Transfer.Prog.models_push q57.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Arr q5 q54)
        (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q54 q65) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
        (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q5) q54) q65) q84) (hpGet q60) ((fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q31.run (q57.run i))⟩, ParamV.Grid u q36 × Fin (upDy (Nat.cast (q6 (q31.run
        (q57.run i))) * ParamV.jScale u s j) ^ q12) × Fin (upDy (Nat.cast (q6 (q31.run (q57.run i))) * ParamV.jScale u s j))⟩, Gate⟩, fun c =>
        SwitchV.gatesV S l j c.1⟩ : (ShelfModel.Sample → (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.2 → ρ.2))) :) (fun i => (q58 i).get) q127 q128 :); have q130 := (Transfer.Prog.rep_read _ _ _ _ _
        (@icomp._proof_1 q5 q54 q65 q84 (hpGet q60)) _ q129 :); have q131 := (@Transfer.Prog.models_push ((q57.stage : ShelfModel.Stage) :) ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Gate)) (((fun ρ =>
        ρ.1.2 → Gate) : ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Gate) → Type)) :) ((q71 : Obj) :) (((Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Gate) q71 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty q5) q76) : (Transfer.Prog.Env ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Gate)))) :) ((q85 : (Obj.El q71)) :) (((fun i_1 => ⟨⟨PUnit.unit, q2 (q31.run (q57.run i_1))⟩, (fun c =>
        SwitchV.gatesV S l i c.1) ∘ (q32 (q57.run i_1)).get⟩) : (ShelfModel.Sample → (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Gate))) :) (((fun i => (fun c => SwitchV.gatesV S l j c.1) ∘ (q58 i).get) : ((i : ShelfModel.Sample) → q2 (q31.run
        (q57.run i)) → Gate)) :) q114 q130 :); have q132 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q96) _ q131 :); have q159 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q158) _
        (@Transfer.Prog.models_push _ _ _ q71 _ q76 _ _ (@Transfer.Prog.models_push _ _ _ q71 _ q85 _ _ q97 q130) q113) :); have q162 := (fun (q160 : ShelfModel.Sample) => q0 (q2 (q31.run (q57.run q160))) (q6 (q31.run (q57.run q160))) (q32
        (q57.run q160)) (q58 q160) :); have q163 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q132 q159) q162 :); (Transfer.doneBase q57.stage _ q163 :) :); (Transfer.discharge _ _ (HP q5 q54) _ _ q56 q164 :) :);
        (Transfer.discharge _ _ (HP q5 q28) _ _ q30 q165 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q166 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q168 :)
      exact Transfer.doneClose _ _ q170); intro capture capture capture capture)
  funext
  simp only [Function.comp_apply, SwitchV.gatesV,gatesV]
  exact (shift_commuteV l _ _).eq

lemma shift_bend (i) (f : M → u.Γ) : Commute (Op.gate (l.shift f)) (W.bend l S i) := by
  rw [Commute, SemiconjBy, ← Op.control_const]
  simp only [bend,twistV,Op.inflate_control,Op.control_mul]
  apply congrArg Op.control
  (suffices q0 : ∀ (capture : Type), ∀ (x11 : ℕ), ∀ (x12 : Port capture (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast x11 * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast x11 * ParamV.jScale u s i)))), @Eq
     (capture → Gate) (fun (x13 : capture) => @HMul.hMul Gate Gate Gate (@instHMul Gate Gate.instGroup.toMulOneClass.toMul) ((fun x => LayoutV.shift l f) x13) (((fun c => SwitchV.gatesV S l i c.1) ∘ x12.get) x13)) (fun (x13 : capture) =>
     @HMul.hMul Gate Gate Gate (@instHMul Gate Gate.instGroup.toMulOneClass.toMul) (((fun c => SwitchV.gatesV S l i c.1) ∘ x12.get) x13) ((fun x => LayoutV.shift l f) x13)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q5 := D.S
      let q8 := D.n
      let q10 := ParamV.lvl u i
      let q12 := ParamV.j u q8 s i
      have q13 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow (u.dim + 1) q12
      let q17 := q12 ^ (u.dim + 1)
      let q20 := HFin q17
      let q24 := HPadV u.dim q12
      let q27 := StationV u q8 s i
      let q33 := station W i
      let q38 := fixed Gate
      let q44 := Arr q5 q38
      let q48 := (ActDataV.script D).S
      have q55 := fun (q45 : ShelfModel.Stage) => have q53 := (fun (q46 : ShelfModel.Sample → Type) (q47 : Rep q45 q48 q46) => have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q48 _ q46 (@Transfer.Prog.models_empty q45) q47 :);
        have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q38 _ (fun i => Gate) q49 (@Transfer.tr_std q45 Type Gate) :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q50 :);
        have q52 := (@Transfer.Prog.fits q45 ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Gate) (fun ρ x => LayoutV.shift l f) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q48) (Arr q48 q38) (fun i =>
        ⟨PUnit.unit, q46 i⟩) q49 q51 :); (Transfer.doneBase q45 _ q52 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q45 (Type 1) Type) q53 :)
      have q56 := Transfer.doneClose _ _ q55
      let q57 := Transfer.Prog.read ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Gate) (fun ρ x => LayoutV.shift l f) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q5) q44 q56
      have q64 := @ActDataV.nf u D
      have q65 := @ActDataV.gal u D
      have q66 := twistV._proof_1 u q10 q12 (SwitchV.gatesV S l i)
      let q67 := Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => ParamV.Grid u q10 × Fin (ρ.2 ^ (u.dim + 1)) × Fin ρ.2 → Gate) (fun ρ c => SwitchV.gatesV S l i c.1) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
        (fixed ℕ) Transfer.Prog.empty q12) (Arr (HCoordV u q10 q12) q38) q66
      let q68 := icomp q67 (hpGet q33)
      have q79 := fun (q34 : ShelfModel.Stage) => have q77 := (fun (q35 : ShelfModel.Sample → Type) (q36 : Rep q34 q5 q35) => have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q35 (@Transfer.Prog.models_empty q34) q36 :);
        have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q38 _ (fun i => Gate) q37 (@Transfer.tr_std q34 Type Gate) :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q39 :); have q76 := (fun
        (q41 : Reidx q34) (q42 : (i : ShelfModel.Sample) → q35 (q41.run i) → Gate) (q43 : Rep q41.stage q57 q42) => have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q35 (q41.run i))
        (@Transfer.Prog.models_empty q41.stage) (Rep.reidx q36 q41) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q38 _ (fun i => Gate) q58 (@Transfer.tr_std q41.stage Type Gate) :);
        have q60 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q59 :); have q75 := (fun (q61 : Reidx q41.stage) (q62 : (i : ShelfModel.Sample) → q35 (q41.run (q61.run i)) → Gate) (q63 : Rep q61.stage q68 q62) =>
        have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q35 (q41.run (q61.run i))) (@Transfer.Prog.models_empty q61.stage) (Rep.reidx (Rep.reidx q36 q41) q61) :); have q70 := (Transfer.Prog.models_push _
        (fun ρ => ρ.2 → Gate) q44 _ q57 _ (fun i => q42 (q61.run i)) q69 (Rep.reidx q43 q61) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Gate) q44 _ q68 _ q62 q70 q63 :); have q72 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q38 _ (fun i => Gate) q69 (@Transfer.tr_std q61.stage Type Gate) :); have q73 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q72 :); have q74 := (@Transfer.Prog.fits q61.stage
        ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Gate)) × (ρ.1.2 → Gate)) (fun ρ => ρ.1.1.2 → Gate) (fun ρ i => ρ.1.2 i * ρ.2 i) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Gate)) (fun ρ => ρ.1.2 → Gate) q44
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Gate) q44 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q5) q57) q68) q44 (fun i => ⟨⟨⟨PUnit.unit, q35 (q41.run (q61.run i))⟩, q42
        (q61.run i)⟩, q62 i⟩) q71 q73 :); (Transfer.doneBase q61.stage _ q74 :) :); (Transfer.discharge _ _ q44 _ _ q60 q75 :) :); (Transfer.discharge _ _ q44 _ _ q40 q76 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q34 (Type 1) Type) q77 :)
      have q125 := fun (q100 : ShelfModel.Stage) => have q123 := (fun (q101 : ShelfModel.Sample → Type) (q102 : Rep q100 q5 q101) => have q103 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q101
        (@Transfer.Prog.models_empty q100) q102 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q38 _ (fun i => Gate) q103 (@Transfer.tr_std q100 Type Gate) :); have q105 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q104 :); have q122 := (fun (q106 : Reidx q100) (q107 : (i : ShelfModel.Sample) → q101 (q106.run i) → Gate) (q108 : Rep q106.stage q68 q107) => have q109 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _
        (fun i => q101 (q106.run i)) (@Transfer.Prog.models_empty q106.stage) (Rep.reidx q102 q106) :); have q110 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q38 _ (fun i => Gate) q109 (@Transfer.tr_std q106.stage Type Gate) :);
        have q111 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q110 :); have q121 := (fun (q112 : Reidx q106.stage) (q113 : (i : ShelfModel.Sample) → q101 (q106.run (q112.run i)) → Gate) (q114 : Rep q112.stage q57 q113) =>
        have q115 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q101 (q106.run (q112.run i))) (@Transfer.Prog.models_empty q112.stage) (Rep.reidx (Rep.reidx q102 q106) q112) :);
        have q116 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Gate) q44 _ q68 _ (fun i => q107 (q112.run i)) q115 (Rep.reidx q108 q112) :); have q117 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Gate) q44 _ q57 _ q113 q116 q114 :);
        have q118 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q38 _ (fun i => Gate) q115 (@Transfer.tr_std q112.stage Type Gate) :); have q119 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q118 :);
        have q120 := (@Transfer.Prog.fits q112.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Gate)) × (ρ.1.2 → Gate)) (fun ρ => ρ.1.1.2 → Gate) (fun ρ i => ρ.1.2 i * ρ.2 i) (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Gate)) (fun ρ => ρ.1.2 → Gate) q44 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Gate) q44 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q5) q68) q57) q44
        (fun i => ⟨⟨⟨PUnit.unit, q101 (q106.run (q112.run i))⟩, q107 (q112.run i)⟩, q113 i⟩) q117 q119 :); (Transfer.doneBase q112.stage _ q120 :) :); (Transfer.discharge _ _ q44 _ _ q111 q121 :) :);
        (Transfer.discharge _ _ q44 _ _ q105 q122 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q100 (Type 1) Type) q123 :)
      have q136 := fun (q1 : ShelfModel.Stage) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed (ParamV.Grid u q10)) _ (fun i => ParamV.Grid u q10) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type
        (ParamV.Grid u q10)) :); have q134 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q5 q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q132 := (fun
        (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 q8 q6) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q8 _ q6 (@Transfer.Prog.models_empty q1) q7 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q8
        (ParamV.jScale u s i)) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q12 _ (fun i_1 => upDy (Nat.cast (q6 i_1) * ParamV.jScale u s i)) (@Transfer.Prog.models_empty q1) q15 :);
        have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q17 _ (fun i_1 => upDy (Nat.cast (q6 i_1) * ParamV.jScale u s i) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q13 _ q16) :);
        have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q18 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q20 _ (fun i_1 => Fin (upDy (Nat.cast (q6 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) :)
        (@Transfer.Prog.models_empty q1) q19 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin q12) _ (fun i_1 => Fin (upDy (Nat.cast (q6 i_1) * ParamV.jScale u s i))) q21
        (@Transfer.Prog.rep_readType q1 _ _ _ _ q16) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q22 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q24 _ (fun i_1 => Fin (upDy (Nat.cast
        (q6 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q6 i_1) * ParamV.jScale u s i)) :) q11 q23 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q25 :);
        have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q27 _ (fun i_1 => ParamV.Grid u q10 × Fin (upDy (Nat.cast (q6 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast
        (q6 i_1) * ParamV.jScale u s i)) :) q9 q26 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q28 :); have q131 := (fun (q30 : Reidx q1) (q31 : ((i_1 : ShelfModel.Sample) → Port (q2 (q30.run i_1))
        (ParamV.Grid u q10 × Fin (upDy (Nat.cast (q6 (q30.run i_1)) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q6 (q30.run i_1)) * ParamV.jScale u s i))) :)) (q32 : Rep q30.stage q33 q31) =>
        have q80 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q30.run i)) (@Transfer.Prog.models_empty q30.stage) (Rep.reidx q3 q30) :); have q81 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Gate) q44 _ q57 _
        (fun i x => LayoutV.shift l f) q80 (@Transfer.Prog.rep_read _ _ _ _ _ q44 q56 _ q80) :); have q82 := (@Transfer.tr_std q30.stage Type (ParamV.Grid u q10) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed
        (ParamV.Grid u q10)) _ (fun i => ParamV.Grid u q10) (@Transfer.Prog.models_empty q30.stage) q82 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q12 _ (fun i_1 => upDy (Nat.cast (q6
        (q30.run i_1)) * ParamV.jScale u s i)) (@Transfer.Prog.models_empty q30.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 q8 (ParamV.jScale u s i)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q8 _ _
        (@Transfer.Prog.models_empty q30.stage) (@Rep.reidx q1 _ _ _ q6 q7 q30))) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q17 _ (fun i_1 => upDy (Nat.cast (q6
        (q30.run i_1)) * ParamV.jScale u s i) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q30.stage) (Transfer.Prog.rep_read _ _ _ _ _ q13 _ q84) :); have q86 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q85 :);
        have q87 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q20 _ (fun i_1 => Fin (upDy (Nat.cast (q6 (q30.run i_1)) * ParamV.jScale u s i) ^ (u.dim + 1)) :) (@Transfer.Prog.models_empty q30.stage) q86 :);
        have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin q12) _ (fun i_1 => Fin (upDy (Nat.cast (q6 (q30.run i_1)) * ParamV.jScale u s i))) q87 (@Transfer.Prog.rep_readType _ _ _ _ _ q84) :);
        have q89 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q88 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q24 _ (fun i_1 => Fin (upDy (Nat.cast (q6
        (q30.run i_1)) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q6 (q30.run i_1)) * ParamV.jScale u s i)) :) q83 q89 :); have q91 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q90 :);
        have q92 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q27 _ (fun i_1 => ParamV.Grid u q10 × Fin (upDy (Nat.cast (q6 (q30.run i_1)) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q6
        (q30.run i_1)) * ParamV.jScale u s i)) :) q80 q91 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q38 _ (fun i => Gate) q92 (@Transfer.tr_std q30.stage Type Gate) :); have q94 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.2 → ρ.2) (Arr q27 q38) _ q67 _ (fun i_1 c => SwitchV.gatesV S l i c.1) q93 (@Transfer.Prog.rep_read _ _ _ _ _ _ q66 _ q84) :); have q95 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 q5 q27 q33) _
        (@Transfer.Prog.models_push _ _ _ _ _ q33 _ q31 q92 q32) :); have q96 := (@Transfer.Prog.models_push q30.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Arr q5 q27)
        (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q27 q38) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
        (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q5) q27) q38) q67) (hpGet q33) ((fun i_1 => ⟨⟨⟨⟨PUnit.unit, q2 (q30.run i_1)⟩, ParamV.Grid u q10 × Fin (upDy (Nat.cast (q6
        (q30.run i_1)) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q6 (q30.run i_1)) * ParamV.jScale u s i))⟩, Gate⟩, fun c =>
        SwitchV.gatesV S l i c.1⟩ : (ShelfModel.Sample → (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.2 → ρ.2))) :) (fun i_1 => (q31 i_1).get) q94 q95 :); have q97 := (Transfer.Prog.rep_read _ _ _ _ _
        (@icomp._proof_1 q5 q27 q38 q67 (hpGet q33)) _ q96 :); have q98 := (@Transfer.Prog.models_push ((q30.stage : ShelfModel.Stage) :) ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Gate)) (((fun ρ =>
        ρ.1.2 → Gate) : ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Gate) → Type)) :) ((q44 : Obj) :) (((Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Gate) q44 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty q5) q57) : (Transfer.Prog.Env ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Gate)))) :) ((q68 : (Obj.El q44)) :) (((fun i => ⟨⟨PUnit.unit, q2 (q30.run i)⟩, fun x =>
        LayoutV.shift l f⟩) : (ShelfModel.Sample → (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Gate))) :) (((fun i_1 => (fun c => SwitchV.gatesV S l i c.1) ∘ (q31 i_1).get) : ((i : ShelfModel.Sample) → q2 (q30.run i) → Gate)) :) q81 q97 :);
        have q99 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q79) _ q98 :); have q126 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q125) _ (@Transfer.Prog.models_push _ _ _ q44 _ q57 _ _
        (@Transfer.Prog.models_push _ _ _ q44 _ q68 _ _ q80 q97) (@Transfer.Prog.rep_read _ _ _ _ _ q44 q56 _ q80)) :); have q129 := (fun (q127 : ShelfModel.Sample) => q0 (q2 (q30.run q127)) (q6 (q30.run q127)) (q31 q127) :);
        have q130 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q99 q126) q129 :); (Transfer.doneBase q30.stage _ q130 :) :); (Transfer.discharge _ _ (HP q5 q27) _ _ q29 q131 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type ℕ) q132 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q134 :)
      exact Transfer.doneClose _ _ q136); intro capture capture capture)
  funext
  simp only [Function.comp_apply, SwitchV.gatesV,gatesV]
  exact (shift_commuteV l _ _).eq

lemma bend_station (i) : OnPort (W.station i) (W.bend l S i) := ⟨_,rfl⟩

lemma raw_bend {i j} (hne : i ≠ j) (P a) :
    Commute (W.raw F i P a) (W.bend l S j) :=
  (W.raw_on ..).commute (W.raw_pure ..) (W.bend_station ..) (W.orth_both hne.symm).symm

lemma bend_term {i j} (hne : i ≠ j) (P a) :
    Commute (W.bend l S i) (W.term F l S j P a) :=
  let h := W.bend_bend l S i j
  ((inverseR h).mul_right (W.raw_bend F l S hne.symm P a).symm).mul_right h

/-- We only need commutation with a term that hasn't begun its path. -/
lemma center_term {i j} (hne : i ≠ j) {P} (hp : (F.table i).Site P) (Q a) :
    Commute (W.term F l S i P (F.quiet i)) (W.term F l S j Q a) :=
  let h := W.bend_term F l S hne Q a
  let k := W.raw_bend F l S hne P (F.quiet i)
  let g := (W.raw_station F i hp).commute (W.raw_pure ..) (W.raw_on F j Q a) (W.orth_both hne)
  ((inverseL h).mul_left (((inverseR k).mul_right g).mul_right k)).mul_left h

lemma term_supported (i P a) : (W.term F l S i P a).Supported l.safe := by
  have h : (W.bend l S i).Supported l.safe := by
    rw [bend_eq]
    apply Arch.FrameV.bend_supported
    intro
    simp only [SwitchV.gatesV,gatesV]
    exact l.mark_shift _
  exact (h.inverse.mul_subgroup ((W.raw_pure ..).supported_subgroup l.safe)).mul_subgroup h

private lemma eligible_of {safe : Subgroup Gate} {X : D.script.R} (hs : X.Supported safe)
    {L R C : D.script.R} (hl : TwoWay D.n L) (hr : TwoWay D.n R)
    (hc : C.Rat D.n) (hp : C.Pure) (hu : IsUnit C) (e : X = L*C*R) :
    Eligible D.n safe X :=
  ⟨e.symm ▸ (hl.1.mul hu).mul hr.1, e.symm ▸ (hl.2.1.mul hc).mul hr.2.1,
    hs,hs.inverse, _,_,_,hl,hr,hc,hp,hu,e⟩

variable {P : u.Index → D.arena.Zone} (hP : ∀ i, (F.table i).Site (P i))
include hP

lemma eligible (σ) (a) : Eligible D.n l.safe (W.ride F l S σ P a) := by
  let π := (permV D l σ)⁻¹
  let U := wheelV u
  have hπ : π ∈ l.safe := by
    apply l.safe.inv_mem
    unfold permV
    split
    · exact l.mark_perm _
    · exact l.mark_dummyGate
  have hs : (W.ride F l S σ P a).Supported l.safe :=
    (run_closed (p := fun x : D.script.R => x.Supported l.safe)
      (Op.pure_one.supported_subgroup l.safe)
      Op.Supported.mul_subgroup
      (fun i => W.term_supported F l S i (P i) (a i))).mul_subgroup
      ((Op.supported_gate π).mono (Set.singleton_subset_iff.mpr hπ))
  let left i := Ring.inverse (W.bend l S i)
  let center i := W.raw F i (P i) (a i)
  have hL : TwoWay D.n (run U left) := by
    refine run_closed TwoWay.one TwoWay.mul (fun i => ?_)
    unfold left; rw [bend_eq,Arch.FrameV.bend_inverse]
    exact Arch.FrameV.bend_twoWay ..
  have hR : TwoWay D.n (run U (W.bend l S)) := by
    refine run_closed TwoWay.one TwoWay.mul (fun i => ?_)
    rw [bend_eq]
    exact Arch.FrameV.bend_twoWay ..
  refine eligible_of hs hL (hR.mul (TwoWay.gate π)) (C := run U center) ?_ ?_ ?_ ?_
  · exact run_closed Op.rat_one Op.Rat.mul (fun i => W.raw_rat F i (hP i) (a i))
  · exact run_closed Op.pure_one Op.Pure.mul (fun i => W.raw_pure ..)
  · exact run_closed isUnit_one IsUnit.mul (fun i => W.raw_unit F i _ (hP i))
  rw [← mul_assoc, ← run_mul (wheel_ndV u), ← run_mul (wheel_ndV u)]
  · rfl
  · exact fun _ _ h => (inverseR (W.bend_bend ..)).mul_right (W.raw_bend F l S h.symm _ _).symm
  · exact fun _ _ h => inverseR (W.raw_bend F l S h _ _)

lemma onPool (σ) : OnPort W.pool (W.ride F l S σ P F.quiet) := by
  refine OnPort.mul (run_closed OnPort.one OnPort.mul (fun i => ?_)) (OnPort.gate _)
  apply OnPort.larger (q' := PoolV.port _ _ _ i)
  rw [term,bend_inv]
  refine (OnPort.mul ⟨_,rfl⟩ (W.raw_station F i (hP i))).mul (W.bend_station ..)

omit hP

lemma idle (σ) (hz : ∀ i, S.z i σ = 0) :
    W.hub F l S σ = Op.gate ((permV D l σ)⁻¹) := by
  simp [hub,ride,hz,term_zero]

set_option maxHeartbeats 4000000 in
lemma clears (σ) :
    Clears D.n (s * u.X^39) (W.hub F l S σ) := by
  (set_option backward.isDefEq.respectTransparency false in
   let q1 := (ActDataV.script D).S
   let q2 := D.toSpectator
   let q3 := ParamV.cap u
   have q4 := @ActDataV.nf u D
   have q5 := @ActDataV.gal u D
   have q6 := @run_cons (Script.R (ActDataV.script D)) (ParamV.Index u) Op.instRingOfHIdxOfGroup.toMonoid none (List.map some (List.finRange q3)) (fun i => term W F l S i (S.z i σ) (Raw.Factory.quiet F i))
   let q7 := q2.n
   have q8 := @congrArg _ Prop _ _ (fun _a => Clears q7 (s * ParamV.X u ^ 39) (_a * Op.gate (permV D l σ)⁻¹)) q6
   have q9 := @FloorSemiring.instCharZero ℝ Real.instRing.toSemiring Real.partialOrder FloorRing.toFloorSemiring
   have q10 := @CharP.cast_eq_zero _ _ _ (@CharP.ofCharZero _ _ q9)
   let q11 : ℝ := Nat.cast q3
   let q12 := s / q11
   have q13 := congrFun' (@congrArg _ (ℝ → ℝ) _ _ HMul.hMul q10) q12
   have q14 := Eq.trans q13 (@zero_mul ℝ instMulZeroClassOfSemiring q12)
   have q15 := @congrArg _ (Op q1 (ActDataV.script D).K Gate → Prop) _ _ (Clears q7) q14
   have q16 := @congrArg _ ((Option (Fin q3) → Op q1 (ActDataV.script D).K Gate) → Op q1 (ActDataV.script D).K Gate) _ _ run (@List.map_nil (Fin q3) (Option (Fin q3)) some)
   have q17 := congrFun' q16 (fun i => term W F l S i (S.z i σ) (Raw.Factory.quiet F i))
   have q18 := @run_nil (Op q2.S (↥D.K) Gate) (Option (Fin q3)) Op.instRingOfHIdxOfGroup.toMonoid (fun i => term W F l S i (S.z i σ) (Raw.Factory.quiet F i))
   have q19 := @Op.good_one q1 _ Gate _ Gate.instGroup q2.idx q7 q4
   have q20 := @Op.cost_one q1 _ Gate _ Gate.instGroup q2.idx q4 q7
   have q21 := Eq.mpr (id (congr q15 (Eq.trans q17 q18))) (@Clears.free _ _ _ _ _ _ q4 q19 q20)
   have q32 := @Nat.cast_one ℝ Real.instRing.toAddGroupWithOne.toAddMonoidWithOne
   have q36 := @Distrib.rightDistribClass ℝ instDistribOfSemiring
   have q39 := @one_mul ℝ instMulZeroOneClassOfSemiring.toMulOneClass q12
   have q44 := fun (q22 : Fin q3) (q23 : List (Fin q3)) (q24 : Clears q7 (Nat.cast (List.length q23) * q12) (run (List.map some q23) fun i => term W F l S i (S.z i σ) (Raw.Factory.quiet F i))) => have q25 := (@List.map_cons (Fin q3) (Option
     (Fin q3)) some q22 q23 :); have q26 := (@congrArg _ Prop _ _ (fun _a => Clears q7 (Nat.cast (List.length (q22 :: q23)) * q12) (run _a fun i => term W F l S i (S.z i σ) (Raw.Factory.quiet F i))) q25 :); have q27 := (@run_cons (Op q1
     (ActDataV.script D).K Gate) (Option (Fin q3)) Op.instRingOfHIdxOfGroup.toMonoid (some q22) (List.map some q23) (fun i => term W F l S i (S.z i σ) (Raw.Factory.quiet F i)) :); have q28 := (@congrArg _ Prop _ _ (fun _a => Clears q7
     (Nat.cast (List.length (q22 :: q23)) * q12) _a) q27 :); have q29 := (@congrArg _ Prop _ _ (fun _a => Clears q7 (Nat.cast _a * q12) ((fun i => term W F l S i (S.z i σ) (Raw.Factory.quiet F i)) (some q22) * run (List.map some q23)
     fun i => term W F l S i (S.z i σ) (Raw.Factory.quiet F i))) (@List.length_cons (Fin q3) q22 q23) :); have q30 := (@Nat.cast_add ℝ Real.instRing.toAddGroupWithOne.toAddMonoidWithOne (List.length q23) 1 :);
     have q31 := (@congrArg _ Prop _ _ (fun _a => Clears q7 (_a * q12) ((fun i => term W F l S i (S.z i σ) (Raw.Factory.quiet F i)) (some q22) * run (List.map some q23) fun i => term W F l S i (S.z i σ) (Raw.Factory.quiet F i))) q30 :);
     have q33 := (@congrArg _ Prop _ _ (fun _a => Clears q7 ((Nat.cast (List.length q23) + _a) * q12) ((fun i => term W F l S i (S.z i σ) (Raw.Factory.quiet F i)) (some q22) * run (List.map some q23) fun i => term W F l S i (S.z i σ)
     (Raw.Factory.quiet F i))) q32 :); have q34 := (@add_comm ℝ Real.instAddCommSemigroup.toAddCommMagma (Nat.cast (List.length q23)) 1 :); have q35 := (@congrArg _ Prop _ _ (fun _a => Clears q7 (_a * q12) ((fun i => term W F l S i
     (S.z i σ) (Raw.Factory.quiet F i)) (some q22) * run (List.map some q23) fun i => term W F l S i (S.z i σ) (Raw.Factory.quiet F i))) q34 :); have q37 := (@add_mul _ _ _ q36 1 (Nat.cast (List.length q23)) q12 :);
     have q38 := (@congrArg _ Prop _ _ (fun _a => Clears q7 _a ((fun i => term W F l S i (S.z i σ) (Raw.Factory.quiet F i)) (some q22) * run (List.map some q23) fun i => term W F l S i (S.z i σ) (Raw.Factory.quiet F i))) q37 :);
     have q40 := (@congrArg _ Prop _ _ (fun _a => Clears q7 (_a + Nat.cast (List.length q23) * q12) ((fun i => term W F l S i (S.z i σ) (Raw.Factory.quiet F i)) (some q22) * run (List.map some q23) fun i => term W F l S i (S.z i σ)
     (Raw.Factory.quiet F i))) q39 :); have q41 := (@Clears.mul _ _ _ _ _ _ _ _ _ q4 (Spectator.fits q2) (@term_clears u M D s W F l S (some q22) σ) q24 :); have q42 := (Eq.mpr (id q35) (Eq.mpr (id q38) (Eq.mpr (id q40) q41)) :);
     have q43 := (Eq.mpr (id q29) (Eq.mpr (id q31) (Eq.mpr (id q33) q42)) :); (Eq.mpr (id q26) (Eq.mpr (id q28) q43) :)
   have q45 := @List.rec (Fin q3) (fun L => Clears q7 (Nat.cast (List.length L) * q12) (run (List.map some L) fun i => term W F l S i (S.z i σ) (Raw.Factory.quiet F i))) q21 q44 (List.finRange q3)
   have q46 := @Clears.mul _ _ _ _ _ _ _ _ _ q4 (Spectator.fits q2) (@term_clears u M D s W F l S none σ) q45
   have q47 := @Op.good_gate q1 _ Gate _ Gate.instGroup q2.idx q7 q4 ((permV D l σ)⁻¹)
   have q48 := @Op.cost_gate q1 _ Gate _ Gate.instGroup q2.idx q4 q7 ((permV D l σ)⁻¹)
   have q49 := @Clears.mul _ _ _ _ _ _ _ _ _ q4 (Spectator.fits q2) q46 (@Clears.free _ _ _ _ _ _ q4 q47 q48)
   have q50 := @congrArg _ Prop _ _ (fun _a => _a + Nat.cast (List.length (List.finRange q3)) * q12 + 0 ≤ s * ParamV.X u ^ 39) (shareV.eq_1 u s)
   have q51 := @congrArg _ Prop _ _ (fun _a => s * ParamV.X u ^ 38 + Nat.cast _a * q12 + 0 ≤ s * ParamV.X u ^ 39) (@List.length_finRange q3)
   let q53 : ℝ := Nat.cast (Param.r u.base)
   let q54 := Real.log q53
   have q55 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999996967982026024362009002293235400715705463533890000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 390000 q54)
   have q56 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 235883736749594542872811277871701724181299199999999999999999999999999999999999999999999999999999997898205140440087744640389670779776127027321692548 1 + HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q55
   let q57 : ℝ := Nat.cast u.base.t
   let q58 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q57
   let q59 := HeckeWeil.Money.scale 10000 q58 + HeckeWeil.Money.scale 3402823669209384634633746074317682114560000 (Real.log 1)
   let q60 := q53 ^ 39
   let q61 := Real.log q60
   let q62 := HeckeWeil.Money.scale 10000 q61
   let q63 := q60 * s
   let q64 := Real.log q63
   let q65 := HeckeWeil.Money.scale 10000 q64
   let q66 := q59 + (q62 + q65)
   let q67 := q53 ^ 38
   let q68 := Real.log q67
   let q69 := HeckeWeil.Money.scale 10000 q68
   let q70 := HeckeWeil.Money.scale 10000 (Real.log s) + q69
   let q71 := q67 * s
   let q72 := Real.log q71
   let q73 := HeckeWeil.Money.scale 10000 q72
   let q74 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q57)
   let q75 := HeckeWeil.Money.scale 10000 q74
   let q76 := q73 + q75
   let q77 := Real.log q58
   let q78 := HeckeWeil.Money.scale 3402823669209384634633746074317682114560000 q77
   let q79 := HeckeWeil.Money.scale 3402823669209384634633746074317682114560000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q78
   let q80 := Real.log q57
   let q81 := HeckeWeil.Money.scale 3402823669209384634633746074317682114560000 q80
   let q82 := q81 + HeckeWeil.Money.scale 3402823669209384634633746074317682114560000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let q83 := q79 + q82
   let q84 := q70 + q76 + q83
   have q85 := HeckeWeil.Money.payLeft _ _ _ q84 _ (HeckeWeil.Money.payLeft _ _ _ q66 _ q56)
   let q86 := HeckeWeil.Money.scale 0 q54
   let q87 := HeckeWeil.Money.scale 235883736749594542872811277871701724181299199999999999999999999999999999999999999999999999999999997898205140440087744640389670779776127027321692548 1 + HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (q86 + HeckeWeil.Money.scale 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999996967982026024362009002293235400715705463533890000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q88 := HeckeWeil.Money.scale 390000 q54
   let q89 := HeckeWeil.Money.scale 235883736749594542872811277871701724181299199999999999999999999999999999999999999999999999999999997898205140440087744640389670779776127027321692548 1 + HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (q88 + HeckeWeil.Money.scale 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999996967982026024362009002293235400715705463533890000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q66
   have q90 := HeckeWeil.Money.payScale 10000 39 (q87 + q66 + q84) (q89 + q84) q54 q85
   have q91 := HeckeWeil.Money.payRight _ _ _ q87 _ (@HeckeWeil.Money.payRight 10000 _ _ q59 q61 (@HeckeWeil.Money.payLeft 10000 q62 _ q65 q61 (@HeckeWeil.Money.payLeaf 10000 10000 q61)))
   have q92 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q53 39)
   have q93 := HeckeWeil.Money.payLe _ _ _ _ _ _ q90 (HeckeWeil.Money.payLeft _ _ _ q84 _ q91) q92
   have q94 := HeckeWeil.Money.payLeft _ _ _ q83 _ (@HeckeWeil.Money.payLeft 10000 _ q70 q76 q68 (@HeckeWeil.Money.payRight 10000 _ q69 _ q68 (@HeckeWeil.Money.payLeaf 0 10000 q68)))
   let q95 := HeckeWeil.Money.scale 20000 q61 + q65
   let q96 := q59 + q95
   let q97 := q87 + q96
   have q98 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999996967982026024362009002293235400715705463533890000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 380000 q54)
   have q99 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 235883736749594542872811277871701724181299199999999999999999999999999999999999999999999999999999997898205140440087744640389670779776127027321692548 1 + HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q98
   let q100 := HeckeWeil.Money.scale 0 q68
   let q101 := HeckeWeil.Money.scale 10000 (Real.log s) + q100
   let q102 := q101 + q76
   let q103 := q102 + q83
   have q104 := HeckeWeil.Money.payLeft _ _ _ q103 _ (HeckeWeil.Money.payLeft _ _ _ q96 _ q99)
   let q105 := HeckeWeil.Money.scale 380000 q54
   let q106 := q105 + HeckeWeil.Money.scale 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999996967982026024362009002293235400715705463533890000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   let q107 := HeckeWeil.Money.scale 235883736749594542872811277871701724181299199999999999999999999999999999999999999999999999999999997898205140440087744640389670779776127027321692548 1 + HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q106 + q96 + q103
   have q108 := HeckeWeil.Money.payScale 10000 38 (q97 + q103) q107 q54 q104
   have q109 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog q53 38)
   have q110 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q97 _ q94) q108 q109
   have q111 := HeckeWeil.Money.payLeaf 235849708512902449026464940410958547360153599999999999999999999999999999999999999999999999999999997898205140440087744640389670779776127027321692548 34028236692093846346337460743176821145600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have q112 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q111
   have q113 := HeckeWeil.Money.payLeft _ _ _ q96 _ (HeckeWeil.Money.payLeft _ _ _ q106 _ q112)
   let q114 := HeckeWeil.Money.scale 235849708512902449026464940410958547360153599999999999999999999999999999999999999999999999999999997898205140440087744640389670779776127027321692548 1 + HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q106
   let q115 := q114 + q96
   let q116 := q115 + q103
   have q117 := HeckeWeil.Money.payScale 3402823669209384634633746074317682114560000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q116 q107 1
     (HeckeWeil.Money.payLeft _ _ _ q103 _ q113)
   have q118 := HeckeWeil.Money.payLeaf 3402823669209384634633746074317682114560000 3402823669209384634633746074317682114560000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q119 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 235849708512902449026464940410958547360153599999999999999999999999999999999999999999999999999999997898205140440087744640389670779776127027321692548 1) _ q118
   have q120 := HeckeWeil.Money.payLeft _ _ _ q96 _ (HeckeWeil.Money.payLeft _ _ _ q106 _ q119)
   have q121 := HeckeWeil.Money.payScale 3402823669209384634633746074317682114560000 1 q116
     (HeckeWeil.Money.scale 235849708512902449026464940410958547360153599999999999999999999999999999999999999999999999999999997898205140440087744640389670779776127027321692548 1 + HeckeWeil.Money.scale 6805647338418769269267492148635364229120000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q106 + q96 + q103)
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ q103 _ q120)
   have q122 := HeckeWeil.Money.payLe _ _ _ _ _ _ q117 q121 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
   have q123 := HeckeWeil.Money.payRight _ _ _ q102 _ (@HeckeWeil.Money.payRight 3402823669209384634633746074317682114560000 q82 _ q79 _ (@HeckeWeil.Money.payRight 3402823669209384634633746074317682114560000 _ _ q81 _
     (@HeckeWeil.Money.payLeaf 3402823669209384634633746074317682114560000 3402823669209384634633746074317682114560000 _)))
   have q124 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q103 _ q120) (HeckeWeil.Money.payRight _ _ _ q115 _ q123) (@HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
   have q125 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q93 q110) (HeckeWeil.Money.stepLL _ _ _ q122 q124)
   have q126 := HeckeWeil.Money.payRight _ _ _ q114 _ (@HeckeWeil.Money.payLeft 3402823669209384634633746074317682114560000 q59 _ q95 _ (@HeckeWeil.Money.payRight 3402823669209384634633746074317682114560000 _ _ _ _
     (@HeckeWeil.Money.payLeaf 3402823669209384634633746074317682114560000 3402823669209384634633746074317682114560000 _)))
   let q127 := q79 + (q81 + HeckeWeil.Money.scale 6805647338418769269267492148635364229120000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
   let q128 := q102 + q127
   have q129 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 3402823669209384634633746074317682114560000 _) (HeckeWeil.Money.payLeft _ _ _ q128 _ q126) (HeckeWeil.Money.flipEq _ _ Real.log_one)
   have q130 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6805647338418769269267492148635364229120000 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 0 10000 q58)
   have q131 := HeckeWeil.Money.payRight _ _ _ q114 _ (HeckeWeil.Money.payLeft _ _ _ q95 _ q130)
   have q132 := HeckeWeil.Money.payRight _ _ _ q101 _ (@HeckeWeil.Money.payRight 10000 q75 _ q73 q74 (@HeckeWeil.Money.payLeaf 10000 10000 q74))
   let q133 := HeckeWeil.Money.scale 0 q58
   let q134 := q133 + HeckeWeil.Money.scale 6805647338418769269267492148635364229120000 (Real.log 1)
   let q135 := q114 + (q134 + q95)
   have q136 := HeckeWeil.Money.payRight _ _ _ q135 _ (HeckeWeil.Money.payLeft _ _ _ q127 _ q132)
   have q137 := HeckeWeil.Money.NormLemma.ticomm q57 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q138 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q139 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.rpLog _ _ _ q137 q138)
   have q140 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q128 _ q131) q136 q139
   have q141 := HeckeWeil.Money.payRight _ _ _ q114 _ (@HeckeWeil.Money.payRight 10000 _ q95 q134 q61 (@HeckeWeil.Money.payLeft 10000 q62 _ q65 q61 (@HeckeWeil.Money.payLeaf 10000 10000 q61)))
   let q142 := HeckeWeil.Money.scale 0 (Real.log s)
   let q143 := q142 + q100
   let q144 := HeckeWeil.Money.scale 20000 q74
   let q145 := q73 + q144
   let q146 := q143 + q145 + q127
   have q147 := HeckeWeil.Money.payLeft _ _ _ q100 _ (HeckeWeil.Money.payLeaf 0 10000 (Real.log s))
   have q148 := HeckeWeil.Money.payLeft 10000 q143 q101 q145 (Real.log s) q147
   have q149 := HeckeWeil.Money.payLeft 10000 (q143 + q145) (q101 + q145) q127 (Real.log s) q148
   have q150 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q146 _ q141) (HeckeWeil.Money.payRight _ _ _ q135 _ q149)
   have q151 := HeckeWeil.Money.payRight _ _ _ q114 _ (@HeckeWeil.Money.payRight 10000 _ _ q134 q64 (@HeckeWeil.Money.payRight 10000 q65 _ q62 q64 (@HeckeWeil.Money.payLeaf 10000 10000 q64)))
   have q152 := HeckeWeil.Money.DB.rpPos _ q57 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q153 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q57 q57
     (@HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr q57)))
   have q154 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q53) q153
   have q155 := HeckeWeil.Money.Translate.yes _ _ q154 (Param.r_eq u.base)
   have q156 := HeckeWeil.Money.stepTL _ _ _ q152 (HeckeWeil.Money.flipEq _ _ q155)
   have q157 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.oddSame q53 19) q156
   have q158 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q157 (@pos u D s W))
   have q159 := HeckeWeil.Money.payLe _ _ _ _ _ _ q150 (HeckeWeil.Money.payLeft _ _ _ q146 _ q151) (HeckeWeil.Money.flipEq _ _ q158)
   have q160 := HeckeWeil.Money.payRight _ _ _ q143 _ (@HeckeWeil.Money.payLeft 10000 _ q73 q144 q72 (@HeckeWeil.Money.payLeaf 0 10000 q72))
   let q161 := q62 + HeckeWeil.Money.scale 20000 q64
   let q162 := q134 + q161
   let q163 := q114 + q162
   have q164 := HeckeWeil.Money.payRight _ _ _ q163 _ (HeckeWeil.Money.payLeft _ _ _ q127 _ q160)
   have q165 := HeckeWeil.Money.payRight _ _ _ q142 _ (HeckeWeil.Money.payLeaf 0 10000 q68)
   let q166 := HeckeWeil.Money.scale 0 q72
   let q167 := q166 + q144
   have q168 := HeckeWeil.Money.payLeft 10000 q143 (q142 + q69) q167 q68 q165
   have q169 := HeckeWeil.Money.payRight _ _ _ q163 _ (HeckeWeil.Money.payLeft _ _ _ q127 _ q168)
   have q170 := HeckeWeil.Money.payLeft _ _ _ q69 _ (HeckeWeil.Money.payLeaf 0 10000 (Real.log s))
   have q171 := HeckeWeil.Money.payLeft 10000 (q142 + q69) q70 q167 (Real.log s) q170
   have q172 := HeckeWeil.Money.payRight _ _ _ q163 _ (HeckeWeil.Money.payLeft _ _ _ q127 _ q171)
   have q173 := HeckeWeil.Money.DB.mulPP _ _ (HeckeWeil.Money.DB.evenPos _ 38 q156) (@pos u D s W)
   have q174 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q173)
   have q175 := HeckeWeil.Money.payLe _ _ _ _ _ _ q164 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q169 q172) q174
   have q176 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q129 q140) (HeckeWeil.Money.stepLL _ _ _ q159 q175)
   have q177 := HeckeWeil.Money.payLeaf 0 3402823669209384634633746074317682114560000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q178 := HeckeWeil.Money.scale 0 q80
   let q179 := q178 + HeckeWeil.Money.scale 6805647338418769269267492148635364229120000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q180 := HeckeWeil.Money.payLeft _ _ _ q179 _ (HeckeWeil.Money.payLeft _ _ _ q78 _ q177)
   let q181 := q70 + q167
   have q182 := HeckeWeil.Money.payRight _ _ _ q163 _ (HeckeWeil.Money.payRight _ _ _ q181 _ q180)
   have q183 := HeckeWeil.Money.payLeaf 0 3402823669209384634633746074317682114560000 q80
   have q184 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6805647338418769269267492148635364229120000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q183
   have q185 := HeckeWeil.Money.payRight _ _ _ q181 _ (HeckeWeil.Money.payRight _ _ _ q79 _ q184)
   have q186 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q182 (HeckeWeil.Money.payRight _ _ _ q163 _ q185)
   have q187 := HeckeWeil.Money.payLeaf 3402823669209384634633746074317682114560000 3402823669209384634633746074317682114560000 q77
   have q188 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q187
   have q189 := HeckeWeil.Money.payRight _ _ _ q181 _ (HeckeWeil.Money.payLeft _ _ _ q179 _ q188)
   have q198 := fun (q190 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q191 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q193 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q190 :); have q194 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 48045692 _))) q191 :); have q197 := (fun (q192 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q195 := (HeckeWeil.Money.stepTL _ _ _ q194 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _
     (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q192) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q193 q195) :) :);
     (HeckeWeil.Money.refuteLe _ _ q197 :)
   have q199 := HeckeWeil.Money.protectCut _ q198 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have q200 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q201 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
     (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
     (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
   have q202 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q201
   have q203 := HeckeWeil.Money.NormLemma.tr _ _ _ q202 (@HeckeWeil.Money.NormLemma.ti1' _)
   have q204 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q203
   have q205 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q204) (HeckeWeil.Money.NormLemma.rr q57)
   have q206 := HeckeWeil.Money.Translate.yes _ _ q205 (Param.t_big u.base)
   have q207 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q206
   have q208 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q199 q207)
   have q209 := HeckeWeil.Money.payLe _ _ _ _ _ _ q186 (HeckeWeil.Money.payRight _ _ _ q163 _ q189) (HeckeWeil.Money.flipEq _ _ q208)
   have q210 := HeckeWeil.Money.payLeaf 3402823669209384634633746074317682114560000 235849708512902449026464940410958547360153599999999999999999999999999999999999999999999999999999997898201737616418535255755037033701809345207132548 1
   have q211 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q210
   have q212 := HeckeWeil.Money.payLeft _ _ _ q162 _ (HeckeWeil.Money.payLeft _ _ _ q106 _ q211)
   let q213 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 6805647338418769269267492148635364229120000 q77
   let q214 := q181 + (q213 + q179)
   let q215 := HeckeWeil.Money.scale 3402823669209384634633746074317682114560000 1 + HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q106 + q162 + q214
   have q216 := HeckeWeil.Money.payScale 34028236692093846346337460743176821145599999999999999999999999999999999999999999999999999999999999696753965894736478899979084841105440678864108 6931 q215 (q163 + q214) 1
     (HeckeWeil.Money.payLeft _ _ _ q214 _ q212)
   have q217 := HeckeWeil.Money.payLeaf 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999996967982026024362009002293235400715705463533890000 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999996967539658947364788999790848411054406788641080000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q218 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3402823669209384634633746074317682114560000 1 + HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payRight _ _ _ q105 _ q217)
   have q219 := HeckeWeil.Money.payLeft _ _ _ q214 _ (HeckeWeil.Money.payLeft _ _ _ q162 _ q218)
   let q220 := HeckeWeil.Money.scale 3402823669209384634633746074317682114560000 1 + HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (q105 + HeckeWeil.Money.scale 680564733841876926926749214863536422911999999999999999999999999999999999999999999999999999999999993935521684971726798002084083811770112252174970000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q162 + q214
   have q221 := HeckeWeil.Money.payScale 34028236692093846346337460743176821145599999999999999999999999999999999999999999999999999999999999696753965894736478899979084841105440678864108 10000 q215 q220 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) q219
   have q222 := HeckeWeil.Money.payLt _ _ _ _ _ _ q216 q221 HeckeWeil.Money.LogConst.lower
   have q223 := HeckeWeil.Money.payLeaf 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999996967539658947364788999790848411054406788641080000 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999996967982026024362009002293235400715705463533890000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q224 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3402823669209384634633746074317682114560000 1 + HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payRight _ _ _ q105 _ q223)
   have q225 := HeckeWeil.Money.payLeft _ _ _ q214 _ (HeckeWeil.Money.payLeft _ _ _ q162 _ q224)
   let q226 := q105 + HeckeWeil.Money.scale 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999996967539658947364788999790848411054406788641080000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   let q227 := HeckeWeil.Money.scale 3402823669209384634633746074317682114560000 1 + HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q226 + q162 + q214
   have q228 := HeckeWeil.Money.payScale 34028236692093846346337460743176821145599999999999999999999999999999999999999999999999999999999999696798202602436200900229323540071570546353389 10000 q227 q220 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) q225
   have q229 := HeckeWeil.Money.payLeaf 3402823669209384634633746074317682114560000 235883736749594542872811277871701724181299199999999999999999999999999999999999999999999999999999997898205140440087744640389670779776127027321692548 1
   have q230 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q229
   have q231 := HeckeWeil.Money.payLeft _ _ _ q162 _ (HeckeWeil.Money.payLeft _ _ _ q226 _ q230)
   let q232 := HeckeWeil.Money.scale 235883736749594542872811277871701724181299199999999999999999999999999999999999999999999999999999997898208543263756954025024304525850444709436252548 1 + HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q226 + q162
   have q233 := HeckeWeil.Money.payScale 34028236692093846346337460743176821145599999999999999999999999999999999999999999999999999999999999696798202602436200900229323540071570546353389 6932 q227 (q232 + q214) 1
     (HeckeWeil.Money.payLeft _ _ _ q214 _ q231)
   have q234 := HeckeWeil.Money.payLt _ _ _ _ _ _ q228 q233 HeckeWeil.Money.LogConst.upper
   have q235 := HeckeWeil.Money.payLeaf 3402823669209384634633746074317682114560000 3402823669209384634633746074317682114560000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q236 := HeckeWeil.Money.payRight _ _ _ q213 _ (HeckeWeil.Money.payRight _ _ _ q178 _ q235)
   have q237 := HeckeWeil.Money.payRight _ _ _ q232 _ (HeckeWeil.Money.payRight _ _ _ q181 _ q236)
   have q238 := HeckeWeil.Money.payRight _ _ _ q232 _ (@HeckeWeil.Money.payRight 3402823669209384634633746074317682114560000 _ _ q181 q80 (@HeckeWeil.Money.payRight 3402823669209384634633746074317682114560000 _ q82 q213 q80
     (@HeckeWeil.Money.payLeft 3402823669209384634633746074317682114560000 q178 q81 _ q80 q183)))
   have q239 := HeckeWeil.Money.payLe _ _ _ _ _ _ q237 q238 (@HeckeWeil.Money.DB.logPosLe _ q57 (@Real.exp_pos _) q206)
   have q240 := HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q209 q222) (HeckeWeil.Money.stepTL _ _ _ q234 q239)
   let q241 := q213 + q82
   have q242 := HeckeWeil.Money.payLeft _ _ _ q241 _ (@HeckeWeil.Money.payRight 10000 _ q167 q70 q74 (@HeckeWeil.Money.payRight 10000 q75 q144 q166 q74 (@HeckeWeil.Money.payLeaf 10000 10000 q74)))
   have q243 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999996967539658947364788999790848411054406788641080000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 380000 10000 q54)
   have q244 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 235883736749594542872811277871701724181299199999999999999999999999999999999999999999999999999999997898208543263756954025024304525850444709436252548 1 + HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q243
   let q245 := q70 + (q166 + q75)
   let q246 := q245 + q241
   have q247 := HeckeWeil.Money.payLeft _ _ _ q246 _ (HeckeWeil.Money.payLeft _ _ _ q162 _ q244)
   have q248 := HeckeWeil.Money.DB.logPosLe _ _ q152 (HeckeWeil.Money.flipEq _ _ q155)
   have q249 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q232 _ q242) q247 q248
   have q250 := HeckeWeil.Money.payLeaf 235883736749594542872811277871701724181299199999999999999999999999999999999999999999999999999999997898205140440087744640389670779776127027321692548 3402823669209384634633746074317682114560000 1
   have q251 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q250
   let q252 := q88 + HeckeWeil.Money.scale 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999996967975220377023590233023967908567070099304760000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q253 := HeckeWeil.Money.payLeft _ _ _ q162 _ (HeckeWeil.Money.payLeft _ _ _ q252 _ q251)
   have q254 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 3402823669209384634633746074317682114560000 _ q246 _ q77 (@HeckeWeil.Money.payRight 3402823669209384634633746074317682114560000 _ q241 q245 q77
     (@HeckeWeil.Money.payLeft 3402823669209384634633746074317682114560000 _ q213 q82 q77 q188))) (HeckeWeil.Money.payLeft _ _ _ q246 _ q253)
   have q255 := HeckeWeil.Money.payLeaf 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999996967539658947364788999790848411054406788641080000 435561429658801233233119497512663310663680000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q256 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 235883736749594542872811277871701724181299199999999999999999999999999999999999999999999999999999997898208543263756954025024304525850444709436252548 1 + HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payRight _ _ _ q88 _ q255)
   have q257 := HeckeWeil.Money.payLeft _ _ _ q246 _ (HeckeWeil.Money.payLeft _ _ _ q162 _ q256)
   let q258 := HeckeWeil.Money.scale 235883736749594542872811277871701724181299199999999999999999999999999999999999999999999999999999997898208543263756954025024304525850444709436252548 1 + HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (q88 + HeckeWeil.Money.scale 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999996967539658947364788999790848411054406788641080000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q162 + q246
   have q259 := HeckeWeil.Money.payScale 3402823669209384634633746074317682114560000 128 q258
     (HeckeWeil.Money.scale 235883736749594542872811277871701724181299199999999999999999999999999999999999999999999999999999997898208543263756954025024304525850444709436252548 1 + HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q252 + q162 + q246) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q257
   have q260 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q254 (HeckeWeil.Money.payNeg _ _ _ _ q259)
   let q261 := HeckeWeil.Money.scale 235883736749594542872811277871701724181299199999999999999999999999999999999999999999999999999999997898205140440087744640389670779776127027321692548 1 + HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q252
   let q262 := q261 + q162
   let q263 := q245 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q78 + q82)
   let q264 := q77 + 1 + -HeckeWeil.Money.scale 128 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q265 := HeckeWeil.Money.payScale 10000 340282366920938463463374607431768211456 (q262 + q263) q258 q264 q260
   have q266 := HeckeWeil.Money.payLe _ _ _ _ _ _ q265 (@HeckeWeil.Money.payLeft 10000 q262 _ q263 q58 (@HeckeWeil.Money.payRight 10000 q162 _ q261 q58 (@HeckeWeil.Money.payLeft 10000 q134 _ q161 q58 q130)))
     (@HeckeWeil.Money.Bridge.tangent _ q58 q77 (@HeckeWeil.Money.Bridge.right q58) 128 (HeckeWeil.Money.DB.mulPP _ _ q199 q207))
   have q267 := HeckeWeil.Money.payRight _ _ _ q261 _ (@HeckeWeil.Money.payLeft 3402823669209384634633746074317682114560000 q59 _ q161 _ (@HeckeWeil.Money.payRight 3402823669209384634633746074317682114560000 _ _ _ _
     (@HeckeWeil.Money.payLeaf 3402823669209384634633746074317682114560000 3402823669209384634633746074317682114560000 _)))
   have q268 := HeckeWeil.Money.payLeaf 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999996967975220377023590233023967908567070099304760000 6805647338418769269267492148635364229120000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q269 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 235883736749594542872811277871701724181299199999999999999999999999999999999999999999999999999999997898205140440087744640389670779776127027321692548 1 + HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payRight _ _ _ q88 _ q268)
   let q270 := q59 + q161
   have q271 := HeckeWeil.Money.payLeft _ _ _ q263 _ (HeckeWeil.Money.payLeft _ _ _ q270 _ q269)
   let q272 := HeckeWeil.Money.scale 235883736749594542872811277871701724181299199999999999999999999999999999999999999999999999999999997898205140440087744640389670779776127027321692548 1 + HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (q88 + HeckeWeil.Money.scale 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999996967982026024362009002293235400715705463533880000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q273 := q272 + q270
   have q274 := HeckeWeil.Money.payScale 3402823669209384634633746074317682114560000 2 (q261 + q270 + q263) (q273 + q263) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q271
   have q275 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q274 (@HeckeWeil.Money.payRight 3402823669209384634633746074317682114560000 q263 _ q273 _ (@HeckeWeil.Money.payRight 3402823669209384634633746074317682114560000 _ q83 q245 _
     (@HeckeWeil.Money.payLeft 3402823669209384634633746074317682114560000 _ q79 q82 _ (HeckeWeil.Money.payLeft _ _ _ q78 _ q177))))
   have q276 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q282 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 30715692 2500 1)
   have q286 := fun (q277 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q278 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q280 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _ (@HeckeWeil.Money.payLeft 30718192 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) q277 :); have q281 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (@HeckeWeil.Money.payScale 4431 10000 _ _ _ (@HeckeWeil.Money.payRight 44310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@HeckeWeil.Money.payScale 4431 6932 _ _ _ (@HeckeWeil.Money.payLeft 30715692 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 30715692 _))) q278 :); have q285 := (fun (q279 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q283 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (@HeckeWeil.Money.payScale 2500 4 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 10000 _))) q282 q279 :); have q284 := (HeckeWeil.Money.stepTT _ _ _ q280 (HeckeWeil.Money.stepTT _ _ _ q281 q283) :);
     (HeckeWeil.Money.crash _ q284 :) :); (HeckeWeil.Money.refuteLt _ _ q285 :)
   have q287 := HeckeWeil.Money.protectCut _ q286 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have q288 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q276 2) HeckeWeil.Money.DB.onePos q287
   have q289 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q263 _ q267) q275 q288
   have q290 := HeckeWeil.Money.payRight _ _ _ q272 _ (@HeckeWeil.Money.payRight 10000 _ q161 q59 q64 (@HeckeWeil.Money.payRight 10000 q65 _ q62 q64 (@HeckeWeil.Money.payLeaf 10000 10000 q64)))
   let q291 := q245 + q83
   have q292 := HeckeWeil.Money.payLeaf 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999996967982026024362009002293235400715705463533880000 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q293 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 235883736749594542872811277871701724181299199999999999999999999999999999999999999999999999999999997898205140440087744640389670779776127027321692548 1 + HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payRight _ _ _ q88 _ q292)
   have q294 := HeckeWeil.Money.payLeft _ _ _ q291 _ (HeckeWeil.Money.payLeft _ _ _ q66 _ q293)
   have q295 := HeckeWeil.Money.payScale 10000 1 (q272 + q66 + q291) (q89 + q291) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q294
   have q296 := HeckeWeil.Money.payLeft _ _ _ q83 _ (@HeckeWeil.Money.payRight 10000 _ q76 q70 q72 (@HeckeWeil.Money.payLeft 10000 q166 q73 q75 q72 (@HeckeWeil.Money.payLeaf 0 10000 q72)))
   have q297 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q295 (HeckeWeil.Money.payRight _ _ _ q89 _ q296)
   let q299 := q11⁻¹
   let q300 := q299 * (q11 * s)
   let q301 := q71 + q300
   let q304 := HeckeWeil.Money.scale 2 q300
   let q306 := HeckeWeil.Money.scale 2 q71
   let q307 := HeckeWeil.Money.scale 0 q301
   let q308 := q307 + HeckeWeil.Money.scale 2 q63
   have q309 := HeckeWeil.Money.payLeft _ _ _ q308 _ (@HeckeWeil.Money.payLeft 2 q306 _ q304 q71 (@HeckeWeil.Money.payLeaf 2 2 q71))
   let q310 := HeckeWeil.Money.scale 4 q71
   have q311 := HeckeWeil.Money.payRight _ _ _ q310 _ (HeckeWeil.Money.payLeaf 2 2 q300)
   have q312 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q309 (HeckeWeil.Money.payLeft _ _ _ q308 _ q311)
   have q314 := HeckeWeil.Money.payRight _ _ _ q307 _ (HeckeWeil.Money.payLeaf 0 2 q63)
   let q315 := q310 + HeckeWeil.Money.scale 4 q300
   let q316 := HeckeWeil.Money.scale 0 q63
   have q317 := HeckeWeil.Money.payLeft _ _ _ q316 _ (HeckeWeil.Money.payLeaf 0 2 q301)
   let q319 := q310 + q304
   let q320 := HeckeWeil.Money.scale 2 q301
   let q321 := q320 + q316
   have q322 := HeckeWeil.Money.payScale 1 2 (q319 + q321) (q315 + q321) q300 (@HeckeWeil.Money.payLeft 2 _ q315 _ q300 q311)
   have q323 := HeckeWeil.Money.payRight _ _ _ q319 _ (@HeckeWeil.Money.payRight 1 q316 _ q320 q63 (@HeckeWeil.Money.payLeaf 0 1 q63))
   let q324 := q320 + HeckeWeil.Money.scale 1 q63
   have q325 := HeckeWeil.Money.payScale 1 2 (q306 + q304 + q324) (q319 + q324) q71 (@HeckeWeil.Money.payLeft 2 _ q319 _ q71 (@HeckeWeil.Money.payLeft 2 q306 q310 q304 q71 (@HeckeWeil.Money.payLeaf 2 2 q71)))
   have q330 := fun (q298 : q301 = q301) (q302 : q63 < q301) (q303 : q304 < q63) => have q313 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2 _ _ _ q301 (@HeckeWeil.Money.payLeft 2 _ _ _ q301
     (@HeckeWeil.Money.payLeaf 0 2 q301))) q312 (HeckeWeil.Money.weakenEq _ _ q298) :); have q318 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q315 _ q314) (HeckeWeil.Money.payRight _ _ _ q315 _ q317) q302 :);
     have q329 := (fun (q305 : q306 < q63) => have q326 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q325 (@HeckeWeil.Money.payRight 1 q324 _ _ q63 (@HeckeWeil.Money.payRight 1 _ _ q320 q63 (@HeckeWeil.Money.payLeaf 1 1 q63))) q305 :);
     have q327 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q322 q323 q303) q326 :); have q328 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q313 q318) q327 :); (HeckeWeil.Money.crash _ q328 :) :);
     (HeckeWeil.Money.refuteLt _ _ q329 :)
   have q331 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q53 (Nat.cast (OfNat.ofNat (nat_lit 38)))) _ (HeckeWeil.Money.Translate.rpowN (ParamV.X u) 38) (@HeckeWeil.Money.NormLemma.tr _ _ q67
     (@HeckeWeil.Money.NormLemma.co₂ _ q53 q53 _ _ (HeckeWeil.Money.NormLemma.rr q53) (@HeckeWeil.Money.NormLemma.qp_nat 37)) (@HeckeWeil.Money.NormLemma.rpnat q53 37))
   have q332 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr s) q331
   have q333 := HeckeWeil.Money.NormLemma.tr _ _ _ q332 (HeckeWeil.Money.NormLemma.ticomm s q67)
   have q334 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv s q11) (HeckeWeil.Money.NormLemma.ticomm s q299)
   have q335 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q11) q334
   have q336 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.ticomm q11 (q299 * s)) (@HeckeWeil.Money.NormLemma.tr _ _ q300 (@HeckeWeil.Money.NormLemma.tiass q299 s q11) (@HeckeWeil.Money.NormLemma.co₂ _ q299 q299 _ _
     (@HeckeWeil.Money.NormLemma.rr q299) (@HeckeWeil.Money.NormLemma.ticomm s q11)))
   have q337 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q333 (HeckeWeil.Money.NormLemma.tr _ _ _ q335 q336)
   have q338 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q337 (HeckeWeil.Money.NormLemma.rr 0)
   have q339 := HeckeWeil.Money.NormLemma.tr _ _ _ q338 (HeckeWeil.Money.NormLemma.pl0 q301)
   have q340 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q53 (Nat.cast (OfNat.ofNat (nat_lit 39)))) _ (HeckeWeil.Money.Translate.rpowN (ParamV.X u) 39) (@HeckeWeil.Money.NormLemma.tr _ _ q60
     (@HeckeWeil.Money.NormLemma.co₂ _ q53 q53 _ _ (HeckeWeil.Money.NormLemma.rr q53) (@HeckeWeil.Money.NormLemma.qp_nat 38)) (@HeckeWeil.Money.NormLemma.rpnat q53 38))
   have q341 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr s) q340
   have q342 := HeckeWeil.Money.NormLemma.tr _ _ _ q341 (HeckeWeil.Money.NormLemma.ticomm s q60)
   let q345 := Real.log q300
   let q346 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q345
   have q351 := fun (q344 : q346 < q64) (q347 : 0 < q63) => have q350 := (fun (q348 : q63 ≤ q304) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.Bridge.cmpLe _ q63 q64 (HeckeWeil.Money.Bridge.right q63) _ q304 q346
     (@HeckeWeil.Money.Bridge.dyadic _ q300 q345 (@HeckeWeil.Money.Bridge.right q300) 1) q347 q348) q344 :); (HeckeWeil.Money.refuteLe _ _ q350 :)
   let q353 := Real.log q299
   let q354 := Real.log q11
   let q355 := q61 + Real.log s
   let q356 := Real.log (q11 * s)
   let q357 := q353 + q356
   have q376 := HeckeWeil.Money.payLeaf 0 331775307747915001876790242245974006169599999999999999999999999999999999999999999999999999999999997043351167473680669274796077200778046618992640 q54
   have q377 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ q376
   have q378 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q377
   let q379 := HeckeWeil.Money.scale 331775307747915001876790242245974006169599999999999999999999999999999999999999999999999999999999997043351167473680669274796077200778046618992640 q58 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (Real.log 1)
   let q380 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q61
   let q381 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q64
   let q382 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 (Real.log s)
   let q383 := q381 + q382
   let q384 := q380 + q383
   let q385 := q379 + q384
   let q386 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q354
   let q387 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q353 + q386
   let q388 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q356
   let q389 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q345
   let q390 := q388 + q389
   let q391 := q387 + q390
   let q392 := HeckeWeil.Money.scale 331775307747915001876790242245974006169599999999999999999999999999999999999999999999999999999999997043351167473680669274796077200778046618992640 q74
   let q393 := q392 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q394 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 q77
   let q395 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 q80
   let q396 := q395 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let q397 := q393 + (q394 + q396)
   let q398 := q391 + q397
   have q399 := HeckeWeil.Money.payLeft _ _ _ q398 _ (HeckeWeil.Money.payLeft _ _ _ q385 _ q378)
   let q400 := q86 + HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   let q401 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q400
   let q402 := HeckeWeil.Money.scale 331775307747915001876790242245974006169599999999999999999999999999999999999999999999999999999999997043351167473680669274796077200778046618992640 q54
   let q403 := q402 + HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   let q404 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q403
   have q405 := HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 39 (q401 + q385 + q398) (q404 + q385 + q398) q54 q399
   have q406 := HeckeWeil.Money.payRight _ _ _ q401 _ (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q384 _ q379 q61
     (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q380 _ q383 q61
     (@HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q61)))
   have q408 := HeckeWeil.Money.payLeft _ _ _ q397 _ (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ q387 q390 q353
     (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ _ q386 q353
     (@HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q353)))
   let q409 := HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 q61
   let q410 := q409 + q383
   let q411 := q379 + q410
   let q412 := q401 + q411
   have q413 := HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q354
   let q414 := HeckeWeil.Money.scale 0 q353
   have q415 := HeckeWeil.Money.payLeft _ _ _ q390 _ (HeckeWeil.Money.payRight _ _ _ q414 _ q413)
   have q416 := HeckeWeil.Money.payRight _ _ _ q412 _ (HeckeWeil.Money.payLeft _ _ _ q397 _ q415)
   have q418 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have q419 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q418
   have q420 := HeckeWeil.Money.payLeft _ _ _ q411 _ (HeckeWeil.Money.payLeft _ _ _ q400 _ q419)
   let q421 := q414 + HeckeWeil.Money.scale 0 q354
   let q422 := q421 + q390
   let q423 := q422 + q397
   let q424 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q400
   let q425 := q424 + q411
   let q426 := q425 + q423
   have q427 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q426 (q412 + q423) 1
     (HeckeWeil.Money.payLeft _ _ _ q423 _ q420)
   have q428 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q429 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1) _ q428
   have q430 := HeckeWeil.Money.payLeft _ _ _ q411 _ (HeckeWeil.Money.payLeft _ _ _ q400 _ q429)
   have q431 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 1 q426 (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q400 + q411 + q423)
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ q423 _ q430)
   have q433 := HeckeWeil.Money.payRight _ _ _ q393 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q396 _ q394 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q395 _
     (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
   have q434 := HeckeWeil.Money.payRight _ _ _ q425 _ (HeckeWeil.Money.payRight _ _ _ q422 _ q433)
   have q437 := HeckeWeil.Money.payRight _ _ _ q424 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q379 _ q410 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ _ _
     (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
   let q438 := q394 + (q395 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
   let q439 := q422 + (q393 + q438)
   have q441 := HeckeWeil.Money.payLeaf 0 331775307747915001876790242245974006169599999999999999999999999999999999999999999999999999999999997043351167473680669274796077200778046618992640 q58
   have q442 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log 1)) _ q441
   have q443 := HeckeWeil.Money.payRight _ _ _ q424 _ (HeckeWeil.Money.payLeft _ _ _ q410 _ q442)
   have q444 := HeckeWeil.Money.payRight _ _ _ q422 _ (@HeckeWeil.Money.payLeft 331775307747915001876790242245974006169599999999999999999999999999999999999999999999999999999999997043351167473680669274796077200778046618992640 q393 _ q438 q74
     (@HeckeWeil.Money.payLeft 331775307747915001876790242245974006169599999999999999999999999999999999999999999999999999999999997043351167473680669274796077200778046618992640 q392 _ _ q74
     (@HeckeWeil.Money.payLeaf 331775307747915001876790242245974006169599999999999999999999999999999999999999999999999999999999997043351167473680669274796077200778046618992640 331775307747915001876790242245974006169599999999999999999999999999999999999999999999999999999999997043351167473680669274796077200778046618992640 q74)))
   let q445 := q133 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log 1)
   have q446 := HeckeWeil.Money.payRight _ _ _ (q424 + (q445 + q410)) _ q444
   have q448 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q61
   have q449 := HeckeWeil.Money.payLeft _ _ _ (q381 + q142) _ q448
   have q450 := HeckeWeil.Money.payRight _ _ _ q424 _ (HeckeWeil.Money.payRight _ _ _ q445 _ q449)
   let q451 := HeckeWeil.Money.scale 663550615495830003753580484491948012339199999999999999999999999999999999999999999999999999999999994086702334947361338549592154401556093237985280 q74
   let q452 := q451 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q453 := q452 + q438
   let q454 := q422 + q453
   have q455 := HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 (Real.log s)
   have q456 := HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 (q381 + q142) q383 q409 (Real.log s)
     (HeckeWeil.Money.payRight _ _ _ q381 _ q455)
   have q457 := HeckeWeil.Money.payRight _ _ _ q424 _ (HeckeWeil.Money.payRight _ _ _ q445 _ q456)
   have q458 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q454 _ q450) (HeckeWeil.Money.payLeft _ _ _ q454 _ q457)
   have q459 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q64
   have q460 := HeckeWeil.Money.payRight _ _ _ q380 _ (HeckeWeil.Money.payLeft _ _ _ q142 _ q459)
   have q461 := HeckeWeil.Money.payRight _ _ _ q424 _ (HeckeWeil.Money.payRight _ _ _ q445 _ q460)
   have q463 := HeckeWeil.Money.payLeft _ _ _ q453 _ (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ q390 q421 q356
     (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ q388 q389 q356
     (@HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q356)))
   let q464 := HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 q64
   let q465 := q424 + (q445 + (q380 + (q464 + q142)))
   have q466 := HeckeWeil.Money.payRight _ _ _ q424 _ (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ _ q445 _
     (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ _ q380 _
     (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q142 q382 q464 _ q455)))
   let q467 := q414 + q386
   let q468 := HeckeWeil.Money.scale 0 q356
   have q469 := HeckeWeil.Money.payLeft _ _ _ (q467 + (q468 + q389) + q453) _ q466
   have q470 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ _ q465 q354
     (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ _ q453 q354
     (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q421 _ _ q354 (HeckeWeil.Money.payRight _ _ _ q414 _ q413)))) q469
   have q473 := HeckeWeil.Money.payRight _ _ _ q467 _ (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ q389 q468 q345
     (@HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q345))
   let q474 := q380 + (q464 + q382)
   let q475 := q445 + q474
   let q476 := q424 + q475
   have q477 := HeckeWeil.Money.payRight _ _ _ q476 _ (HeckeWeil.Money.payLeft _ _ _ q453 _ q473)
   let q478 := HeckeWeil.Money.scale 0 q345
   have q479 := HeckeWeil.Money.payLeft _ _ _ (q468 + q478) _
     (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q414 _ q386 q353
     (@HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q353))
   have q480 := HeckeWeil.Money.payRight _ _ _ q476 _ (HeckeWeil.Money.payLeft _ _ _ q453 _ q479)
   have q481 := HeckeWeil.Money.payLeft _ _ _ q453 _ (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ _ q387 q356
     (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q468 q388 q478 q356
     (@HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q356)))
   have q482 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q480 (HeckeWeil.Money.payRight _ _ _ q476 _ q481)
   have q484 := HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q485 := q178 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q486 := HeckeWeil.Money.payLeft _ _ _ (q394 + q485) _ (HeckeWeil.Money.payRight _ _ _ q451 _ q484)
   let q487 := q387 + (q388 + q478)
   have q488 := HeckeWeil.Money.payRight _ _ _ q476 _ (HeckeWeil.Money.payRight _ _ _ q487 _ q486)
   have q489 := HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 q80
   have q490 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q489
   have q491 := HeckeWeil.Money.payRight _ _ _ q452 _ (HeckeWeil.Money.payRight _ _ _ q394 _ q490)
   have q492 := HeckeWeil.Money.payRight _ _ _ q476 _ (HeckeWeil.Money.payRight _ _ _ q487 _ q491)
   have q493 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 q77
   let q494 := q451 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q495 := HeckeWeil.Money.payRight _ _ _ q494 _ (HeckeWeil.Money.payLeft _ _ _ q485 _ q493)
   have q496 := HeckeWeil.Money.payRight _ _ _ q476 _ (HeckeWeil.Money.payRight _ _ _ q487 _ q495)
   have q498 := HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q499 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payRight _ _ _ q86 _ q498)
   let q500 := HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 q77
   let q501 := q487 + (q494 + (q500 + q485))
   have q502 := HeckeWeil.Money.payLeft _ _ _ q501 _ (HeckeWeil.Money.payLeft _ _ _ q475 _ q499)
   let q503 := q86 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   let q504 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q503 + q475 + q501
   have q505 := HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 10000 q504 (q476 + q501) (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) q502
   have q506 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1
   have q507 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q506
   have q508 := HeckeWeil.Money.payLeft _ _ _ q475 _ (HeckeWeil.Money.payLeft _ _ _ q503 _ q507)
   let q509 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q503 + q475
   have q510 := HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 6932 q504 (q509 + q501) 1
     (HeckeWeil.Money.payLeft _ _ _ q501 _ q508)
   have q511 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q512 := HeckeWeil.Money.payRight _ _ _ q500 _ (HeckeWeil.Money.payRight _ _ _ q178 _ q511)
   have q513 := HeckeWeil.Money.payRight _ _ _ q487 _ (HeckeWeil.Money.payRight _ _ _ q494 _ q512)
   have q514 := HeckeWeil.Money.payRight _ _ _ q487 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q494 q80 (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q396 q500 q80
     (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q178 q395 _ q80 q489)))
   have q518 := HeckeWeil.Money.payLeaf 331775307747915001876790242245974006169599999999999999999999999999999999999999999999999999999999997043351167473680669274796077200778046618992640 331775307747915001876790242245974006169599999999999999999999999999999999999999999999999999999999997043351167473680669274796077200778046618992640 q74
   have q519 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q518
   let q520 := q500 + q396
   have q521 := HeckeWeil.Money.payRight _ _ _ q487 _ (HeckeWeil.Money.payLeft _ _ _ q520 _ q519)
   have q522 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q376
   have q523 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q522
   let q524 := q392 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q520
   let q525 := q487 + q524
   have q526 := HeckeWeil.Money.payLeft _ _ _ q525 _ (HeckeWeil.Money.payLeft _ _ _ q475 _ q523)
   have q528 := HeckeWeil.Money.payLeaf 0 331775307747915001876790242245974006169599999999999999999999999999999999999999999999999999999999997043351167473680669274796077200778046618990907 q58
   have q529 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log 1)) _ q528
   let q530 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (q402 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q531 := HeckeWeil.Money.payRight _ _ _ q530 _ (HeckeWeil.Money.payLeft _ _ _ q474 _ q529)
   let q533 := HeckeWeil.Money.scale 331775307747915001876790242245974006169599999999999999999999999999999999999999999999999999999999997043351167473680669274796077200778046618990907 q58
   let q534 := q533 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log 1)
   have q535 := HeckeWeil.Money.payRight _ _ _ q534 _ (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q383 _ q380 q64
     (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q381 q464 q382 q64 q459))
   have q536 := HeckeWeil.Money.payLeft _ _ _ q525 _ (HeckeWeil.Money.payRight _ _ _ q530 _ q535)
   have q537 := HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q538 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payRight _ _ _ q402 _ q537)
   let q539 := q534 + q384
   have q540 := HeckeWeil.Money.payLeft _ _ _ q525 _ (HeckeWeil.Money.payLeft _ _ _ q539 _ q538)
   let q541 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (q402 + HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q542 := q541 + q539
   have q543 := HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 1 (q530 + q539 + q525) (q542 + q525) (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) q540
   have q544 := HeckeWeil.Money.payLeft _ _ _ q524 _ (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ q390 q387 q345
     (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q478 q389 q388 q345
     (@HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q345)))
   have q545 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q543 (HeckeWeil.Money.payRight _ _ _ q542 _ q544)
   have q546 := HeckeWeil.Money.payRight _ _ _ q541 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ q534 q384 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q533 _
     (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
   let q547 := q391 + q524
   have q548 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 1179418683747972714364056389358508620906496 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q549 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payRight _ _ _ q402 _ q548)
   let q550 := q533 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log 1) + q384
   have q551 := HeckeWeil.Money.payLeft _ _ _ q547 _ (HeckeWeil.Money.payLeft _ _ _ q550 _ q549)
   let q552 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (q402 + HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999925367910157432092439358827599634868790624256
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q550
   have q553 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 2 (q541 + q550 + q547) (q552 + q547) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q551
   have q554 := HeckeWeil.Money.payRight _ _ _ q552 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q524 _ q391 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ q393 q520 _
     (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q392 _ q484)))
   let q558 := q404 + q550
   have q559 := HeckeWeil.Money.payRight _ _ _ q558 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q397 _ q391 q77 (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q520 q393 q77
     (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q394 q500 q396 q77 q493)))
   have q560 := HeckeWeil.Money.payLeaf 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 1
   have q561 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q560
   have q562 := HeckeWeil.Money.payLeft _ _ _ q550 _ (HeckeWeil.Money.payLeft _ _ _ q403 _ q561)
   let q563 := q391 + (q393 + q520)
   have q564 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q559 (HeckeWeil.Money.payLeft _ _ _ q563 _ q562)
   have q565 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999925367910157432092439358827599634868790624256 75482795759870253719299608918944551738015744 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q566 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payRight _ _ _ q402 _ q565)
   have q567 := HeckeWeil.Money.payLeft _ _ _ q563 _ (HeckeWeil.Money.payLeft _ _ _ q550 _ q566)
   let q568 := q552 + q563
   have q569 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 128 q568
     (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q403 + q550 + q563) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q567
   have q570 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q564 (HeckeWeil.Money.payNeg _ _ _ _ q569)
   have q571 := HeckeWeil.Money.payScale 1733 340282366920938463463374607431768211456 (q558 + q398) q568 q264 q570
   have q572 := HeckeWeil.Money.payRight _ _ _ q404 _ (@HeckeWeil.Money.payLeft 1733 _ q379 q384 q58 (@HeckeWeil.Money.payLeft 1733 q533 _ _ q58
     (@HeckeWeil.Money.payLeaf 331775307747915001876790242245974006169599999999999999999999999999999999999999999999999999999999997043351167473680669274796077200778046618990907 1733 q58)))
   have q578 := fun (q352 : q61 = HeckeWeil.Money.scale 39 q54 → q353 = -q354 → q74 = q58 → q64 = q355 → q356 = q354 + Real.log s → q345 = q357 → HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) → q74 ≤ q54 → 0 < q58 → q64 ≤ q346 → 1 ≤ HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q358 : HeckeWeil.Money.scale 340282366920938463463374607431768211456 q264 ≤ q58)
     (q359 : q77 = Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q80) (q360 : 0 < q58) (q361 : q345 = q357) (q362 : q356 = q354 + Real.log s) (q363 : q64 = q355) (q364 : q74 ≤ q54) (q365 : q74 = q58) (q366 : Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q80) (q367 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q368 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q369 : Real.log 1 = 0) (q370 : Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (q371 : HeckeWeil.Money.scale 1
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
     (q372 : q353 = -q354) (q373 : q61 = HeckeWeil.Money.scale 39 q54) (q374 : @LT.lt ℝ _ 0 1) => have q407 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q405 (HeckeWeil.Money.payLeft _ _ _ q398 _ q406) (HeckeWeil.Money.flipEq _ _ q373) :);
     have q417 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q412 _ q408) (HeckeWeil.Money.payNeg _ _ _ _ q416) (HeckeWeil.Money.weakenEq _ _ q372) :); have q432 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q427 q431
     (@HeckeWeil.Money.flipEq _ _ q371) :); have q435 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q423 _ q430) q434 (@HeckeWeil.Money.flipEq _ _ q370) :); have q436 := (HeckeWeil.Money.stepLL _ _ _
     (HeckeWeil.Money.stepLL _ _ _ q407 q417) (HeckeWeil.Money.stepLL _ _ _ q432 q435) :); have q440 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 589709341873986357182028194679254310453248 _)
     (HeckeWeil.Money.payLeft _ _ _ q439 _ q437) (HeckeWeil.Money.flipEq _ _ q369) :); have q447 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q439 _ q443) q446 (HeckeWeil.Money.flipEq _ _ q365) :);
     have q462 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q458 (HeckeWeil.Money.payLeft _ _ _ q454 _ q461) (HeckeWeil.Money.flipEq _ _ q363) :); have q471 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q465 _ q463) q470
     (HeckeWeil.Money.weakenEq _ _ q362) :); have q472 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q440 q447) (HeckeWeil.Money.stepLL _ _ _ q462 q471) :); have q483 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q477 q482
     (HeckeWeil.Money.weakenEq _ _ q361) :); have q497 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q488 q492) q496 (@HeckeWeil.Money.flipEq q77 _ q359) :); have q515 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payRight _ _ _ q509 _ q513) (HeckeWeil.Money.payRight _ _ _ q509 _ q514) q366 :); have q516 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q505 q510 q367) q515 :);
     have q517 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q483 q497) q516 :); have q527 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q509 _ q521) q526 q364 :);
     have q532 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payZero 331775307747915001876790242245974006169599999999999999999999999999999999999999999999999999999999997043351167473680669274796077200778046618990907 _)
     (HeckeWeil.Money.payLeft _ _ _ q525 _ q531) q360 :); have q573 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q571 (HeckeWeil.Money.payLeft _ _ _ q398 _ q572) q358 :); have q577 := (fun (q375 : q64 ≤ q346) =>
     have q555 := (q352 q373 q372 q365 q363 q362 q361 q368 q364 q360 q375 :); have q556 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
     (HeckeWeil.Money.Bridge.dyadic _ _ _ q276 2) q374 q555 :); have q557 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q547 _ q546) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q553 q554) q556 :);
     have q574 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q536 q545 q375) (HeckeWeil.Money.stepLL _ _ _ q557 q573) :); have q575 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepLT _ _ _ q527 q532) q574 :);
     have q576 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q436 q472) (HeckeWeil.Money.stepTT _ _ _ q517 q575) :); (HeckeWeil.Money.crash _ q576 :) :); (HeckeWeil.Money.refuteLe _ _ q577 :)
   have q590 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 691236 q54)
   have q591 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1) _ q590
   let q592 := HeckeWeil.Money.scale 691236 q58
   let q593 := HeckeWeil.Money.scale 17724 q61
   let q594 := HeckeWeil.Money.scale 17724 q64
   let q595 := q592 + (q593 + q594)
   let q596 := HeckeWeil.Money.scale 17724 (Real.log s)
   let q597 := HeckeWeil.Money.scale 17724 q354
   let q598 := q596 + (HeckeWeil.Money.scale 17724 q353 + q597)
   let q599 := HeckeWeil.Money.scale 17724 q356
   let q600 := HeckeWeil.Money.scale 17724 q345
   let q601 := HeckeWeil.Money.scale 691236 q74
   let q602 := q599 + (q600 + q601)
   let q603 := q598 + q602
   have q604 := HeckeWeil.Money.payLeft _ _ _ q603 _ (HeckeWeil.Money.payLeft _ _ _ q595 _ q591)
   let q605 := q86 + HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   let q606 := HeckeWeil.Money.scale 6931 1 + q605
   let q607 := HeckeWeil.Money.scale 691236 q54
   let q608 := q607 + HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q609 := HeckeWeil.Money.payScale 17724 39 (q606 + q595 + q603) (HeckeWeil.Money.scale 6931 1 + q608 + q595 + q603) q54 q604
   have q610 := HeckeWeil.Money.payRight _ _ _ q606 _ (@HeckeWeil.Money.payRight 17724 _ _ q592 q61 (@HeckeWeil.Money.payLeft 17724 q593 _ q594 q61 (@HeckeWeil.Money.payLeaf 17724 17724 q61)))
   have q612 := HeckeWeil.Money.payLeft _ _ _ q597 _ (HeckeWeil.Money.payLeaf 0 17724 q353)
   have q613 := HeckeWeil.Money.payLeft _ _ _ q602 _ (HeckeWeil.Money.payRight _ _ _ q596 _ q612)
   let q614 := HeckeWeil.Money.scale 35448 q61 + q594
   let q615 := q606 + (q592 + q614)
   have q616 := HeckeWeil.Money.payRight _ _ _ q414 _ (HeckeWeil.Money.payLeaf 0 17724 q354)
   have q617 := HeckeWeil.Money.payLeft _ _ _ q602 _ (HeckeWeil.Money.payRight _ _ _ q596 _ q616)
   have q618 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q615 _ q617)
   let q620 := q596 + q421
   have q621 := HeckeWeil.Money.payLeft _ _ _ (q620 + q602) _ (@HeckeWeil.Money.payRight 691236 _ _ q606 q58 (@HeckeWeil.Money.payLeft 691236 q133 q592 q614 q58 (@HeckeWeil.Money.payLeaf 0 691236 q58)))
   have q622 := HeckeWeil.Money.payRight _ _ _ q620 _ (@HeckeWeil.Money.payRight 691236 _ _ q599 q74 (@HeckeWeil.Money.payRight 691236 q601 _ q600 q74 (@HeckeWeil.Money.payLeaf 691236 691236 q74)))
   let q623 := q606 + (q133 + q614)
   have q625 := HeckeWeil.Money.payRight _ _ _ q606 _ (@HeckeWeil.Money.payRight 17724 _ q614 q133 q61 (@HeckeWeil.Money.payLeft 17724 q593 _ q594 q61 (@HeckeWeil.Money.payLeaf 17724 17724 q61)))
   let q626 := q142 + q421
   let q627 := HeckeWeil.Money.scale 1382472 q74
   let q628 := q600 + q627
   let q629 := q599 + q628
   let q630 := q626 + q629
   have q631 := HeckeWeil.Money.payLeft _ _ _ q421 _ (HeckeWeil.Money.payLeaf 0 17724 (Real.log s))
   have q632 := HeckeWeil.Money.payRight 17724 q630 (q620 + q629) q623 (Real.log s) (HeckeWeil.Money.payLeft _ _ _ q629 _ q631)
   have q633 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q630 _ q625) q632
   have q634 := HeckeWeil.Money.payRight _ _ _ q606 _ (@HeckeWeil.Money.payRight 17724 _ _ q133 q64 (@HeckeWeil.Money.payRight 17724 q594 _ q593 q64 (@HeckeWeil.Money.payLeaf 17724 17724 q64)))
   have q636 := HeckeWeil.Money.payLeft _ _ _ q628 _ (HeckeWeil.Money.payLeaf 0 17724 q356)
   let q637 := q593 + HeckeWeil.Money.scale 35448 q64
   let q638 := q133 + q637
   let q639 := q606 + q638
   have q640 := HeckeWeil.Money.payRight _ _ _ q639 _ (HeckeWeil.Money.payRight _ _ _ q626 _ q636)
   let q641 := q468 + q628
   have q642 := HeckeWeil.Money.payLeft _ _ _ q641 _ (HeckeWeil.Money.payRight _ _ _ q142 _ q616)
   let q643 := q414 + q597
   have q644 := HeckeWeil.Money.payLeft _ _ _ q643 _ (HeckeWeil.Money.payLeaf 0 17724 (Real.log s))
   have q645 := HeckeWeil.Money.payRight _ _ _ q639 _ (HeckeWeil.Money.payLeft _ _ _ q641 _ q644)
   have q646 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q639 _ q642) q645
   have q650 := HeckeWeil.Money.payRight _ _ _ (q596 + q643) _ (@HeckeWeil.Money.payRight 17724 _ q628 q468 q345 (@HeckeWeil.Money.payLeft 17724 q478 q600 q627 q345 (@HeckeWeil.Money.payLeaf 0 17724 q345)))
   let q651 := q478 + q627
   have q652 := HeckeWeil.Money.payLeft _ _ _ (q468 + q651) _ (HeckeWeil.Money.payRight _ _ _ q596 _ q612)
   have q653 := HeckeWeil.Money.payRight _ _ _ q639 _ (@HeckeWeil.Money.payRight 17724 _ _ q598 q356 (@HeckeWeil.Money.payLeft 17724 q468 q599 q651 q356 (HeckeWeil.Money.payLeaf 0 17724 q356)))
   have q654 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q639 _ q652) q653
   let q656 := q598 + (q599 + q651)
   have q657 := HeckeWeil.Money.payLeft _ _ _ q656 _ (@HeckeWeil.Money.payLeft 6931 _ q606 q638 _ (@HeckeWeil.Money.payLeft 6931 _ _ q605 _ (@HeckeWeil.Money.payLeaf 0 6931 _)))
   let q658 := HeckeWeil.Money.scale 0 1 + q605 + q638 + q656
   have q659 := HeckeWeil.Money.payScale 1 6931 q658 (q639 + q656) 1 q657
   have q660 := HeckeWeil.Money.payLeaf 27724 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q661 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payRight _ _ _ q86 _ q660)
   have q662 := HeckeWeil.Money.payLeft _ _ _ q656 _ (HeckeWeil.Money.payLeft _ _ _ q638 _ q661)
   let q663 := HeckeWeil.Money.scale 0 1 + (q86 + HeckeWeil.Money.scale 37724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q638
   have q664 := HeckeWeil.Money.payScale 1 10000 q658 (q663 + q656) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q662
   have q665 := HeckeWeil.Money.payRight _ _ _ q598 _ (@HeckeWeil.Money.payRight 691236 _ q651 q599 q74 (@HeckeWeil.Money.payRight 691236 q601 q627 q478 q74 (@HeckeWeil.Money.payLeaf 691236 691236 q74)))
   have q666 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 37724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 691236 q54)
   have q667 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q666
   let q668 := q598 + (q599 + (q478 + q601))
   have q669 := HeckeWeil.Money.payLeft _ _ _ q668 _ (HeckeWeil.Money.payLeft _ _ _ q638 _ q667)
   have q672 := HeckeWeil.Money.payLeft _ _ _ q637 _ (HeckeWeil.Money.payLeaf 0 691236 q58)
   let q673 := HeckeWeil.Money.scale 0 1 + (q607 + HeckeWeil.Money.scale 37724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q674 := HeckeWeil.Money.payRight 691236 q638 (q592 + q637) q673 q58 q672
   have q676 := HeckeWeil.Money.payRight _ _ _ q673 _ (@HeckeWeil.Money.payRight 17724 _ q637 q592 q64 (@HeckeWeil.Money.payRight 17724 q594 _ q593 q64 (@HeckeWeil.Money.payLeaf 17724 17724 q64)))
   have q677 := HeckeWeil.Money.payLeaf 37724 17724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q678 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payRight _ _ _ q607 _ q677)
   have q679 := HeckeWeil.Money.payLeft _ _ _ q668 _ (HeckeWeil.Money.payLeft _ _ _ q595 _ q678)
   let q680 := HeckeWeil.Money.scale 0 1 + (q607 + HeckeWeil.Money.scale 55448 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q595
   have q681 := HeckeWeil.Money.payScale 17724 1 (q673 + q595 + q668) (q680 + q668) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q679
   have q682 := HeckeWeil.Money.payRight _ _ _ q598 _ (@HeckeWeil.Money.payRight 17724 _ _ q599 q345 (@HeckeWeil.Money.payLeft 17724 q478 q600 q601 q345 (@HeckeWeil.Money.payLeaf 0 17724 q345)))
   have q683 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q681 (HeckeWeil.Money.payRight _ _ _ q680 _ q682)
   have q685 := HeckeWeil.Money.payLeaf 27724 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q686 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payRight _ _ _ q607 _ q685)
   have q687 := HeckeWeil.Money.payLeft _ _ _ q603 _ (HeckeWeil.Money.payLeft _ _ _ q595 _ q686)
   have q688 := HeckeWeil.Money.payScale 6931 4 (HeckeWeil.Money.scale 0 1 + q608 + q595 + q603) (q680 + q603) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q687
   have q689 := HeckeWeil.Money.payLeft _ _ _ q608 _ (HeckeWeil.Money.payLeaf 0 6931 1)
   have q690 := HeckeWeil.Money.payLeft _ _ _ q603 _ (HeckeWeil.Money.payLeft _ _ _ q595 _ q689)
   have q695 := fun (q579 : q61 = HeckeWeil.Money.scale 39 q54) (q580 : q353 = -q354) (q581 : q74 = q58) (q582 : q64 = q355) (q583 : q356 = q354 + Real.log s) (q584 : q345 = q357)
     (q585 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q586 : q74 ≤ q54) (q587 : 0 < q58) (q588 : q64 ≤ q346) => have q611 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q609
     (HeckeWeil.Money.payLeft _ _ _ q603 _ q610) (HeckeWeil.Money.flipEq _ _ q579) :); have q619 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q615 _ q613) q618 (HeckeWeil.Money.weakenEq _ _ q580) :);
     have q624 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q621 (HeckeWeil.Money.payRight _ _ _ q623 _ q622) (HeckeWeil.Money.flipEq _ _ q581) :); have q635 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q633 (HeckeWeil.Money.payLeft _ _ _ q630 _ q634)
     (HeckeWeil.Money.flipEq _ _ q582) :); have q647 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q640 q646 (HeckeWeil.Money.weakenEq _ _ q583) :); have q648 := (HeckeWeil.Money.stepLL _ _ _ q624 (HeckeWeil.Money.stepLL _ _ _ q635 q647) :);
     have q649 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q611 q619) q648 :); have q655 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q639 _ q650) q654 (HeckeWeil.Money.weakenEq _ _ q584) :);
     have q670 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q663 _ q665) q669 q586 :); have q671 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q659 q664 q585) q670 :);
     have q675 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payZero 691236 _) (HeckeWeil.Money.payLeft _ _ _ q668 _ q674) q587 :); have q684 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payLeft _ _ _ q668 _ q676) q683 q588 :); have q694 := (fun (q589 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q691 := (HeckeWeil.Money.stepLT _ _ _ q684
     (HeckeWeil.Money.payLt _ _ _ _ _ _ q688 q690 q589) :); have q692 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q655 q671) (HeckeWeil.Money.stepTT _ _ _ q675 q691) :); (HeckeWeil.Money.crash _
     (HeckeWeil.Money.stepLT _ _ _ q649 q692) :) :); (HeckeWeil.Money.refuteLt _ _ q694 :)
   have q696 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q53 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100) (@HeckeWeil.Money.NormLemma.tr _ _ _
     (@HeckeWeil.Money.NormLemma.co₂ _ q53 q53 _ _ (HeckeWeil.Money.NormLemma.rr q53) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat q53 99))
   have q697 := HeckeWeil.Money.Translate.r_le _ _ _ _ q696 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
   have q698 := HeckeWeil.Money.Translate.yes _ _ q697 (@And.left _ _ (@ParamV.P_bounds u))
   have q699 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 100 q156) q698
   have q700 := HeckeWeil.Money.Translate.rpowN (ParamV.P u) Param.A
   have q701 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (ParamV.P u)) (HeckeWeil.Money.NormLemma.qp_nat 1999)
   have q702 := HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 1999
   have q703 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (ParamV.P u) (Nat.cast (OfNat.ofNat (nat_lit 2000)))) _ q700 (HeckeWeil.Money.NormLemma.tr _ _ _ q701 q702)
   have q704 := HeckeWeil.Money.Translate.r_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q11) q703
   have q705 := HeckeWeil.Money.Translate.yes _ _ q704 (ParamV.cap_real u)
   have q706 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 2000 q699) (HeckeWeil.Money.flipEq _ _ q705)
   have q707 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q11) q706
   have q708 := HeckeWeil.Money.DB.mulPP _ _ q707 (HeckeWeil.Money.DB.mulPP _ _ q706 (@pos u D s W))
   have q709 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q706 (@pos u D s W))
   have q710 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
   have q711 := HeckeWeil.Money.protectCut _ q578 (HeckeWeil.Money.protectCut _ q695) (@HeckeWeil.Money.Bridge.tangent _ q58 q77 (@HeckeWeil.Money.Bridge.right q58) 128 (HeckeWeil.Money.DB.mulPP _ _ q199 q207)) q208
     (HeckeWeil.Money.DB.mulPP _ _ q199 q207) (HeckeWeil.Money.DB.mulLogP _ _ q708) q709 q158 q248 (HeckeWeil.Money.DB.rpLog _ _ _ q137 q138) (@HeckeWeil.Money.DB.logPosLe _ q57
     (@Real.exp_pos _) q206) HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one (@Real.log_exp _) q710 (Real.log_inv q11) (HeckeWeil.Money.DB.powLog q53 39) HeckeWeil.Money.DB.onePos
   have q712 := HeckeWeil.Money.protectCut _ q351 q711 (HeckeWeil.Money.DB.mulPP _ _ q157 (@pos u D s W))
   have q718 := fun (q52 : ¬s * ParamV.X u ^ 38 + q11 * q12 + 0 ≤ s * ParamV.X u ^ 39) => have q343 := (HeckeWeil.Money.Translate.no _ _ (HeckeWeil.Money.Translate.r_le _ _ _ _ q339 q342) q52 :);
     have q713 := (HeckeWeil.Money.protectCut _ q330 (HeckeWeil.Money.NormLemma.rr q301) (HeckeWeil.Money.refuteLe _ _ q343) q712 :); have q714 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q63) _ q306 _
     (@HeckeWeil.Money.Bridge.dyadic _ q71 q72 (@HeckeWeil.Money.Bridge.right q71) 1) (HeckeWeil.Money.DB.mulPP _ _ q157 (@pos u D s W)) q713 :); have q715 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payLeft _ _ _ q291 _ q290) q297 q714 :); have q716 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q249 q266) (HeckeWeil.Money.stepLL _ _ _ q289 q715) :); have q717 := (HeckeWeil.Money.stepLT _ _ _
     (HeckeWeil.Money.stepLL _ _ _ q125 q176) (HeckeWeil.Money.stepTL _ _ _ q240 q716) :); (HeckeWeil.Money.crash _ q717 :)
   have q719 := Eq.mpr (id q50) (Eq.mpr (id q51) (byContradiction q718))
   exact @id (Clears q7 (s * ParamV.X u ^ 39) (hub W F l S σ)) (Eq.mpr (id q8) (Clears.mono q49 q719)))

end WorkshopV
end OAI.NumberTheory.ShaFiniteness.Jets
