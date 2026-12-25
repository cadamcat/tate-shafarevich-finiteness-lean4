-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.Rich.Tactic.Primitives

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
variable {I : Obj.{u}}


/- Reindexed primitive contexts. -/
variable {D : I → Obj.{v}}

theorem IsInternal.boxed_slot_pullback (h : IsInternal D)
    {J : Obj} {r : J → Extend D} (hr : IsInternal r) :
    Boxed (fun j => h.slot (r j)) :=
  h.boxed_slot.pull hr

theorem IsInternal.index_pullback (h : IsInternal D)
    {J : Obj} {r : J → Extend D} (hr : IsInternal r) :
    IsInternal (fun j => Extend.index (D := D) (r j)) :=
  h.index_internal.comp hr

namespace Boxed
variable {E : I → Obj}
variable {f : ∀ i, D i → E i}

set_option maxHeartbeats 4000000 in
/-- Packing functions in families. -/
theorem packed_exists (hD : IsInternal D) (hE : IsInternal E)
    (hf : Boxed (fun p : Extend D => f (Extend.index p) (hD.slot p))) :
    ∃ g : ∀ i, D i ⟶ᵢ E i, Boxed g ∧ ∀ i k, g i k = f i k := by
  obtain ⟨D,rfl⟩ := hD
  obtain ⟨E,rfl⟩ := hE
  let h := isInternal_arr D
  obtain ⟨a,ea⟩ := hf

  have ea' (i) (k : D i) : a (h.pair i k) = ibox (f i k) :=
    (congrFun ea _).symm.trans (h.apply_pair (fun i k => ibox (f i k)) i k)
  have m : ∀ i k, ∃ x : E i, a (h.pair i k) = ibox x := fun i k => ⟨_,ea' i k⟩
  obtain ⟨b,hb⟩ : ∃ b : I ⟶ᵢ Dyn, ∀ i, ∃ g : ieval D i ⟶ᵢ ieval E i,
      ibox g = b i ∧ ∀ k, a (h.pair i k) = ibox (g k) := by
    (suffices q0 : ∀ {I : Type u} (D : I → Type v) (E : I → Type u_1) (a : (x : I) × D x → GermKit.D) (capture : ∀ (i : I), D i = (fun (i : I) => D i) i), (∀ (i : I) (k : D i), ∃ (x : E i), a ⟨i, cast (itransport._proof_1
       ⟨⟨⟨⟨PUnit.unit, D i⟩, (fun (i : I) => D i) i⟩, capture i⟩, k⟩) k⟩ = { type := E i, val := x }) → ∃ (b : I → GermKit.D), ∀ (i : I), ∃ (g : D i → E i), { type := D i → E i, val := g } = b i ∧ ∀ (k : D i), a ⟨i, cast
       (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, D i⟩, (fun (i : I) => D i) i⟩, capture i⟩, k⟩) k⟩ = { type := E i, val := g k } from (by
        set_option backward.isDefEq.respectTransparency false in
        let q5 := GermKit.U.standard (Type v)
        let q11 := Arr I q5
        let q14 := GermKit.U.standard (Type u_1)
        let q20 := Arr I q14
        let q35 := Arr I (fixed (Type v))
        let q38 := Extend (ieval D)
        let q46 := Arr.{max u v, u_1 + 1} q38 Dyn.{u_1}
        have q48 := fun (q47 : Obj.El I) => id (IsInternal.pair._proof_1 h q47)
        let q61 := opack fun i => ieval D i
        have q315 := fun (q1 : ShelfModel.Stage) => have q313 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q5 _ (fun i => Type v) q4 (@Transfer.tr_std q1 (Type (v + 1)) (Type v)) :);
          have q7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :); have q312 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → q2 (q8.run i) → Type v) (q10 : Rep q8.stage D q9) =>
          have q12 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :); have q13 := (@Transfer.tr_std q8.stage (Type
          (u_1 + 1)) (Type u_1) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type (u_1 + 1)) (GermKit.U.standard (Type (u_1 + 1))) _ q14 _ (fun i => Type u_1) q12 q13 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q15 :); have q311 := (fun (q17 : Reidx q8.stage) (q18 : (i : ShelfModel.Sample) → q2 (q8.run (q17.run i)) → Type u_1) (q19 : Rep q17.stage E q18) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type u)
          (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q8.run (q17.run i))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx q3 q8) q17) :); have q22 := (@Transfer.tr_std q17.stage (Type (v + 1)) (Type v) :);
          have q33 := (fun (q23 : Obj.El I) (q24 : Reidx q17.stage) (q25 : (i : ShelfModel.Sample) → q2 (q8.run (q17.run (q24.run i)))) (q26 : Rep q24.stage q23 q25) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Type u)
          (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q8.run (q17.run (q24.run i)))) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q17) q24) :); have q28 := (@Transfer.tr_std q24.stage (Type (v + 1))
          (Type v) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q5 _ (fun i => Type v) q27 q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ D _
          (fun i => q9 (q17.run (q24.run i))) q29 (Rep.reidx (Rep.reidx q10 q17) q24) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q23 _ q25 q30 q26 :); (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 I q5 D q23) _ q31 :) :); have q34 := (opack_rep _ _ (ieval D) _ _ (fun i x => q9 (q17.run i) x) (Rep.reidx (Rep.reidx q3 q8) q17) q22 q33 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) q35 _
          (opack (ieval D)) _ (fun i x => q9 (q17.run i) x) q21 q34 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => Sigma ρ.2) _ _ q36 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type (max u v)) (GermKit.U.standard (Type
          (max u v))) _ q38 _ (fun i => (x : q2 (q8.run (q17.run i))) × q9 (q17.run i) x) (@Transfer.Prog.models_empty q17.stage) q37 :); have q40 := (@Transfer.tr_std q17.stage (Type (u_1 + 1)) GermKit.D :);
          have q41 := (Transfer.Prog.models_push _ (fun ρ => Type (u_1 + 1)) (GermKit.U.standard (Type (u_1 + 1))) _ Dyn _ (fun i => GermKit.D) q39 q40 :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q41 :);
          have q310 := (fun (q43 : Reidx q17.stage) (q44 : (i : ShelfModel.Sample) → (@Sigma.{u, v} (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q17 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q17) q43 i)))) fun (x : q2
          (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q17 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q17) q43 i)))) => q9 (@Reidx.run (@Reidx.stage q1 q8) q17 (@Reidx.run (@Reidx.stage
          (@Reidx.stage q1 q8) q17) q43 i)) x) → GermKit.D.{u_1}) (q45 : Rep q43.stage a q44) => have q79 := (fun (q49 : Obj.El I) (q50 : Reidx q43.stage) (q51 : (i : ShelfModel.Sample) → q2 (q8.run (q17.run (q43.run (q50.run i)))))
          (q52 : Rep q50.stage q49 q51) => have q53 := (@Transfer.tr_std q50.stage (Type (v + 1)) (Type v) :); have q54 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q17) q43) q50 :); have q55 := (Transfer.Prog.models_push _
          (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q8.run (q17.run (q43.run (q50.run i))))) (@Transfer.Prog.models_empty q50.stage) q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1))
          (GermKit.U.standard (Type (v + 1))) _ q5 _ (fun i => Type v) q55 q53 :); have q57 := (Rep.reidx (Rep.reidx (Rep.reidx q10 q17) q43) q50 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ D _ (fun i => q9
          (q17.run (q43.run (q50.run i)))) q56 q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q49 _ q51 q58 q52 :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q5 D q49) _ q59 :);
          have q72 := (fun (q62 : Obj.El I) (q63 : Reidx q50.stage) (q64 : (i : ShelfModel.Sample) → q2 (q8.run (q17.run (q43.run (q50.run (q63.run i)))))) (q65 : Rep q63.stage q62 q64) => have q66 := (@Transfer.tr_std q63.stage (Type
          (v + 1)) (Type v) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q8.run (q17.run (q43.run (q50.run (q63.run i)))))) (@Transfer.Prog.models_empty q63.stage)
          (@Rep.reidx _ _ _ I _ q54 q63) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q5 _ (fun i => Type v) q67 q66 :); have q69 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.2 → ρ.2) q11 _ D _ (fun i => q9 (q17.run (q43.run (q50.run (q63.run i))))) q68 (Rep.reidx q57 q63) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q62 _ q64 q69 q65 :); (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 I q5 D q62) _ q70 :) :); have q73 := (opack_rep _ _ (fun i => ieval D i) _ _ (fun i i_1 => q9 (q17.run (q43.run (q50.run i))) i_1) q54 q53 q72 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1))
          (GermKit.U.standard (Type (v + 1))) _ (fixed (Type v)) _ (fun i => Type v) q55 q53 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q35 _ q61 _ (fun i i_1 => q9 (q17.run (q43.run (q50.run i))) i_1) q74 q73 :);
          have q76 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q49 _ q51 q75 q52 :); have q77 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed (Type v)) q61 q49) _ q76 :); (Transfer.tr_eq _ _ (ieval D q49)
          (ieval q61 q49) _ _ q60 q77 :) :); have q80 := (Transfer.tr_all _ _ (fun i => ieval D i = ieval q61 i) (fun i i_1 => q9 (q17.run (q43.run i)) i_1 = q9 (q17.run (q43.run i)) i_1) (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q8) q17) q43) q79 :); have q309 := (fun (q81 : Reidx q43.stage) (q82 : ∀ (i : ShelfModel.Sample) (i_1 : q2 (q8.run (q17.run (q43.run (q81.run i))))), q9 (q17.run (q43.run (q81.run i))) i_1 = q9 (q17.run (q43.run
          (q81.run i))) i_1) => have q83 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q17) q43) q81 :); have q170 := (fun (q84 : Obj.El I) (q85 : Reidx q81.stage) (q86 : (i : ShelfModel.Sample) → q2 (q8.run (q17.run (q43.run
          (q81.run (q85.run i)))))) (q87 : Rep q85.stage q84 q86) => have q88 := (@Transfer.tr_std q85.stage (Type (v + 1)) (Type v) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _
          (fun i => q2 (q8.run (q17.run (q43.run (q81.run (q85.run i)))))) (@Transfer.Prog.models_empty q85.stage) (@Rep.reidx _ _ _ I _ q83 q85) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type
          (v + 1))) _ q5 _ (fun i => Type v) q89 q88 :); have q91 := (Rep.reidx (@Rep.reidx _ q11 _ D _ (Rep.reidx (Rep.reidx q10 q17) q43) q81) q85 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ D _ (fun i => q9
          (q17.run (q43.run (q81.run (q85.run i))))) q90 q91 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q84 _ q86 q92 q87 :); have q94 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q5 D q84) _ q93 :);
          let q96 := (ieval D q84 :); let q134 := (ieval q61 q84 :); have q135 := (IsInternal.pair._proof_1 h q84 :); have q168 := (fun (q95 : Obj.El q96) (q97 : Reidx q85.stage) (q98 : (i : ShelfModel.Sample) → q9 (q17.run (q43.run
          (q81.run (q85.run (q97.run i))))) (q86 (q97.run i))) (q99 : Rep q97.stage q95 q98) => have q100 := (@Transfer.tr_std q97.stage (Type (u_1 + 1)) (Type u_1) :); have q101 := (Transfer.Prog.models_push _ (fun ρ => Type u)
          (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q8.run (q17.run (q43.run (q81.run (q85.run (q97.run i))))))) (@Transfer.Prog.models_empty q97.stage) (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ q83 q85) q97) :);
          have q102 := (Transfer.Prog.models_push _ (fun ρ => Type (u_1 + 1)) (GermKit.U.standard (Type (u_1 + 1))) _ q14 _ (fun i => Type u_1) q101 q100 :); have q103 := (Rep.reidx (@Rep.reidx _ q20 _ E _ (@Rep.reidx _ q20 _ E _
          (@Rep.reidx _ q20 _ E q18 q19 q43) q81) q85) q97 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q20 _ E _ (fun i => q18 (q43.run (q81.run (q85.run (q97.run i))))) q102 q103 :);
          have q105 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q84 _ (fun i => q86 (q97.run i)) q104 (@Rep.reidx _ I _ q84 q86 q87 q97) :); have q106 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q14 E q84) _ q105 :);
          have q111 := (@ieval._proof_1 q38 Dyn a (IsInternal.pair h q84 q95) :); let q136 := (itransport q96 q134 q135 q95 :); have q166 := (fun (q107 : Obj.El (ieval E q84)) (q108 : Reidx q97.stage) (q109 : (i : ShelfModel.Sample) → q18
          (q43.run (q81.run (q85.run (q97.run (q108.run i))))) (q86 (q97.run (q108.run i)))) (q110 : Rep q108.stage q107 q109) => have q112 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2
          (q8.run (q17.run (q43.run (q81.run (q85.run (q97.run (q108.run i)))))))) (@Transfer.Prog.models_empty q108.stage) (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ q83 q85) q97) q108) :);
          have q113 := (@Transfer.tr_std q108.stage (Type (v + 1)) (Type v) :); have q125 := (fun (q114 : Obj.El I) (q115 : Reidx q108.stage) (q116 : (i : ShelfModel.Sample) → q2 (q8.run (q17.run (q43.run (q81.run (q85.run (q97.run
          (q108.run (q115.run i))))))))) (q117 : Rep q115.stage q114 q116) => have q118 := (Rep.reidx (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ q83 q85) q97) q108) q115 :); have q119 := (Transfer.Prog.models_push _
          (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q8.run (q17.run (q43.run (q81.run (q85.run (q97.run (q108.run (q115.run i))))))))) (@Transfer.Prog.models_empty q115.stage) q118 :);
          have q120 := (@Transfer.tr_std q115.stage (Type (v + 1)) (Type v) :); have q121 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q5 _ (fun i => Type v) q119 q120 :);
          have q122 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ D _ (fun i => q9 (q17.run (q43.run (q81.run (q85.run (q97.run (q108.run (q115.run i)))))))) q121 (@Rep.reidx _ q11 _ D _ (@Rep.reidx _ q11 _ D _
          (@Rep.reidx _ q11 _ D _ q91 q97) q108) q115) :); have q123 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q114 _ q116 q122 q117 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q5 D q114) _ q123 :) :);
          have q126 := (opack_rep _ _ (ieval D) _ _ (fun i x => q9 (q17.run (q43.run (q81.run (q85.run (q97.run (q108.run i)))))) x) (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ q83 q85) q97) q108) q113 q125 :);
          have q127 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) q35 _ (opack (ieval D)) _ (fun i x => q9 (q17.run (q43.run (q81.run (q85.run (q97.run (q108.run i)))))) x) q112 q126 :); have q128 := (Transfer.Prog.rep_readType _
          (fun ρ => Sigma ρ.2) _ _ q127 :); have q129 := (Transfer.Prog.models_push _ (fun ρ => Type (max u v)) (GermKit.U.standard (Type (max u v))) _ q38 _ (fun i => (x : q2 (q8.run (q17.run (q43.run (q81.run (q85.run (q97.run
          (q108.run i)))))))) × q9 (q17.run (q43.run (q81.run (q85.run (q97.run (q108.run i)))))) x) (@Transfer.Prog.models_empty q108.stage) q128 :); have q130 := (@Transfer.tr_std q108.stage (Type (u_1 + 1)) GermKit.D :);
          have q131 := (Transfer.Prog.models_push _ (fun ρ => Type (u_1 + 1)) (GermKit.U.standard (Type (u_1 + 1))) _ Dyn _ (fun i => GermKit.D) q129 q130 :); have q132 := (Rep.reidx (@Rep.reidx _ q46 _ a _ (@Rep.reidx _ q46 _ a _
          (@Rep.reidx _ q46 _ a q44 q45 q81) q85) q97) q108 :); have q133 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q46 _ a _ (fun i => q44 (q81.run (q85.run (q97.run (q108.run i))))) q131 q132 :); have q137 := (opack_rep _ _
          (fun i => ieval D i) _ _ (fun i x => q9 (q17.run (q43.run (q81.run (q85.run (q97.run (q108.run i)))))) x) (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ q83 q85) q97) q108) q113 q125 :);
          have q138 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) q35 _ q61 _ (fun i x => q9 (q17.run (q43.run (q81.run (q85.run (q97.run (q108.run i)))))) x) q112 q137 :); have q139 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.2) I _ q84 _ (fun i => q86 (q97.run (q108.run i))) q138 (@Rep.reidx _ I _ q84 _ (@Rep.reidx _ I _ q84 q86 q87 q97) q108) :); have q142 := (fun (q140 : ShelfModel.Sample) => q82 (q85.run (q97.run (q108.run q140))) (q86 (q97.run
          (q108.run q140))) :); have q143 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q5 _ (fun i => Type v) q112 q113 :); have q144 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.2 → ρ.2) q11 _ D _ (fun i => q9 (q17.run (q43.run (q81.run (q85.run (q97.run (q108.run i))))))) q143 (Rep.reidx (@Rep.reidx _ q11 _ D _ q91 q97) q108) :); have q145 := (Rep.reidx (@Rep.reidx _ I _ q84 q86 q87 q97) q108 :);
          have q146 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q84 _ (fun i => q86 (q97.run (q108.run i))) q144 q145 :); have q147 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q5 D q84) _ q146 :);
          have q148 := (Transfer.Prog.models_push _ (fun ρ => Type v) q5 _ q96 _ (fun i => q9 (q17.run (q43.run (q81.run (q85.run (q97.run (q108.run i)))))) (q86 (q97.run (q108.run i)))) (@Transfer.Prog.models_empty q108.stage) q147 :);
          have q149 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed (Type v)) q61 q84) _ (@Transfer.Prog.models_push _ _ _ I _ q84 _ _ (@Transfer.Prog.models_push _ _ _ q35 _ q61 _ _
          (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q112 q113) q137) q145) :); have q150 := (Transfer.Prog.models_push _ (fun ρ => Type v) q5 _ q134 _ (fun i => q9 (q17.run (q43.run (q81.run (q85.run (q97.run (q108.run i)))))) (q86
          (q97.run (q108.run i)))) q148 q149 :); have q151 := (@Transfer.Prog.models_assumeProof q108.stage ((_ : (_ : PUnit.{1}) × Type v) × Type v) (fun ρ => ρ.1.2 = ρ.2) (q96 = q134) (Transfer.Prog.push ((_ : PUnit.{1}) × Type v)
          (fun ρ => Type v) q5 (Transfer.Prog.push PUnit.{1} (fun ρ => Type v) q5 Transfer.Prog.empty q96) q134) q135 (fun i => ⟨⟨PUnit.unit, q9 (q17.run (q43.run (q81.run (q85.run (q97.run (q108.run i)))))) (q86 (q97.run
          (q108.run i)))⟩, q9 (q17.run (q43.run (q81.run (q85.run (q97.run (q108.run i)))))) (q86 (q97.run (q108.run i)))⟩) q142 q150 :); have q152 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q96 _ q95 _ (fun i => q98
          (q108.run i)) q151 (@Rep.reidx _ q96 _ q95 q98 q99 q108) :); have q153 := (Transfer.Prog.rep_read _ _ _ _ _ (itransport._proof_2 _ _ q135 q95) _ q152 :); have q154 := (@Transfer.Prog.models_push q108.stage
          ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) × ρ.1.2) (fun ρ => ρ.1.2 ρ.2) q134 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) (fun ρ => ρ.1.2) I (Transfer.Prog.push ((_ : PUnit.{1}) × Type u)
          (fun ρ => ρ.2 → Type v) q35 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) q61) q84) q136 (fun i => ⟨⟨⟨PUnit.unit, q2 (q8.run (q17.run (q43.run (q81.run (q85.run (q97.run
          (q108.run i)))))))⟩, fun i_1 => q9 (q17.run (q43.run (q81.run (q85.run (q97.run (q108.run i)))))) i_1⟩, q86 (q97.run (q108.run i))⟩) (fun i => cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q9 (q17.run (q43.run (q81.run (q85.run
          (q97.run (q108.run i)))))) (q86 (q97.run (q108.run i)))⟩, q9 (q17.run (q43.run (q81.run (q85.run (q97.run (q108.run i)))))) (q86 (q97.run (q108.run i)))⟩, q82 (q85.run (q97.run (q108.run i))) (q86 (q97.run (q108.run i)))⟩, q98
          (q108.run i)⟩) (q98 (q108.run i))) q139 q153 :); have q155 := (Transfer.Prog.rep_read _ _ _ _ _ (@ISigma.mk._proof_1 I q61 q84 q136) _ q154 :); have q156 := (@Transfer.Prog.models_push q108.stage ((ρ : (_ : (_ : PUnit.{1}) × Type
          (max u v)) × Type (u_1 + 1)) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q38 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type (max u v)) × Type (u_1 + 1)) (fun ρ => ρ.1.2 → ρ.2) q46 (Transfer.Prog.push ((_ : PUnit.{1}) × Type (max u v))
          (fun ρ => Type (u_1 + 1)) (GermKit.U.standard (Type (u_1 + 1))) (Transfer.Prog.push PUnit.{1} (fun ρ => Type (max u v)) (GermKit.U.standard (Type (max u v))) Transfer.Prog.empty q38) Dyn) a) (IsInternal.pair h q84 q95) (fun i =>
          ⟨⟨⟨PUnit.unit, (x : q2 (q8.run (q17.run (q43.run (q81.run (q85.run (q97.run (q108.run i)))))))) × q9 (q17.run (q43.run (q81.run (q85.run (q97.run (q108.run i)))))) x⟩, GermKit.D⟩, q44 (q81.run (q85.run (q97.run (q108.run i))))⟩)
          (fun i => ⟨q86 (q97.run (q108.run i)), cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q9 (q17.run (q43.run (q81.run (q85.run (q97.run (q108.run i)))))) (q86 (q97.run (q108.run i)))⟩, q9 (q17.run (q43.run (q81.run (q85.run (q97.run
          (q108.run i)))))) (q86 (q97.run (q108.run i)))⟩, q82 (q85.run (q97.run (q108.run i))) (q86 (q97.run (q108.run i)))⟩, q98 (q108.run i)⟩) (q98 (q108.run i))⟩) q133 q155 :); have q157 := (@Transfer.tr_std q108.stage (Type (u_1 + 1))
          (Type u_1) :); have q158 := (Transfer.Prog.models_push _ (fun ρ => Type (u_1 + 1)) (GermKit.U.standard (Type (u_1 + 1))) _ q14 _ (fun i => Type u_1) q112 q157 :); have q159 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.2 → ρ.2) q20 _ E _ (fun i => q18 (q43.run (q81.run (q85.run (q97.run (q108.run i)))))) q158 (Rep.reidx q103 q108) :); have q160 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q84 _ (fun i => q86 (q97.run
          (q108.run i))) q159 q145 :); have q161 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q14 E q84) _ q160 :); have q162 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q14 _ (ieval E q84) _ (fun i => q18 (q43.run
          (q81.run (q85.run (q97.run (q108.run i))))) (q86 (q97.run (q108.run i)))) (@Transfer.Prog.models_empty q108.stage) q161 :); have q163 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) (ieval E q84) _ q107 _ q109 q162 q110 :);
          have q164 := (Transfer.Prog.rep_read _ _ _ _ _ (@ibox._proof_1 (ieval E q84) q107) _ q163 :); (Transfer.tr_eq _ _ (ieval a (IsInternal.pair h q84 q95)) (ibox q107) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q111 _ q156) q164 :) :);
          (@Transfer.tr_ex q97.stage (ieval E q84) (fun i => q18 (q43.run (q81.run (q85.run (q97.run i)))) (q86 (q97.run i))) (fun x => ieval a (IsInternal.pair h q84 q95) = ibox x) (fun i x => q44 (q81.run (q85.run (q97.run i))) ⟨q86
          (q97.run i), cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q9 (q17.run (q43.run (q81.run (q85.run (q97.run i))))) (q86 (q97.run i))⟩, q9 (q17.run (q43.run (q81.run (q85.run (q97.run i))))) (q86 (q97.run i))⟩, q82 (q85.run (q97.run i))
          (q86 (q97.run i))⟩, q98 i⟩) (q98 i)⟩ = { type := q18 (q43.run (q81.run (q85.run (q97.run i)))) (q86 (q97.run i)), val := x }) q106 q166 :) :); (@Transfer.tr_all q85.stage q96 (fun i => q9 (q17.run (q43.run (q81.run (q85.run i))))
          (q86 i)) (fun (k : Obj.El q96) => ∃ (x : Obj.El (ieval E q84)), ieval a (IsInternal.pair h q84 k) = ibox x) (fun i k => ∃ x, q44 (q81.run (q85.run i)) ⟨q86 i, cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q9 (q17.run (q43.run (q81.run
          (q85.run i)))) (q86 i)⟩, q9 (q17.run (q43.run (q81.run (q85.run i)))) (q86 i)⟩, q82 (q85.run i) (q86 i)⟩, k⟩) k⟩ = { type := q18 (q43.run (q81.run (q85.run i))) (q86 i), val := x }) q94 q168 :) :);
          have q171 := (Transfer.tr_all _ _ (fun (i : Obj.El I) => ∀ (k : Obj.El (ieval D i)), ∃ (x : Obj.El (ieval E i)), ieval a (IsInternal.pair h i k) = ibox x) (fun i i_1 => ∀ (k : q9 (q17.run (q43.run (q81.run i))) i_1), ∃ x, q44
          (q81.run i) ⟨i_1, cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q9 (q17.run (q43.run (q81.run i))) i_1⟩, q9 (q17.run (q43.run (q81.run i))) i_1⟩, q82 i i_1⟩, k⟩) k⟩ = { type := q18 (q43.run (q81.run i)) i_1, val := x }) q83 q170 :);
          have q308 := (fun (q172 : Reidx q81.stage) (q173 : ∀ (i : ShelfModel.Sample) (i_1 : q2 (q8.run (q17.run (q43.run (q81.run (q172.run i)))))) (k : q9 (q17.run (q43.run (q81.run (q172.run i)))) i_1), ∃ x, q44 (q81.run (q172.run i))
          ⟨i_1, cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q9 (q17.run (q43.run (q81.run (q172.run i)))) i_1⟩, q9 (q17.run (q43.run (q81.run (q172.run i)))) i_1⟩, q82
          (q172.run i) i_1⟩, k⟩) k⟩ = { type := q18 (q43.run (q81.run (q172.run i))) i_1, val := x }) => have q174 := (@Transfer.tr_std q172.stage (Type ((max u_1 v) + 1)) GermKit.D :); have q175 := (Transfer.Prog.models_push _ (fun ρ =>
          Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q8.run (q17.run (q43.run (q81.run (q172.run i)))))) (@Transfer.Prog.models_empty q172.stage) (@Rep.reidx _ _ _ I _ q83 q172) :); have q176 := (Transfer.Prog.models_push _
          (fun ρ => Type ((max u_1 v) + 1)) (GermKit.U.standard (Type ((max u_1 v) + 1))) _ Dyn _ (fun i => GermKit.D) q175 q174 :); have q177 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q176 :); have q303 := (fun
          (q178 : Obj.El.{max u ((max u_1 v) + 1)} (Arr.{u, (max u_1 v) + 1} I Dyn.{max u_1 v})) (q179 : Reidx q172.stage) (q180 : (i : ShelfModel.Sample) → q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q17 (@Reidx.run (@Reidx.stage
          (@Reidx.stage q1 q8) q17) q43 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q17) q43) q81 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q17) q43) q81) q172 (@Reidx.run (@Reidx.stage
          (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q17) q43) q81) q172) q179 i)))))) → GermKit.D.{max u_1 v}) (q181 : Rep q179.stage q178 q180) => have q195 := (Rep.reidx (@Rep.reidx _ q20 _ E _ (@Rep.reidx _ q20 _ E _
          (@Rep.reidx _ q20 _ E q18 q19 q43) q81) q172) q179 :); have q301 := (fun (q182 : Obj.El I) (q183 : Reidx q179.stage) (q184 : (i : ShelfModel.Sample) → q2 (q8.run (q17.run (q43.run (q81.run (q172.run (q179.run (q183.run i))))))))
          (q185 : Rep q183.stage q182 q184) => have q186 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q8.run (q17.run (q43.run (q81.run (q172.run (q179.run (q183.run i))))))))
          (@Transfer.Prog.models_empty q183.stage) (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ q83 q172) q179) q183) :); have q187 := (@Transfer.tr_std q183.stage (Type (v + 1)) (Type v) :);
          have q188 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q5 _ (fun i => Type v) q186 q187 :); have q189 := (Rep.reidx (@Rep.reidx _ q11 _ D _ (@Rep.reidx _ q11 _ D _
          (@Rep.reidx _ q11 _ D _ (Rep.reidx (Rep.reidx q10 q17) q43) q81) q172) q179) q183 :); have q190 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ D _ (fun i => q9 (q17.run (q43.run (q81.run (q172.run (q179.run
          (q183.run i))))))) q188 q189 :); have q191 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q182 _ q184 q190 q185 :); have q192 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q5 D q182) _ q191 :);
          let q193 := (ieval D q182 :); have q194 := (Transfer.Prog.models_push _ (fun ρ => Type v) q5 _ q193 _ (fun i => q9 (q17.run (q43.run (q81.run (q172.run (q179.run (q183.run i)))))) (q184 i))
          (@Transfer.Prog.models_empty q183.stage) q192 :); have q196 := (@Transfer.tr_std q183.stage (Type (u_1 + 1)) (Type u_1) :); have q197 := (Transfer.Prog.models_push _ (fun ρ => Type (u_1 + 1)) (GermKit.U.standard (Type
          (u_1 + 1))) _ q14 _ (fun i => Type u_1) q186 q196 :); have q198 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q20 _ E _ (fun i => q18 (q43.run (q81.run (q172.run (q179.run (q183.run i)))))) q197 (Rep.reidx q195 q183) :);
          have q199 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q182 _ q184 q198 q185 :); have q200 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q14 E q182) _ q199 :); let q201 := (ieval E q182 :);
          have q202 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q14 _ q201 _ (fun i => q18 (q43.run (q81.run (q172.run (q179.run (q183.run i))))) (q184 i)) q194 q200 :); have q203 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q202 :); let q205 := (Arr q193 q201 :); have q258 := (Rep.reidx (@Rep.reidx _ q46 _ a _ (@Rep.reidx _ q46 _ a _ (@Rep.reidx _ q46 _ a q44 q45 q81) q172) q179) q183 :); let q260 := (ieval q61 q182 :);
          have q261 := (IsInternal.pair._proof_1 h q182 :); have q299 := (fun (q204 : Obj.El q205) (q206 : Reidx q183.stage) (q207 : (i : ShelfModel.Sample) → q9 (q17.run (q43.run (q81.run (q172.run (q179.run (q183.run (q206.run i)))))))
          (q184 (q206.run i)) → q18 (q43.run (q81.run (q172.run (q179.run (q183.run (q206.run i)))))) (q184 (q206.run i))) (q208 : Rep q206.stage q204 q207) => have q209 := (Rep.reidx (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _
          (@Rep.reidx _ _ _ I _ q83 q172) q179) q183) q206 :); have q210 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q8.run (q17.run (q43.run (q81.run (q172.run (q179.run (q183.run
          (q206.run i))))))))) (@Transfer.Prog.models_empty q206.stage) q209 :); have q211 := (@Transfer.tr_std q206.stage (Type (v + 1)) (Type v) :); have q212 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard
          (Type (v + 1))) _ q5 _ (fun i => Type v) q210 q211 :); have q213 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ D _ (fun i => q9 (q17.run (q43.run (q81.run (q172.run (q179.run (q183.run (q206.run i)))))))) q212
          (@Rep.reidx _ q11 _ D _ q189 q206) :); have q214 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q182 _ (fun i => q184 (q206.run i)) q213 (@Rep.reidx _ I _ q182 q184 q185 q206) :);
          have q215 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q5 D q182) _ q214 :); have q216 := (Transfer.Prog.models_push _ (fun ρ => Type v) q5 _ q193 _ (fun i => q9 (q17.run (q43.run (q81.run (q172.run (q179.run (q183.run
          (q206.run i))))))) (q184 (q206.run i))) (@Transfer.Prog.models_empty q206.stage) q215 :); have q217 := (@Transfer.tr_std q206.stage (Type (u_1 + 1)) (Type u_1) :); have q218 := (Transfer.Prog.models_push _ (fun ρ => Type
          (u_1 + 1)) (GermKit.U.standard (Type (u_1 + 1))) _ q14 _ (fun i => Type u_1) q210 q217 :); have q219 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q20 _ E _ (fun i => q18 (q43.run (q81.run (q172.run (q179.run (q183.run
          (q206.run i))))))) q218 (Rep.reidx (Rep.reidx q195 q183) q206) :); have q220 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q182 _ (fun i => q184 (q206.run i)) q219 (Rep.reidx q185 q206) :);
          have q221 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q14 E q182) _ q220 :); have q222 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q14 _ q201 _ (fun i => q18 (q43.run (q81.run (q172.run (q179.run (q183.run
          (q206.run i)))))) (q184 (q206.run i))) q216 q221 :); have q223 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q222 :); have q224 := (Transfer.Prog.models_push _ (fun ρ => Type (max u_1 v)) (GermKit.U.standard (Type
          (max u_1 v))) _ q205 _ (fun i => q9 (q17.run (q43.run (q81.run (q172.run (q179.run (q183.run (q206.run i))))))) (q184 (q206.run i)) → q18 (q43.run (q81.run (q172.run (q179.run (q183.run (q206.run i)))))) (q184 (q206.run i)))
          (@Transfer.Prog.models_empty q206.stage) q223 :); have q225 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) q205 _ q204 _ q207 q224 q208 :); have q226 := (Transfer.Prog.rep_read _ _ _ _ _ (@ibox._proof_1 q205 q204) _ q225 :);
          have q227 := (@Transfer.tr_std q206.stage (Type ((max u_1 v) + 1)) GermKit.D :); have q228 := (Transfer.Prog.models_push _ (fun ρ => Type ((max u_1 v) + 1)) (GermKit.U.standard (Type ((max u_1 v) + 1))) _ Dyn _ (fun i =>
          GermKit.D) q210 q227 :); have q229 := (Rep.reidx (@Rep.reidx _ _ _ q178 q180 q181 q183) q206 :); have q230 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr.{u, (max u_1 v) + 1} I Dyn.{max u_1 v}) _ q178 _ (fun i => q180
          (q183.run (q206.run i))) q228 q229 :); have q231 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q182 _ (fun i => q184 (q206.run i)) q230 (Rep.reidx q185 q206) :); have q232 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 I Dyn q178 q182) _ q231 :); have q233 := (Transfer.tr_eq _ _ (ibox q204) (ieval q178 q182) _ _ q226 q232 :); have q297 := (fun (q234 : Obj.El q193) (q235 : Reidx q206.stage) (q236 : (i : ShelfModel.Sample) → q9
          (q17.run (q43.run (q81.run (q172.run (q179.run (q183.run (q206.run (q235.run i)))))))) (q184 (q206.run (q235.run i)))) (q237 : Rep q235.stage q234 q236) => have q238 := (@ieval._proof_1 q38 Dyn a (IsInternal.pair h q182 q234) :);
          have q239 := (@Transfer.tr_std q235.stage (Type (v + 1)) (Type v) :); have q250 := (fun (q240 : Obj.El I) (q241 : Reidx q235.stage) (q242 : (i : ShelfModel.Sample) → q2 (q8.run (q17.run (q43.run (q81.run (q172.run (q179.run
          (q183.run (q206.run (q235.run (q241.run i))))))))))) (q243 : Rep q241.stage q240 q242) => have q244 := (@Transfer.tr_std q241.stage (Type (v + 1)) (Type v) :); have q245 := (Transfer.Prog.models_push _ (fun ρ => Type u)
          (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q8.run (q17.run (q43.run (q81.run (q172.run (q179.run (q183.run (q206.run (q235.run (q241.run i))))))))))) (@Transfer.Prog.models_empty q241.stage) (@Rep.reidx _ _ _ I _
          (@Rep.reidx _ _ _ I _ q209 q235) q241) :); have q246 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q5 _ (fun i => Type v) q245 q244 :); have q247 := (Transfer.Prog.models_push _
          (fun ρ => ρ.1.2 → ρ.2) q11 _ D _ (fun i => q9 (q17.run (q43.run (q81.run (q172.run (q179.run (q183.run (q206.run (q235.run (q241.run i)))))))))) q246 (@Rep.reidx _ q11 _ D _ (@Rep.reidx _ q11 _ D _
          (@Rep.reidx _ q11 _ D _ q189 q206) q235) q241) :); have q248 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q240 _ q242 q247 q243 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q5 D q240) _ q248 :) :);
          have q251 := (opack_rep _ _ (ieval D) _ _ (fun i x => q9 (q17.run (q43.run (q81.run (q172.run (q179.run (q183.run (q206.run (q235.run i)))))))) x) (@Rep.reidx _ _ _ I _ q209 q235) q239 q250 :);
          have q252 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q8.run (q17.run (q43.run (q81.run (q172.run (q179.run (q183.run (q206.run (q235.run i))))))))))
          (@Transfer.Prog.models_empty q235.stage) (@Rep.reidx _ _ _ I _ q209 q235) :); have q253 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) q35 _ (opack (ieval D)) _ (fun i x => q9 (q17.run (q43.run (q81.run (q172.run
          (q179.run (q183.run (q206.run (q235.run i)))))))) x) q252 q251 :); have q254 := (Transfer.Prog.rep_readType _ (fun ρ => Sigma ρ.2) _ _ q253 :); have q255 := (Transfer.Prog.models_push _ (fun ρ => Type (max u v))
          (GermKit.U.standard (Type (max u v))) _ q38 _ (fun i => (x : q2 (q8.run (q17.run (q43.run (q81.run (q172.run (q179.run (q183.run (q206.run (q235.run i)))))))))) × q9 (q17.run (q43.run (q81.run (q172.run (q179.run (q183.run
          (q206.run (q235.run i)))))))) x) (@Transfer.Prog.models_empty q235.stage) q254 :); have q256 := (@Transfer.tr_std q235.stage (Type (u_1 + 1)) GermKit.D :); have q257 := (Transfer.Prog.models_push _ (fun ρ => Type (u_1 + 1))
          (GermKit.U.standard (Type (u_1 + 1))) _ Dyn _ (fun i => GermKit.D) q255 q256 :); have q259 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q46 _ a _ (fun i => q44 (q81.run (q172.run (q179.run (q183.run (q206.run
          (q235.run i))))))) q257 (Rep.reidx (Rep.reidx q258 q206) q235) :); let q262 := (itransport q193 q260 q261 q234 :); have q263 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) q35 _ q61 _ (fun i x => q9 (q17.run (q43.run
          (q81.run (q172.run (q179.run (q183.run (q206.run (q235.run i)))))))) x) q252 (@opack_rep _ I _ _ _ _ _ (@Rep.reidx _ _ _ I _ q209 q235) q239 q250) :); have q264 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ q182 _ (fun i =>
          q184 (q206.run (q235.run i))) q263 (Rep.reidx (Rep.reidx q185 q206) q235) :); have q267 := (fun (q265 : ShelfModel.Sample) => q82 (q172.run (q179.run (q183.run (q206.run (q235.run q265))))) (q184 (q206.run (q235.run q265))) :);
          have q268 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q5 _ (fun i => Type v) q252 q239 :); have q269 := (Rep.reidx (@Rep.reidx _ q11 _ D _ q189 q206) q235 :);
          have q270 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ D _ (fun i => q9 (q17.run (q43.run (q81.run (q172.run (q179.run (q183.run (q206.run (q235.run i))))))))) q268 q269 :);
          have q271 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q182 _ (fun i => q184 (q206.run (q235.run i))) q270 (Rep.reidx (Rep.reidx q185 q206) q235) :); have q272 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 I q5 D q182) _ q271 :); have q273 := (Transfer.Prog.models_push _ (fun ρ => Type v) q5 _ q193 _ (fun i => q9 (q17.run (q43.run (q81.run (q172.run (q179.run (q183.run (q206.run (q235.run i)))))))) (q184 (q206.run
          (q235.run i)))) (@Transfer.Prog.models_empty q235.stage) q272 :); have q274 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ (fixed (Type v)) _ (fun i => Type v) q252 q239 :);
          have q275 := (opack_rep _ _ (fun i => ieval D i) _ _ (fun i x => q9 (q17.run (q43.run (q81.run (q172.run (q179.run (q183.run (q206.run (q235.run i)))))))) x) (@Rep.reidx _ _ _ I _ q209 q235) q239 q250 :);
          have q276 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q35 _ q61 _ (fun i x => q9 (q17.run (q43.run (q81.run (q172.run (q179.run (q183.run (q206.run (q235.run i)))))))) x) q274 q275 :);
          have q277 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q182 _ (fun i => q184 (q206.run (q235.run i))) q276 (Rep.reidx (Rep.reidx q185 q206) q235) :); have q278 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I
          (fixed (Type v)) q61 q182) _ q277 :); have q279 := (Transfer.Prog.models_push _ (fun ρ => Type v) q5 _ q260 _ (fun i => q9 (q17.run (q43.run (q81.run (q172.run (q179.run (q183.run (q206.run (q235.run i)))))))) (q184 (q206.run
          (q235.run i)))) q273 q278 :); have q280 := (@Transfer.Prog.models_assumeProof q235.stage ((_ : (_ : PUnit.{1}) × Type v) × Type v) (fun ρ => ρ.1.2 = ρ.2) (q193 = q260) (Transfer.Prog.push ((_ : PUnit.{1}) × Type v) (fun ρ =>
          Type v) q5 (Transfer.Prog.push PUnit.{1} (fun ρ => Type v) q5 Transfer.Prog.empty q193) q260) q261 (fun i => ⟨⟨PUnit.unit, q9 (q17.run (q43.run (q81.run (q172.run (q179.run (q183.run (q206.run (q235.run i)))))))) (q184 (q206.run
          (q235.run i)))⟩, q9 (q17.run (q43.run (q81.run (q172.run (q179.run (q183.run (q206.run (q235.run i)))))))) (q184 (q206.run (q235.run i)))⟩) q267 q279 :); have q281 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.1.2) q193 _ q234 _ q236 q280 q237 :); have q282 := (Transfer.Prog.rep_read _ _ _ _ _ (itransport._proof_2 _ _ q261 q234) _ q281 :); have q283 := (@Transfer.Prog.models_push q235.stage
          ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) × ρ.1.2) (fun ρ => ρ.1.2 ρ.2) q260 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) (fun ρ => ρ.1.2) I (Transfer.Prog.push ((_ : PUnit.{1}) × Type u)
          (fun ρ => ρ.2 → Type v) q35 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) q61) q182) q262 (fun i => ⟨⟨⟨PUnit.unit, q2 (q8.run (q17.run (q43.run (q81.run (q172.run (q179.run
          (q183.run (q206.run (q235.run i)))))))))⟩, fun i_1 => q9 (q17.run (q43.run (q81.run (q172.run (q179.run (q183.run (q206.run (q235.run i)))))))) i_1⟩, q184 (q206.run (q235.run i))⟩) (fun i => cast (itransport._proof_1
          ⟨⟨⟨⟨PUnit.unit, q9 (q17.run (q43.run (q81.run (q172.run (q179.run (q183.run (q206.run (q235.run i)))))))) (q184 (q206.run (q235.run i)))⟩, q9 (q17.run (q43.run (q81.run (q172.run (q179.run (q183.run (q206.run (q235.run i))))))))
          (q184 (q206.run (q235.run i)))⟩, q82 (q172.run (q179.run (q183.run (q206.run (q235.run i))))) (q184 (q206.run (q235.run i)))⟩, q236 i⟩) (q236 i)) q264 q282 :); have q284 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ISigma.mk._proof_1 I q61 q182 q262) _ q283 :); have q285 := (@Transfer.Prog.models_push q235.stage ((ρ : (_ : (_ : PUnit.{1}) × Type (max u v)) × Type (u_1 + 1)) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q38 (Transfer.Prog.push
          ((_ : (_ : PUnit.{1}) × Type (max u v)) × Type (u_1 + 1)) (fun ρ => ρ.1.2 → ρ.2) q46 (Transfer.Prog.push ((_ : PUnit.{1}) × Type (max u v)) (fun ρ => Type (u_1 + 1)) (GermKit.U.standard (Type (u_1 + 1)))
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type (max u v)) (GermKit.U.standard (Type (max u v))) Transfer.Prog.empty q38) Dyn) a) (IsInternal.pair h q182 q234) (fun i => ⟨⟨⟨PUnit.unit, (x : q2 (q8.run (q17.run (q43.run (q81.run
          (q172.run (q179.run (q183.run (q206.run (q235.run i)))))))))) × q9 (q17.run (q43.run (q81.run (q172.run (q179.run (q183.run (q206.run (q235.run i)))))))) x⟩, GermKit.D⟩, q44 (q81.run (q172.run (q179.run (q183.run (q206.run
          (q235.run i))))))⟩) (fun i => ⟨q184 (q206.run (q235.run i)), cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q9 (q17.run (q43.run (q81.run (q172.run (q179.run (q183.run (q206.run (q235.run i)))))))) (q184 (q206.run (q235.run i)))⟩, q9
          (q17.run (q43.run (q81.run (q172.run (q179.run (q183.run (q206.run (q235.run i)))))))) (q184 (q206.run (q235.run i)))⟩, q82 (q172.run (q179.run (q183.run (q206.run (q235.run i))))) (q184 (q206.run (q235.run i)))⟩, q236 i⟩)
          (q236 i)⟩) q259 q284 :); have q286 := (@Transfer.tr_std q235.stage (Type (u_1 + 1)) (Type u_1) :); have q287 := (Transfer.Prog.models_push _ (fun ρ => Type (u_1 + 1)) (GermKit.U.standard (Type (u_1 + 1))) _ q14 _ (fun i =>
          Type u_1) q252 q286 :); have q288 := (Rep.reidx (Rep.reidx (Rep.reidx q195 q183) q206) q235 :); have q289 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q20 _ E _ (fun i => q18 (q43.run (q81.run (q172.run (q179.run
          (q183.run (q206.run (q235.run i)))))))) q287 q288 :); have q290 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q182 _ (fun i => q184 (q206.run (q235.run i))) q289 (Rep.reidx (Rep.reidx q185 q206) q235) :);
          have q291 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q14 E q182) _ q290 :); have q292 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q14 _ q201 _ (fun i => q18 (q43.run (q81.run (q172.run (q179.run (q183.run
          (q206.run (q235.run i))))))) (q184 (q206.run (q235.run i)))) (@Transfer.Prog.models_empty q235.stage) q291 :); have q293 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q193 q201 q204 q234) _
          (@Transfer.Prog.models_push _ _ _ q193 _ q234 _ q236 (@Transfer.Prog.models_push _ _ _ q205 _ q204 _ _ (@Transfer.Prog.models_push _ _ _ q14 _ q201 _ _ q273 q291) (@Rep.reidx _ q205 _ q204 q207 q208 q235)) q237) :);
          have q294 := (@Transfer.Prog.models_push q235.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2) q201 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q14 Transfer.Prog.empty q201) (ieval q204 q234) (fun i => ⟨PUnit.unit, q18
          (q43.run (q81.run (q172.run (q179.run (q183.run (q206.run (q235.run i))))))) (q184 (q206.run (q235.run i)))⟩) (fun i => q207 (q235.run i) (q236 i)) q292 q293 :); have q295 := (Transfer.Prog.rep_read _ _ _ _ _ (@ibox._proof_1 q201
          (ieval q204 q234)) _ q294 :); (Transfer.tr_eq _ _ (ieval a (IsInternal.pair h q182 q234)) (ibox (ieval q204 q234)) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q238 _ q285) q295 :) :); have q298 := (@Transfer.tr_all q206.stage q193
          (fun i => q9 (q17.run (q43.run (q81.run (q172.run (q179.run (q183.run (q206.run i))))))) (q184 (q206.run i))) (fun k => ieval a (IsInternal.pair h q182 k) = ibox (ieval q204 k)) (fun i k => q44 (q81.run (q172.run (q179.run
          (q183.run (q206.run i))))) ⟨q184 (q206.run i), cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q9 (q17.run (q43.run (q81.run (q172.run (q179.run (q183.run (q206.run i))))))) (q184 (q206.run i))⟩, q9 (q17.run (q43.run (q81.run (q172.run
          (q179.run (q183.run (q206.run i))))))) (q184 (q206.run i))⟩, q82 (q172.run (q179.run (q183.run (q206.run i)))) (q184
          (q206.run i))⟩, k⟩) k⟩ = { type := q18 (q43.run (q81.run (q172.run (q179.run (q183.run (q206.run i)))))) (q184 (q206.run i)), val := q207 i k }) q215 q297 :); (Transfer.tr_and _ _ _ _ q233 q298 :) :);
          (@Transfer.tr_ex q183.stage q205 (fun i => q9 (q17.run (q43.run (q81.run (q172.run (q179.run (q183.run i)))))) (q184 i) → q18 (q43.run (q81.run (q172.run (q179.run (q183.run i))))) (q184 i)) (fun g =>
          ibox g = ieval q178 q182 ∧ ∀ (k : Obj.El q193), ieval a (IsInternal.pair h q182 k) = ibox (ieval g k)) (fun i g =>
          { type := q9 (q17.run (q43.run (q81.run (q172.run (q179.run (q183.run i)))))) (q184 i) → q18 (q43.run (q81.run (q172.run (q179.run (q183.run i))))) (q184 i), val := g } = q180 (q183.run i) (q184 i) ∧ ∀ (k : q9 (q17.run (q43.run
          (q81.run (q172.run (q179.run (q183.run i)))))) (q184 i)), q44 (q81.run (q172.run (q179.run (q183.run i)))) ⟨q184 i, cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q9 (q17.run (q43.run (q81.run (q172.run (q179.run (q183.run i))))))
          (q184 i)⟩, q9 (q17.run (q43.run (q81.run (q172.run (q179.run (q183.run i)))))) (q184 i)⟩, q82 (q172.run (q179.run (q183.run i)))
          (q184 i)⟩, k⟩) k⟩ = { type := q18 (q43.run (q81.run (q172.run (q179.run (q183.run i))))) (q184 i), val := g k }) q203 q299 :) :); (Transfer.tr_all _ _ (fun (i : Obj.El I) => ∃ (g : Obj.El (Arr (ieval D i)
          (ieval E i))), ibox g = ieval q178 i ∧ ∀ (k : Obj.El (ieval D i)), ieval a (IsInternal.pair h i k) = ibox (ieval g k)) (fun i i_1 =>
          ∃ g, { type := q9 (q17.run (q43.run (q81.run (q172.run (q179.run i))))) i_1 → q18 (q43.run (q81.run (q172.run (q179.run i)))) i_1, val := g } = q180 i i_1 ∧ ∀ (k : q9 (q17.run (q43.run (q81.run (q172.run (q179.run i))))) i_1), q44
          (q81.run (q172.run (q179.run i))) ⟨i_1, cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q9 (q17.run (q43.run (q81.run (q172.run (q179.run i))))) i_1⟩, q9 (q17.run (q43.run (q81.run (q172.run (q179.run i))))) i_1⟩, q82 (q172.run
          (q179.run i)) i_1⟩, k⟩) k⟩ = { type := q18 (q43.run (q81.run (q172.run (q179.run i)))) i_1, val := g k }) (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ q83 q172) q179) q301 :) :); have q304 := (@Transfer.tr_ex q172.stage
          (Arr.{u, (max u_1 v) + 1} I Dyn.{max u_1 v}) (fun (i : ShelfModel.Sample) => q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q17 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q17) q43 (@Reidx.run (@Reidx.stage (@Reidx.stage
          (@Reidx.stage q1 q8) q17) q43) q81 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q17) q43) q81) q172 i))))) → GermKit.D.{max u_1 v}) (fun (b : Obj.El (Arr I Dyn)) => ∀ (i : Obj.El I), ∃ (g : Obj.El
          (Arr (ieval D i) (ieval E i))), ibox g = ieval b i ∧ ∀ (k : Obj.El (ieval D i)), ieval a (IsInternal.pair h i k) = ibox (ieval g k)) (fun i b => ∀ (i_1 : q2 (q8.run (q17.run (q43.run (q81.run
          (q172.run i)))))), ∃ g, { type := q9 (q17.run (q43.run (q81.run (q172.run i)))) i_1 → q18 (q43.run (q81.run (q172.run i))) i_1, val := g } = b i_1 ∧ ∀ (k : q9 (q17.run (q43.run (q81.run (q172.run i)))) i_1), q44 (q81.run
          (q172.run i)) ⟨i_1, cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q9 (q17.run (q43.run (q81.run (q172.run i)))) i_1⟩, q9 (q17.run (q43.run (q81.run (q172.run i)))) i_1⟩, q82
          (q172.run i) i_1⟩, k⟩) k⟩ = { type := q18 (q43.run (q81.run (q172.run i))) i_1, val := g k }) q177 q303 :); have q306 := (fun (q305 : ShelfModel.Sample) => q0 _ _ _ (q82 (q172.run q305)) (q173 q305) :);
          (Transfer.doneBase q172.stage _ (Transfer.finish _ _ q304 q306) :) :); (Transfer.dischargeProof _ _ _ m _ q171 q308 :) :); (Transfer.dischargeProof _ _ _ q48 _ q80 q309 :) :); (Transfer.discharge _ _ q46 _ _ q42 q310 :) :);
          (Transfer.discharge _ _ q20 _ _ q16 q311 :) :); (Transfer.discharge _ _ q11 _ _ q7 q312 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q313 :)
        exact Transfer.doneClose _ _ q315); clear I D E f h a ea ea' m; intro I D E a capture m)
    choose g e using m
    exact ⟨_,fun i => ⟨g i,rfl,e i⟩⟩
  choose g box spec using hb
  exact ⟨g,⟨b,funext box⟩,fun i k => ibox_inj ((spec i k).symm.trans (ea' i k))⟩

theorem pack (hD : IsInternal D) (hE : IsInternal E)
    (hf : Boxed (fun p : Extend D => f (Extend.index p) (hD.slot p))) :
    Boxed (fun i => ipack (f i)) := by
  obtain ⟨g,hg,e⟩ := packed_exists hD hE hf
  convert hg using 1
  exact funext fun i => by rw [← funext (e i)]; exact opack_arr ..

/-- Packing functions is boxed if applying them to boxed inputs
(after internal reindexing) gives boxed outputs. Requires internal
domain and codomain families. -/
theorem packed (hD : IsInternal D) (hE : IsInternal E)
    (hf : ∀ (J : Obj.{max u v}) (r : J → I), IsInternal r →
      ∀ k : ∀ j, D (r j), Boxed k → Boxed (fun j => f (r j) (k j))) :
    Boxed (fun i => ipack (f i)) :=
  pack hD hE (hf _ _ hD.index_internal _ hD.boxed_slot)

theorem opacked (hD : IsInternal D) (hE : IsInternal E)
    (hf : ∀ (J : Obj.{max u v}) (r : J → I), IsInternal r →
      ∀ k : ∀ j, D (r j), Boxed k → Boxed (fun j => f (r j) (k j))) :
    Boxed (fun i => opack (f i)) :=
  packed hD hE hf

theorem opackedOn (hD : IsInternal D) (hE : IsInternal E)
    (p : ∀ i, IPred (D i))
    (hf : ∀ (J : Obj.{max u v}) (r : J → I), IsInternal r →
      ∀ k : ∀ j, D (r j), Boxed k → Boxed (fun j => f (r j) (k j))) :
    Boxed (fun i => opackOn (p i) (f i)) := by
  obtain ⟨g,hg,e⟩ := packed_exists hD hE (hf _ _ hD.index_internal _ hD.boxed_slot)
  convert hg using 1
  exact funext fun i => by
    rw [← funext (e i),opackOn,if_pos (isInternal_arr _)]
    exact opack_arr ..

theorem eq_pred {x y : ∀ i, D i} (hx : Boxed x) (hy : Boxed y) :
    IsPredicate (fun i => x i = y i) := by
  obtain ⟨x',hx⟩ := hx
  obtain ⟨y',hy⟩ := hy
  have e : (fun i => x i = y i) = fun i => x' i = y' i :=
    funext fun i => by
      rw [← congrFun hx i, ← congrFun hy i]
      exact propext ⟨congrArg _,ibox_inj⟩
  rw [e]
  (set_option backward.isDefEq.respectTransparency false in
   have q58 := fun (q1 : ShelfModel.Stage) => have q56 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ q2
     (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ Dyn _ (fun i => GermKit.D) q4 (@Transfer.tr_std q1 (Type (v + 1)) GermKit.D) :);
     have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q54 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (@Reidx.run q1 q7 i) → GermKit.D.{v}) (q9 : Rep q7.stage x' q8) =>
     have q10 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (@Transfer.tr_std q7.stage (Type
     (v + 1)) GermKit.D :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ Dyn _ (fun i => GermKit.D) q10 q11 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ =>
     ρ.1.2 → ρ.2) _ _ q12 :); have q52 := (fun (q14 : Reidx q7.stage) (q15 : (i : ShelfModel.Sample) → q2 (@Reidx.run q1 q7 (@Reidx.run (@Reidx.stage q1 q7) q14 i)) → GermKit.D.{v}) (q16 : Rep q14.stage y' q15) =>
     have q17 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q7.run (q14.run i))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx q3 q7) q14) :);
     have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q17 (@Transfer.tr_std q14.stage Type Prop) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ =>
     ρ.1.2 → ρ.2) _ _ q18 :); have q46 := (fun (q20 : Obj.El (Arr I (fixed Prop))) (q21 : Reidx q14.stage) (q22 : (i : ShelfModel.Sample) → q2 (q7.run (q14.run (q21.run i))) → Prop) (q23 : Rep q21.stage q20 q22) => have q44 := (fun
     (q24 : Obj.El I) (q25 : Reidx q21.stage) (q26 : (i : ShelfModel.Sample) → q2 (q7.run (q14.run (q21.run (q25.run i))))) (q27 : Rep q25.stage q24 q26) => have q28 := (@Transfer.tr_std q25.stage (Type (v + 1)) GermKit.D :);
     have q29 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q14) q21) q25 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q7.run (q14.run (q21.run (q25.run i)))))
     (@Transfer.Prog.models_empty q25.stage) q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ Dyn _ (fun i => GermKit.D) q30 q28 :); have q32 := (Transfer.Prog.models_push _
     (fun ρ => ρ.1.2 → ρ.2) (Arr.{u, v + 1} I Dyn.{v}) _ x' _ (fun i => q8 (q14.run (q21.run (q25.run i)))) q31 (Rep.reidx (Rep.reidx (Rep.reidx q9 q14) q21) q25) :); have q33 := (Transfer.Prog.models_push _ (fun ρ =>
     ρ.1.1.2) I _ q24 _ q26 q32 q27 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I Dyn x' q24) _ q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr.{u, v + 1} I Dyn.{v}) _ y' _ (fun i => q15
     (q21.run (q25.run i))) q31 (@Rep.reidx _ _ _ y' _ (@Rep.reidx _ _ _ y' q15 q16 q21) q25) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q24 _ q26 q35 q27 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _
     (@ieval._proof_1 I Dyn y' q24) _ q36 :); have q38 := (Transfer.tr_eq _ _ (ieval x' q24) (ieval y' q24) _ _ q34 q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i =>
     Prop) q30 (@Transfer.tr_std q25.stage Type Prop) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed Prop)) _ q20 _ (fun i => q22 (q25.run i)) q39 (Rep.reidx q23 q25) :);
     have q41 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q24 _ q26 q40 q27 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed Prop) q20 q24) _ q41 :); (Transfer.tr_eq _ _ _ (ieval q20 q24) _ _
     (Transfer.rep_truthData _ _ q38) q42 :) :); (Transfer.tr_all _ _ (fun i => truthData (ieval x' i = ieval y' i) = ieval q20 i) (fun i i_1 => (q8 (q14.run (q21.run i)) i_1 = q15 (q21.run i) i_1) = q22 i i_1) (Rep.reidx (Rep.reidx
     (Rep.reidx q3 q7) q14) q21) q44 :) :); have q47 := (@Transfer.tr_ex q14.stage (Arr I (fixed Prop)) (fun i => q2 (q7.run (q14.run i)) → Prop) (fun g => ∀ (i : Obj.El I), truthData (ieval x' i = ieval y' i) = ieval g i) (fun i g =>
     ∀ (i_1 : q2 (q7.run (q14.run i))), (q8 (q14.run i) i_1 = q15 i i_1) = g i_1) q19 q46 :); have q50 := (fun (q48 : ShelfModel.Sample) => @AutoInt.solve (q2 (q7.run (q14.run q48))) Prop (fun i => q8 (q14.run q48) i = q15 q48 i) :);
     (Transfer.doneBase q14.stage _ (Transfer.finish _ _ q47 q50) :) :); (Transfer.discharge _ _ (Arr.{u, v + 1} I Dyn.{v}) _ _ q13 q52 :) :); (Transfer.discharge _ _ (Arr.{u, v + 1} I Dyn.{v}) _ _ q6 q54 :) :);
     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q56 :)
   exact AutoInt.of_pred (AutoInt.of_spec (Transfer.doneClose _ _ q58)))

end Boxed

namespace IsPredicate

variable {p q : I → Prop}

theorem unary (hp : IsPredicate p) (f : Prop → Prop) :
    IsPredicate (fun i => f (p i)) :=
  have := hp.petit
  have := legal_truth_unary f
  (show Petit _ by (set_option backward.isDefEq.respectTransparency false in
                    rename_i qi1
                    have q5 := fun (q1 : Obj.El I) (q2 : Obj.El I) (q3 : p q1 ≍ p q2) => @Eq.ndrec _ (p q1) (fun a' => f (p q1) ≍ f a') (@HEq.refl Prop (f (p q1))) (p q2) (eq_of_heq q3)
                    have q6 := RichMeta.Knot.plug (OnKernel.all q5) (Petit.knotted qi1)
                    have q15 := fun (q7 : Probe) => have q13 := (fun (q8 : Probe) (q9 : Obj.El (Arr q8.obj q7.obj)) (q10 : Obj.El q8.obj → Obj.El I) (q11 : Plot q10) => Plot.app (this q8) (Plot.app (Petit.legal qi1 q8) q11) :);
                      (@plot_fun q7 (fun i => Obj.El I) (fun i x => Prop) (internalSpace Dyn) (internalSpace (fixed Prop)) (fun i => instLawElInternalSpaceDyn I) (fun i x => instLawPropInternalSpaceFixed) (fun i i_1 => f (p i_1)) q13 :)
                    exact Petit.of_knotted q6 q15)).predicate

theorem binary (hp : IsPredicate p) (hq : IsPredicate q) (f : Prop → Prop → Prop) :
    IsPredicate (fun i => f (p i) (q i)) :=
  have := hp.petit
  have := hq.petit
  have := legal_truth_binary f
  (show Petit _ by (set_option backward.isDefEq.respectTransparency false in
                    rename_i qqi1 qqi2
                    have qq11 := fun (qq1 : Obj.El I) (qq2 : Obj.El I) (qq3 : p qq1 ≍ p qq2) (qq4 : q qq1 ≍ q qq2) => have qq9 := (fun (qq5 : Prop) (qq6 : Prop) (qq7 : qq5 = qq6) => @Eq.ndrec _ qq5 (fun a' => f (p qq1) qq5 ≍ f (p qq1) a')
                      (@HEq.refl Prop (f (p qq1) qq5)) qq6 qq7 :); (@Eq.ndrec Prop (p qq1) (fun a' => ∀ (a a'_1 : Prop), a = a'_1 → f (p qq1) a ≍ f a' a'_1) qq9 (p qq2) (eq_of_heq qq3) (q qq1) (q qq2) (eq_of_heq qq4) :)
                    have qq12 := RichMeta.Knot.plug (OnKernel.all qq11) (Petit.knotted qqi1)
                    have qq22 := fun (qq13 : Probe) => have qq20 := (fun (qq14 : Probe) (qq15 : Obj.El (Arr qq14.obj qq13.obj)) (qq16 : Obj.El qq14.obj → Obj.El I) (qq17 : Plot qq16) => have qq18 := (Plot.app (this qq14) (Plot.app
                      (Petit.legal qqi1 qq14) qq17) :); (Plot.app qq18 (Plot.app (Petit.legal qqi2 qq14) qq17) :) :);
                      (@plot_fun qq13 (fun i => Obj.El I) (fun i x => Prop) (internalSpace Dyn) (internalSpace (fixed Prop)) (fun i => instLawElInternalSpaceDyn I) (fun i x => instLawPropInternalSpaceFixed) (fun i i_1 => f (p i_1)
                         (q i_1)) qq20 :)
                    exact Petit.of_knotted (RichMeta.Knot.plug qq12 (Petit.knotted qqi2)) qq22)).predicate

theorem neg (hp : IsPredicate p) : IsPredicate (fun i => ¬ p i) := hp.unary _

theorem and (hp : IsPredicate p) (hq : IsPredicate q) :
    IsPredicate (fun i => p i ∧ q i) := hp.binary hq _

theorem or (hp : IsPredicate p) (hq : IsPredicate q) :
    IsPredicate (fun i => p i ∨ q i) := hp.binary hq _

theorem iff (hp : IsPredicate p) (hq : IsPredicate q) :
    IsPredicate (fun i => p i ↔ q i) := hp.binary hq _

theorem imp (hp : IsPredicate p) (hq : IsPredicate q) :
    IsPredicate (fun i => p i → q i) := hp.binary hq (fun a b => a → b)

variable {p : ∀ i, D i → Prop}

theorem exists_ (hD : IsInternal D)
    (h : ∀ (J : Obj.{max u v}) (r : J → I), IsInternal r →
      ∀ k : ∀ j, D (r j), Boxed k → IsPredicate (fun j => p (r j) (k j))) :
    IsPredicate (fun i => ∃ k, p i k) := by
  obtain ⟨D,rfl⟩ := hD
  let hD := isInternal_arr D
  obtain ⟨q,e⟩ := h _ _ hD.index_internal _ hD.boxed_slot
  have eq : p = fun i k => hD.pair i k ∈ q :=
    funext fun i => funext fun k =>
      (hD.apply_pair p i k).symm.trans (propext (e _))
  rw [eq]
  (set_option backward.isDefEq.respectTransparency false in
   let qq5 := GermKit.U.standard (Type v)
   let qq11 := Arr I qq5
   let qq26 := Arr I (fixed (Type v))
   let qq27 := opack fun i => ieval D i
   let qq30 := Extend fun i => ieval D i
   let qq32 := fixed Prop
   have qq39 := fun (qq38 : Obj.El I) => id (IsInternal.pair._proof_1 hD qq38)
   have qq161 := fun (qq1 : ShelfModel.Stage) => have qq159 := (fun (qq2 : ShelfModel.Sample → Type u) (qq3 : Rep qq1 I qq2) => have qq4 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ qq2
     (@Transfer.Prog.models_empty qq1) qq3 :); have qq6 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ qq5 _ (fun i => Type v) qq4 (@Transfer.tr_std qq1 (Type (v + 1)) (Type v)) :);
     have qq7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq6 :); have qq158 := (fun (qq8 : Reidx qq1) (qq9 : (i : ShelfModel.Sample) → qq2 (qq8.run i) → Type v) (qq10 : Rep qq8.stage D qq9) =>
     have qq12 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => qq2 (qq8.run i)) (@Transfer.Prog.models_empty qq8.stage) (Rep.reidx qq3 qq8) :); have qq13 := (@Transfer.tr_std qq8.stage (Type
     (v + 1)) (Type v) :); have qq24 := (fun (qq14 : Obj.El I) (qq15 : Reidx qq8.stage) (qq16 : (i : ShelfModel.Sample) → qq2 (qq8.run (qq15.run i))) (qq17 : Rep qq15.stage qq14 qq16) => have qq18 := (Transfer.Prog.models_push _ (fun ρ =>
     Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => qq2 (qq8.run (qq15.run i))) (@Transfer.Prog.models_empty qq15.stage) (Rep.reidx (Rep.reidx qq3 qq8) qq15) :); have qq19 := (@Transfer.tr_std qq15.stage (Type (v + 1)) (Type v) :);
     have qq20 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ qq5 _ (fun i => Type v) qq18 qq19 :); have qq21 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) qq11 _ D _ (fun i => qq9
     (qq15.run i)) qq20 (Rep.reidx qq10 qq15) :); have qq22 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ qq14 _ qq16 qq21 qq17 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I qq5 D qq14) _ qq22 :) :);
     have qq25 := (opack_rep _ _ (fun i => ieval D i) _ _ _ (Rep.reidx qq3 qq8) qq13 qq24 :); have qq28 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) qq26 _ qq27 _ (fun i i_1 => qq9 i i_1) qq12 qq25 :);
     have qq29 := (Transfer.Prog.rep_readType _ (fun ρ => Sigma ρ.2) _ _ qq28 :); have qq31 := (Transfer.Prog.models_push _ (fun ρ => Type (max u v)) (GermKit.U.standard (Type (max u v))) _ qq30 _ (fun i => (i_1 : qq2
     (qq8.run i)) × qq9 i i_1) (@Transfer.Prog.models_empty qq8.stage) qq29 :); have qq33 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq32 _ (fun i => Prop) qq31 (@Transfer.tr_std qq8.stage Type Prop) :);
     have qq34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq33 :); have qq156 := (fun (qq35 : Reidx qq8.stage) (qq36 : (i : ShelfModel.Sample) → (i_1 : qq2 (qq8.run (qq35.run i))) × qq9 (qq35.run i) i_1 → Prop)
     (qq37 : Rep qq35.stage q qq36) => have qq69 := (fun (qq40 : Obj.El I) (qq41 : Reidx qq35.stage) (qq42 : (i : ShelfModel.Sample) → qq2 (qq8.run (qq35.run (qq41.run i)))) (qq43 : Rep qq41.stage qq40 qq42) => have qq44 := (Rep.reidx
     (Rep.reidx (Rep.reidx qq3 qq8) qq35) qq41 :); have qq45 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => qq2 (qq8.run (qq35.run (qq41.run i))))
     (@Transfer.Prog.models_empty qq41.stage) qq44 :); have qq46 := (@Transfer.tr_std qq41.stage (Type (v + 1)) (Type v) :); have qq47 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ qq5 _
     (fun i => Type v) qq45 qq46 :); have qq48 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) qq11 _ D _ (fun i => qq9 (qq35.run (qq41.run i))) qq47 (Rep.reidx (Rep.reidx qq10 qq35) qq41) :);
     have qq49 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ qq40 _ qq42 qq48 qq43 :); have qq50 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I qq5 D qq40) _ qq49 :); have qq62 := (fun (qq51 : Obj.El I)
     (qq52 : Reidx qq41.stage) (qq53 : (i : ShelfModel.Sample) → qq2 (qq8.run (qq35.run (qq41.run (qq52.run i))))) (qq54 : Rep qq52.stage qq51 qq53) => have qq55 := (@Transfer.tr_std qq52.stage (Type (v + 1)) (Type v) :);
     have qq56 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => qq2 (qq8.run (qq35.run (qq41.run (qq52.run i))))) (@Transfer.Prog.models_empty qq52.stage) (Rep.reidx qq44 qq52) :);
     have qq57 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ qq5 _ (fun i => Type v) qq56 qq55 :); have qq58 := (Rep.reidx (Rep.reidx (Rep.reidx qq10 qq35) qq41) qq52 :);
     have qq59 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) qq11 _ D _ (fun i => qq9 (qq35.run (qq41.run (qq52.run i)))) qq57 qq58 :); have qq60 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ qq51 _ qq53 qq59 qq54 :);
     (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I qq5 D qq51) _ qq60 :) :); have qq63 := (opack_rep _ _ (fun i => ieval D i) _ _ (fun i i_1 => qq9 (qq35.run (qq41.run i)) i_1) qq44 qq46 qq62 :);
     have qq64 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ (fixed (Type v)) _ (fun i => Type v) qq45 qq46 :); have qq65 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) qq26 _ qq27 _
     (fun i i_1 => qq9 (qq35.run (qq41.run i)) i_1) qq64 qq63 :); have qq66 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ qq40 _ qq42 qq65 qq43 :); have qq67 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed
     (Type v)) qq27 qq40) _ qq66 :); (Transfer.tr_eq _ _ (ieval D qq40) (ieval qq27 qq40) _ _ qq50 qq67 :) :); have qq70 := (Transfer.tr_all _ _ (fun i => ieval D i = ieval qq27 i) (fun i i_1 => qq9 (qq35.run i) i_1 = qq9 (qq35.run i) i_1)
     (Rep.reidx (Rep.reidx qq3 qq8) qq35) qq69 :); have qq155 := (fun (qq71 : Reidx qq35.stage) (qq72 : ∀ (i : ShelfModel.Sample) (i_1 : qq2 (qq8.run (qq35.run (qq71.run i)))), qq9 (qq35.run (qq71.run i)) i_1 = qq9 (qq35.run
     (qq71.run i)) i_1) => have qq73 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq8) qq35) qq71 :); have qq74 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => qq2 (qq8.run (qq35.run
     (qq71.run i)))) (@Transfer.Prog.models_empty qq71.stage) qq73 :); have qq75 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq32 _ (fun i => Prop) qq74 (@Transfer.tr_std qq71.stage Type Prop) :);
     have qq76 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq75 :); have qq149 := (fun (qq77 : Obj.El (Arr I qq32)) (qq78 : Reidx qq71.stage) (qq79 : (i : ShelfModel.Sample) → qq2 (qq8.run (qq35.run (qq71.run
     (qq78.run i)))) → Prop) (qq80 : Rep qq78.stage qq77 qq79) => have qq147 := (fun (qq81 : Obj.El I) (qq82 : Reidx qq78.stage) (qq83 : (i : ShelfModel.Sample) → qq2 (qq8.run (qq35.run (qq71.run (qq78.run (qq82.run i))))))
     (qq84 : Rep qq82.stage qq81 qq83) => have qq85 := (@Transfer.tr_std qq82.stage (Type (v + 1)) (Type v) :); have qq86 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => qq2 (qq8.run (qq35.run
     (qq71.run (qq78.run (qq82.run i)))))) (@Transfer.Prog.models_empty qq82.stage) (@Rep.reidx _ _ _ I _ (Rep.reidx qq73 qq78) qq82) :); have qq87 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type
     (v + 1))) _ qq5 _ (fun i => Type v) qq86 qq85 :); have qq88 := (Rep.reidx (@Rep.reidx _ qq11 _ D _ (@Rep.reidx _ qq11 _ D _ (Rep.reidx qq10 qq35) qq71) qq78) qq82 :); have qq89 := (Transfer.Prog.models_push _ (fun ρ =>
     ρ.1.2 → ρ.2) qq11 _ D _ (fun i => qq9 (qq35.run (qq71.run (qq78.run (qq82.run i))))) qq87 qq88 :); have qq90 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ qq81 _ qq83 qq89 qq84 :);
     have qq91 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I qq5 D qq81) _ qq90 :); let qq93 := (ieval D qq81 :); let qq118 := (ieval qq27 qq81 :); have qq119 := (IsInternal.pair._proof_1 hD qq81 :); have qq140 := (fun
     (qq92 : Obj.El qq93) (qq94 : Reidx qq82.stage) (qq95 : (i : ShelfModel.Sample) → qq9 (qq35.run (qq71.run (qq78.run (qq82.run (qq94.run i))))) (qq83 (qq94.run i))) (qq96 : Rep qq94.stage qq92 qq95) =>
     have qq97 := (@ieval._proof_1 qq30 qq32 q (IsInternal.pair hD qq81 qq92) :); have qq98 := (@Transfer.tr_std qq94.stage (Type (v + 1)) (Type v) :); have qq109 := (fun (qq99 : Obj.El I) (qq100 : Reidx qq94.stage)
     (qq101 : (i : ShelfModel.Sample) → qq2 (qq8.run (qq35.run (qq71.run (qq78.run (qq82.run (qq94.run (qq100.run i)))))))) (qq102 : Rep qq100.stage qq99 qq101) => have qq103 := (Transfer.Prog.models_push _ (fun ρ => Type u)
     (GermKit.U.standard (Type u)) _ I _ (fun i => qq2 (qq8.run (qq35.run (qq71.run (qq78.run (qq82.run (qq94.run (qq100.run i)))))))) (@Transfer.Prog.models_empty qq100.stage) (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _
     (@Rep.reidx _ _ _ I _ (Rep.reidx qq73 qq78) qq82) qq94) qq100) :); have qq104 := (@Transfer.tr_std qq100.stage (Type (v + 1)) (Type v) :); have qq105 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type
     (v + 1))) _ qq5 _ (fun i => Type v) qq103 qq104 :); have qq106 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) qq11 _ D _ (fun i => qq9 (qq35.run (qq71.run (qq78.run (qq82.run (qq94.run (qq100.run i))))))) qq105
     (@Rep.reidx _ qq11 _ D _ (@Rep.reidx _ qq11 _ D _ qq88 qq94) qq100) :); have qq107 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ qq99 _ qq101 qq106 qq102 :); (Transfer.Prog.rep_read _ _ _ _ _
     (@ieval._proof_1 I qq5 D qq99) _ qq107 :) :); have qq110 := (opack_rep _ _ (fun i => ieval D i) _ _ (fun i i_1 => qq9 (qq35.run (qq71.run (qq78.run (qq82.run (qq94.run i))))) i_1) (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _
     (Rep.reidx qq73 qq78) qq82) qq94) qq98 qq109 :); have qq111 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => qq2 (qq8.run (qq35.run (qq71.run (qq78.run (qq82.run (qq94.run i)))))))
     (@Transfer.Prog.models_empty qq94.stage) (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ (Rep.reidx qq73 qq78) qq82) qq94) :); have qq112 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) qq26 _ qq27 _ (fun i i_1 => qq9 (qq35.run
     (qq71.run (qq78.run (qq82.run (qq94.run i))))) i_1) qq111 qq110 :); have qq113 := (Transfer.Prog.rep_readType _ (fun ρ => Sigma ρ.2) _ _ qq112 :); have qq114 := (Transfer.Prog.models_push _ (fun ρ => Type (max u v)) (GermKit.U.standard
     (Type (max u v))) _ qq30 _ (fun i => (i_1 : qq2 (qq8.run (qq35.run (qq71.run (qq78.run (qq82.run (qq94.run i))))))) × qq9 (qq35.run (qq71.run (qq78.run (qq82.run (qq94.run i))))) i_1) (@Transfer.Prog.models_empty qq94.stage) qq113 :);
     have qq115 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq32 _ (fun i => Prop) qq114 (@Transfer.tr_std qq94.stage Type Prop) :); have qq116 := (Rep.reidx (@Rep.reidx _ _ _ q _ (@Rep.reidx _ _ _ q _
     (@Rep.reidx _ _ _ q qq36 qq37 qq71) qq78) qq82) qq94 :); have qq117 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr qq30 qq32) _ q _ (fun i => qq36 (qq71.run (qq78.run (qq82.run (qq94.run i))))) qq115 qq116 :);
     let qq120 := (itransport qq93 qq118 qq119 qq92 :); have qq123 := (fun (qq121 : ShelfModel.Sample) => qq72 (qq78.run (qq82.run (qq94.run qq121))) (qq83 (qq94.run qq121)) :); have qq124 := (Transfer.Prog.models_push _ (fun ρ => Type
     (v + 1)) (GermKit.U.standard (Type (v + 1))) _ qq5 _ (fun i => Type v) qq111 qq98 :); have qq125 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) qq11 _ D _ (fun i => qq9 (qq35.run (qq71.run (qq78.run (qq82.run
     (qq94.run i)))))) qq124 (Rep.reidx qq88 qq94) :); have qq126 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ qq81 _ (fun i => qq83 (qq94.run i)) qq125 (Rep.reidx qq84 qq94) :); have qq127 := (Transfer.Prog.rep_read _ _ _ _ _
     (@ieval._proof_1 I qq5 D qq81) _ qq126 :); have qq128 := (Transfer.Prog.models_push _ (fun ρ => Type v) qq5 _ qq93 _ (fun i => qq9 (qq35.run (qq71.run (qq78.run (qq82.run (qq94.run i))))) (qq83 (qq94.run i)))
     (@Transfer.Prog.models_empty qq94.stage) qq127 :); have qq129 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed (Type v)) qq27 qq81) _ (@Transfer.Prog.models_push _ _ _ I _ qq81 _ _
     (@Transfer.Prog.models_push _ _ _ qq26 _ qq27 _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ qq111 qq98) qq110) (Rep.reidx qq84 qq94)) :); have qq130 := (Transfer.Prog.models_push _ (fun ρ => Type v) qq5 _ qq118 _ (fun i => qq9
     (qq35.run (qq71.run (qq78.run (qq82.run (qq94.run i))))) (qq83 (qq94.run i))) qq128 qq129 :); have qq131 := (@Transfer.Prog.models_assumeProof qq94.stage ((_ : (_ : PUnit.{1}) × Type v) × Type v) (fun ρ => ρ.1.2 = ρ.2) (qq93 = qq118)
     (Transfer.Prog.push ((_ : PUnit.{1}) × Type v) (fun ρ => Type v) qq5 (Transfer.Prog.push PUnit.{1} (fun ρ => Type v) qq5 Transfer.Prog.empty qq93) qq118) qq119 (fun i => ⟨⟨PUnit.unit, qq9 (qq35.run (qq71.run (qq78.run (qq82.run
     (qq94.run i))))) (qq83 (qq94.run i))⟩, qq9 (qq35.run (qq71.run (qq78.run (qq82.run (qq94.run i))))) (qq83 (qq94.run i))⟩) qq123 qq130 :); have qq132 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) qq93 _ qq92 _ qq95 qq131 qq96 :);
     have qq133 := (Transfer.Prog.rep_read _ _ _ _ _ (itransport._proof_2 _ _ qq119 qq92) _ qq132 :); have qq134 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ qq81 _ (fun i => qq83 (qq94.run i)) qq112 (Rep.reidx qq84 qq94) :);
     have qq135 := (@Transfer.Prog.models_push qq94.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) × ρ.1.2) (fun ρ => ρ.1.2 ρ.2) qq118 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) (fun ρ => ρ.1.2) I
     (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => ρ.2 → Type v) qq26 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) qq27) qq81) qq120 (fun i => ⟨⟨⟨PUnit.unit, qq2 (qq8.run
     (qq35.run (qq71.run (qq78.run (qq82.run (qq94.run i))))))⟩, fun i_1 => qq9 (qq35.run (qq71.run (qq78.run (qq82.run (qq94.run i))))) i_1⟩, qq83 (qq94.run i)⟩) (fun i => cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, qq9 (qq35.run (qq71.run
     (qq78.run (qq82.run (qq94.run i))))) (qq83 (qq94.run i))⟩, qq9 (qq35.run (qq71.run (qq78.run (qq82.run (qq94.run i))))) (qq83 (qq94.run i))⟩, qq72 (qq78.run (qq82.run (qq94.run i))) (qq83 (qq94.run i))⟩, qq95 i⟩)
     (qq95 i)) qq134 qq133 :); have qq136 := (Transfer.Prog.rep_read _ _ _ _ _ (@ISigma.mk._proof_1 I qq27 qq81 qq120) _ qq135 :); have qq137 := (@Transfer.Prog.models_push qq94.stage ((ρ : (_ : (_ : PUnit.{1}) × Type
     (max u v)) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) qq30 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type (max u v)) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr qq30 qq32) (Transfer.Prog.push ((_ : PUnit.{1}) × Type (max u v)) (fun ρ =>
     Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type (max u v)) (GermKit.U.standard (Type (max u v))) Transfer.Prog.empty qq30) qq32) q) (IsInternal.pair hD qq81 qq92) (fun i => ⟨⟨⟨PUnit.unit, (i_1 : qq2
     (qq8.run (qq35.run (qq71.run (qq78.run (qq82.run (qq94.run i))))))) × qq9 (qq35.run (qq71.run (qq78.run (qq82.run (qq94.run i))))) i_1⟩, Prop⟩, qq36 (qq71.run (qq78.run (qq82.run (qq94.run i))))⟩) (fun i => ⟨qq83 (qq94.run i), cast
     (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, qq9 (qq35.run (qq71.run (qq78.run (qq82.run (qq94.run i))))) (qq83 (qq94.run i))⟩, qq9 (qq35.run (qq71.run (qq78.run (qq82.run (qq94.run i))))) (qq83 (qq94.run i))⟩, qq72 (qq78.run (qq82.run
     (qq94.run i))) (qq83 (qq94.run i))⟩, qq95 i⟩) (qq95 i)⟩) qq117 qq136 :); have qq138 := (Transfer.Prog.models_push _ (fun ρ => Prop) qq32 _ (ieval q (IsInternal.pair hD qq81 qq92)) _ (fun i => qq36 (qq71.run (qq78.run (qq82.run
     (qq94.run i)))) ⟨qq83 (qq94.run i), cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, qq9 (qq35.run (qq71.run (qq78.run (qq82.run (qq94.run i))))) (qq83 (qq94.run i))⟩, qq9 (qq35.run (qq71.run (qq78.run (qq82.run (qq94.run i))))) (qq83
     (qq94.run i))⟩, qq72 (qq78.run (qq82.run (qq94.run i))) (qq83 (qq94.run i))⟩, qq95 i⟩) (qq95 i)⟩) (@Transfer.Prog.models_empty qq94.stage) (Transfer.Prog.rep_read _ _ _ _ _ qq97 _ qq137) :); (Transfer.Prog.tr_readProp _ (fun ρ =>
     ρ.2) _ _ qq138 :) :); have qq141 := (@Transfer.tr_ex qq82.stage qq93 (fun i => qq9 (qq35.run (qq71.run (qq78.run (qq82.run i)))) (qq83 i)) (fun k => IsInternal.pair hD qq81 k ∈ q) (fun i k => qq36 (qq71.run (qq78.run (qq82.run i)))
     ⟨qq83 i, cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, qq9 (qq35.run (qq71.run (qq78.run (qq82.run i)))) (qq83 i)⟩, qq9 (qq35.run (qq71.run (qq78.run (qq82.run i)))) (qq83 i)⟩, qq72 (qq78.run (qq82.run i)) (qq83 i)⟩, k⟩) k⟩) qq91 qq140 :);
     have qq142 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq32 _ (fun i => Prop) qq86 (@Transfer.tr_std qq82.stage Type Prop) :); have qq143 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2)
     (Arr I qq32) _ qq77 _ (fun i => qq79 (qq82.run i)) qq142 (Rep.reidx qq80 qq82) :); have qq144 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ qq81 _ qq83 qq143 qq84 :); have qq145 := (Transfer.Prog.rep_read _ _ _ _ _
     (@ieval._proof_1 I qq32 qq77 qq81) _ qq144 :); (Transfer.tr_eq _ _ _ (ieval qq77 qq81) _ _ (Transfer.rep_truthData _ _ qq141) qq145 :) :); (@Transfer.tr_all qq78.stage I (fun i => qq2 (qq8.run (qq35.run (qq71.run (qq78.run i)))))
     (fun i => truthData (∃ k, IsInternal.pair hD i k ∈ q) = ieval qq77 i) (fun i i_1 => (∃ k, qq36 (qq71.run (qq78.run i)) ⟨i_1, cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, qq9 (qq35.run (qq71.run (qq78.run i))) i_1⟩, qq9 (qq35.run (qq71.run
     (qq78.run i))) i_1⟩, qq72 (qq78.run i) i_1⟩, k⟩) k⟩) = qq79 i i_1) (Rep.reidx qq73 qq78) qq147 :) :); have qq150 := (@Transfer.tr_ex qq71.stage (Arr I qq32) (fun i => qq2 (qq8.run (qq35.run (qq71.run i))) → Prop) (fun g =>
     ∀ (i : Obj.El I), truthData (∃ k, IsInternal.pair hD i k ∈ q) = ieval g i) (fun i g => ∀ (i_1 : qq2 (qq8.run (qq35.run (qq71.run i)))), (∃ k, qq36 (qq71.run i) ⟨i_1, cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, qq9 (qq35.run
     (qq71.run i)) i_1⟩, qq9 (qq35.run (qq71.run i)) i_1⟩, qq72 i i_1⟩, k⟩) k⟩) = g i_1) qq76 qq149 :); have qq153 := (fun (qq151 : ShelfModel.Sample) => @AutoInt.solve (qq2 (qq8.run (qq35.run (qq71.run qq151)))) Prop (fun i => ∃ k, qq36
     (qq71.run qq151) ⟨i, cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, qq9 (qq35.run (qq71.run qq151)) i⟩, qq9 (qq35.run (qq71.run qq151)) i⟩, qq72 qq151 i⟩, k⟩) k⟩) :); (Transfer.doneBase qq71.stage _ (Transfer.finish _ _ qq150 qq153) :) :);
     (Transfer.dischargeProof _ _ _ qq39 _ qq70 qq155 :) :); (Transfer.discharge _ _ (IPred qq30) _ _ qq34 qq156 :) :); (Transfer.discharge _ _ qq11 _ _ qq7 qq158 :) :);
     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type (u + 1)) (Type u)) qq159 :)
   exact AutoInt.of_pred (AutoInt.of_spec (Transfer.doneClose _ _ qq161)))

theorem forall_ (hD : IsInternal D)
    (h : ∀ (J : Obj.{max u v}) (r : J → I), IsInternal r →
      ∀ k : ∀ j, D (r j), Boxed k → IsPredicate (fun j => p (r j) (k j))) :
    IsPredicate (fun i => ∀ k, p i k) := by
  simpa using (exists_ (p := fun i k => ¬p i k) hD
    (fun _ _ hr _ hk => (h _ _ hr _ hk).neg)).neg

end IsPredicate
