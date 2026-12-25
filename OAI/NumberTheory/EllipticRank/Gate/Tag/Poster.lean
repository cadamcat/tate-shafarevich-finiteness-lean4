-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Gate.Tag.Seal
public import OAI.NumberTheory.EllipticRank.Gate.Song.Response

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical

open Theater Frame
variable {t : Theater} {r : Shard}

open OAI.NumberTheory.RankCircuits.Spectrum

open Housing
namespace Theater

variable {F : t.Frame r}

abbrev slotPlay (s) (x : F.Duet) :=
  (x.fst.map (t.slotMul r s)).pair (x.snd.map (t.slotMul r s))

abbrev playPair (b : F.Band) (a) (x : F.Duet) :=
  (b.play a x.fst).pair (b.play a x.snd)

lemma slotBlock {s} (hs : Scalar t.stock s) (x : F.Duet) (i z) :
    t.block i z ∘ (slotPlay s x).sig =
      ∑ᶠ u, s z u • (t.block i u ∘ x.sig) := by
  let := Fintype.ofFinite t.stock.slot
  funext v a
  rw [finsum_eq_sum_of_fintype,Finset.sum_apply,Finset.sum_apply,← finsum_eq_sum_of_fintype]
  cases a with
  | inl k => exact t.slotMul_coord r hs (x.fst.sig v i) z k
  | inr k => exact t.slotMul_coord r hs (x.snd.sig v i) z k

lemma playBlock (b : F.Band) (a) (x : F.Duet) (i z) :
    t.block i z ∘ (playPair b a x).sig =
      ∑ᶠ v : t.stock.Y × t.stock.slot, a z v.2 v.1 •
        Item.blot (t.area i z) (t.block i v.2 ∘ x.sig) (t.mic b.mic i v.1) := by
  let := Fintype.ofFinite t.stock.slot
  let := Fintype.ofFinite t.stock.Y
  rw [FSum.prod]
  funext v j
  rcases j with k|k
  · change t.ear _ (i,z,k) (t.wave b.mic a x.fst.sig) v = _
    rw [wave_note]
    simp only [finsum_eq_sum_of_fintype, Finset.sum_apply]; rfl
  · change t.ear _ (i,z,k) (t.wave b.mic a x.snd.sig) v = _
    rw [wave_note]
    simp only [finsum_eq_sum_of_fintype, Finset.sum_apply]; rfl

variable {A : t.Item} {x : F.Duet} [PrismAPI]

set_option maxHeartbeats 4000000 in
lemma poster_slot (h : Seal A x) {s} (hs : Scalar t.stock s) :
    Poster A (slotPlay s x) := by
  intro i z
  rw [slotBlock hs]
  have c : (Nat.card t.stock.slot : ℝ) ≤ t.eps⁻¹ := by (set_option backward.isDefEq.respectTransparency false in
                                                        let q2 := t.toEnv
                                                        let q3 : ℝ := Nat.cast (Nat.card t.stock.slot)
                                                        let q4 := q2.eps
                                                        let q5 := q4⁻¹
                                                        let q7 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                        let q8 := q2.M
                                                        let q9 := Cash.Proof.pre q8 10000 Cash.Proof.eps
                                                        let q10 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
                                                        let q11 := Cash.Proof.pre (Cash.L.Lg q10) 1 Cash.Proof.eps
                                                        let q12 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
                                                        let q13 := Cash.Proof.pre (Real.log q5) 1 Cash.Proof.eps
                                                        let q14 := Cash.Proof.leaf ⟨0, 1, 0⟩ q13
                                                        let q17 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q8 5000 Cash.Proof.eps)
                                                        let q19 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q8 2500 Cash.Proof.eps)
                                                        let q21 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q8 1250 Cash.Proof.eps)
                                                        let q23 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q8 625 Cash.Proof.eps)
                                                        let q25 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q8 624 Cash.Proof.eps)
                                                        let q27 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q8 312 Cash.Proof.eps)
                                                        let q29 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q8 156 Cash.Proof.eps)
                                                        let q31 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q8 78 Cash.Proof.eps)
                                                        let q33 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q8 39 Cash.Proof.eps)
                                                        let q35 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q8 38 Cash.Proof.eps)
                                                        let q37 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q8 19 Cash.Proof.eps)
                                                        let q39 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q8 18 Cash.Proof.eps)
                                                        let q41 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q8 9 Cash.Proof.eps)
                                                        let q43 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q8 8 Cash.Proof.eps)
                                                        let q45 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q8 4 Cash.Proof.eps)
                                                        let q47 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q8 2 Cash.Proof.eps)
                                                        let q49 := Cash.Proof.pre q8 1 Cash.Proof.eps
                                                        let q50 := Cash.Proof.leaf ⟨1, 0, 0⟩ q49
                                                        let q52 := Cash.Proof.pre q3 1 Cash.Proof.eps
                                                        let q53 := Cash.Proof.leaf ⟨1, 0, 0⟩ q52
                                                        let q55 := Cash.Proof.pre q5 1 Cash.Proof.eps
                                                        have q56 := And.right (And.right (@Cash.Rules.inv_rule ℝ q7 q4))
                                                        let q62 := Cash.Proof.pre q4 1 Cash.Proof.eps
                                                        have q63 := @Cash.Proof.cLeaf ℝ q7 q62 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q64 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q4) q63
                                                        have q65 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ q62)
                                                        have q66 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q7) q64 q65
                                                        have q68 := And.right (And.right (And.right (Dial.geo t.toDial)))
                                                        have q69 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q4 _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q4) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q7)
                                                          (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (And.right (And.right (And.right q68)))
                                                        have q71 := fun (q61 : q4 ≤ 0) => have q67 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q66 q61 :); have q70 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q67) (Cash.L.negD _ _ 1 q63
                                                          (Cash.L.packD _ _ q69)) :); (Cash.L.botD _ q70 :)
                                                        have q72 := fun (q54 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q55) 6) => have q60 := (fun (q57 : 0 < q4⁻¹) => have q58 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _
                                                          (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.invOther ℝ _ q4 q4 _ _ (@Cash.Proof.normAtom ℝ _ q4) (@Cash.Proof.normAtom ℝ _ q4) (@Cash.Proof.normAtom ℝ _ q5))
                                                          (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q57 :); have q59 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q58) q54 :);
                                                          (Cash.L.botD _ q59 :) :); (Or.elim (And.left q56) q60 q71 :)
                                                        have q73 := @Cash.Proof.cLeaf ℝ q7 q55 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q74 := @Cash.Proof.normNeg ℝ _ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q55) (Cash.Proof.leaf ⟨0, 1, 0⟩ q55) (@Cash.Proof.normAtom ℝ q7 q5) q73
                                                        have q75 := @Cash.Proof.aj ℝ q7 q53 (Cash.Proof.leaf ⟨0, 1, 0⟩ q55)
                                                        have q76 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q3) q74 q75
                                                        have q80 := @Cash.Proof.cLeaf ℝ q7 q52 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q81 := @Cash.Proof.normNeg ℝ _ q3 q53 (Cash.Proof.leaf ⟨0, 1, 0⟩ q52) (@Cash.Proof.normAtom ℝ q7 q3) q80
                                                        have q82 := @Cash.Proof.ajs ℝ q7 q50 (Cash.Proof.leaf ⟨0, 1, 0⟩ q52)
                                                        have q83 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q8) q81 q82
                                                        have q84 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q83 (Fits.count_slot (Stage.fits t.toStage))
                                                        have q85 := @Cash.Proof.cLeaf ℝ q7 q52 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q86 := @Cash.Proof.cLeaf ℝ q7 q49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q87 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q52) q50 q53 (Cash.Proof.leaf ⟨0, 1, 0⟩ q49) Cash.Proof.z Cash.Proof.z Cash.Proof.z q85 q86
                                                          (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q88 := @Cash.Proof.cLeaf ℝ q7 q49 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q89 := @Cash.Proof.both ℝ _ q53 (Cash.Proof.leaf ⟨0, 1, 0⟩ q49) (Cash.Proof.leaf ⟨0, 1, 0⟩ q52) q50 Cash.Proof.z Cash.Proof.z Cash.Proof.z q80 q88
                                                          (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q90 := Cash.L.negD _ _ 6 q89 (Cash.L.negD _ _ 5 q87 (Cash.L.packD _ _ q84))
                                                        have q91 := Cash.Proof.left0 _ _ _ _ _ q85 (@Cash.Proof.azl ℝ q7 q50)
                                                        let q92 := Cash.Proof.pre (Cash.L.Lg q53) 1 Cash.Proof.eps
                                                        have q93 := @Cash.Proof.cLeaf ℝ q7 q92 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        let q94 := Cash.Proof.pre (Cash.L.Lg q50) 1 Cash.Proof.eps
                                                        let q95 := Cash.Proof.leaf ⟨1, 0, 0⟩ q94
                                                        have q96 := Cash.Proof.left0 _ _ _ _ _ q93 (@Cash.Proof.azl ℝ q7 q95)
                                                        have q97 := @Cash.Proof.cLeaf ℝ q7 q92 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q98 := @Cash.Proof.cLeaf ℝ q7 q94 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q99 := Cash.Proof.both _ _ _ _ _ _ _ q97 q98 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        let q100 := Cash.Proof.leaf ⟨1, 0, 0⟩ q92
                                                        let q101 := Cash.Proof.leaf ⟨0, 1, 0⟩ q94
                                                        let q102 := Cash.Proof.node q100 q101
                                                        have q139 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q7 q8)
                                                        have q140 := Cash.Proof.preB q8 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                                        have q141 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q140 rfl
                                                        have q142 := Cash.Proof.preB q8 _ _ _ 2 2 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                                        have q143 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q142 rfl
                                                        have q144 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q139 q141) q143
                                                        have q145 := Cash.Proof.preB q8 _ _ _ 4 4 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                                        have q146 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q145 rfl
                                                        have q147 := Cash.Proof.preB q8 _ _ _ 8 1 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                                        have q148 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q147 rfl
                                                        have q149 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q144 q146) (@Cash.Proof.normAtom ℝ q7 q8) q148
                                                        have q150 := Cash.Proof.preB q8 _ _ _ 9 9 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                                        have q151 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q150 rfl
                                                        have q152 := Cash.Proof.preB q8 _ _ _ 18 1 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                                        have q153 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q152 rfl
                                                        have q154 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q149 q151) (@Cash.Proof.normAtom ℝ q7 q8) q153
                                                        have q155 := Cash.Proof.preB q8 _ _ _ 19 19 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                                        have q156 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q155 rfl
                                                        have q157 := Cash.Proof.preB q8 _ _ _ 38 1 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                                        have q158 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q157 rfl
                                                        have q159 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q154 q156) (@Cash.Proof.normAtom ℝ q7 q8) q158
                                                        have q160 := Cash.Proof.preB q8 _ _ _ 39 39 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                                        have q161 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q160 rfl
                                                        have q162 := Cash.Proof.preB q8 _ _ _ 78 78 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                                        have q163 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q162 rfl
                                                        have q164 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q159 q161) q163
                                                        have q165 := Cash.Proof.preB q8 _ _ _ 156 156 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                                        have q166 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q165 rfl
                                                        have q167 := Cash.Proof.preB q8 _ _ _ 312 312 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                                        have q168 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q167 rfl
                                                        have q169 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q164 q166) q168
                                                        have q170 := Cash.Proof.preB q8 _ _ _ 624 1 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                                        have q171 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q170 rfl
                                                        have q172 := Cash.Proof.powSucc _ _ _ _ _ q169 (@Cash.Proof.normAtom ℝ q7 q8) q171
                                                        have q173 := Cash.Proof.preB q8 _ _ _ 625 625 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                                        have q174 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q173 rfl
                                                        have q175 := Cash.Proof.preB q8 _ _ _ 1250 1250 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                                        have q176 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q175 rfl
                                                        have q177 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q172 q174) q176
                                                        have q178 := Cash.Proof.preB q8 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                                        have q179 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q178 rfl
                                                        have q180 := Cash.Proof.preB q8 _ _ _ 5000 5000 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                                        have q181 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q180 rfl
                                                        have q182 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q177 q179) q181
                                                        have q183 := @Cash.Proof.cLeaf ℝ q7 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q184 := @Cash.Proof.normNeg ℝ _ (q8 ^ 10000 :) q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ q9) q182 q183
                                                        have q185 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q5) q184 (@Cash.Proof.ajs ℝ _ _ _)
                                                        have q186 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q185 (And.left (And.right (And.right q68)))
                                                        have q187 := @Cash.Proof.cLeaf ℝ q7 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q188 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q9) (Cash.Proof.leaf ⟨1, 0, 0⟩ q55) q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ q55) Cash.Proof.z Cash.Proof.z Cash.Proof.z q187 q73
                                                          (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q191 := @Cash.Proof.cLeaf ℝ q7 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q192 := @Cash.Proof.cLeaf ℝ q7 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q193 := Cash.Proof.both _ _ _ _ _ _ _ q191 q192 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q195 := @Cash.Proof.hpos ℝ q7 (⟨100000000, 0, 69314718⟩) rfl
                                                        have q196 := @Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                                        have q197 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q198 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                                        have q199 := Cash.L.log2Upper _ _ q196 (Cash.Proof.left1 _ _ _ _ _ q197 q198)
                                                        have q200 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                                        have q201 := @Cash.Proof.epsR ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                        have q202 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q201 rfl
                                                        have q203 := Cash.Proof.mulL _ _ _ _ _ _ q200 q202 (@Cash.Proof.aj ℝ _ _ _)
                                                        have q204 := Cash.L.posScaleD _ _ _ 1 q195 q203 (Cash.L.packD _ _ q199)
                                                        have q205 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                          ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q204
                                                        have q206 := @Cash.Proof.hpos ℝ q7 (⟨17098477781069314511615844, 0, 17856⟩) rfl
                                                        have q207 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨17098477781069314511615844, 0, 17856⟩) (⟨17098477781069314511615844, 0, 17856⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                                        have q208 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨17098477781069314511615844, 0, 17856⟩) (⟨0, 24667888765543887600000000, 17856⟩) q201 rfl
                                                        have q209 := Cash.Proof.mulL _ _ _ _ _ _ q207 q208 (@Cash.Proof.aj ℝ _ _ _)
                                                        let q210 := q2.s
                                                        let q211 := q210⁻¹
                                                        let q212 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q211 3 Cash.Proof.eps)
                                                        let q213 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q211 6 Cash.Proof.eps)
                                                        have q214 := Cash.Proof.preB q211 _ _ _ 3 3 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                                        have q215 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q214 rfl
                                                        let q216 := Cash.Proof.pre (Cash.L.Lg q212) 1 Cash.Proof.eps
                                                        have q217 := @Cash.Proof.aLeaf ℝ q7 q216 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        have q218 := @Cash.Proof.cLeaf ℝ q7 q216 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        let q219 := Cash.Proof.pre (Cash.L.Lg q213) 1 Cash.Proof.eps
                                                        let q220 := Cash.Proof.leaf ⟨1, 0, 0⟩ q219
                                                        have q221 := Cash.Proof.left1 _ _ _ _ _ q218 (@Cash.Proof.azr ℝ q7 q220)
                                                        have q222 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q212) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q213) q215 q217 q221
                                                        have q223 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1279872, 0, 0⟩) (⟨1279872, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q219) (@Eq.refl Bool true)
                                                        have q224 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1279872, 0, 0⟩) (⟨0, 2559744, 0⟩) (@Cash.Proof.epsR ℝ q7 q216) (@Eq.refl Bool true)
                                                        let q225 := Cash.Proof.leaf ⟨1279872, 0, 0⟩ q219
                                                        let q226 := Cash.Proof.leaf ⟨0, 2559744, 0⟩ q216
                                                        have q227 := Cash.Proof.mulL _ _ _ _ _ _ q223 q224 (@Cash.Proof.aj ℝ q7 q225 q226)
                                                        have q228 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q222)) q227
                                                        have q229 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q205 q206 q209) q228 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ q225 q226 _ _ _
                                                          (@Cash.Proof.aj ℝ _ _ q225) (@Cash.Proof.aj ℝ _ _ q226)) (@Cash.Proof.aj ℝ _ _ _))
                                                        let q230 := Cash.Proof.pre (Cash.L.Lg q31) 1 Cash.Proof.eps
                                                        have q231 := @Cash.Proof.aLeaf ℝ q7 q230 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        have q232 := @Cash.Proof.cLeaf ℝ q7 q230 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        let q233 := Cash.Proof.pre (Cash.L.Lg q29) 1 Cash.Proof.eps
                                                        let q234 := Cash.Proof.leaf ⟨1, 0, 0⟩ q233
                                                        have q235 := Cash.Proof.left1 _ _ _ _ _ q232 (@Cash.Proof.azr ℝ q7 q234)
                                                        have q236 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q31) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q29) q163 q231 q235
                                                        have q237 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨64, 0, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q233) (@Eq.refl Bool true)
                                                        have q238 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨64, 0, 0⟩) (⟨0, 128, 0⟩) (@Cash.Proof.epsR ℝ q7 q230) (@Eq.refl Bool true)
                                                        let q239 := Cash.Proof.leaf ⟨64, 0, 0⟩ q233
                                                        let q240 := Cash.Proof.leaf ⟨0, 128, 0⟩ q230
                                                        have q241 := Cash.Proof.mulL _ _ _ _ _ _ q237 q238 (@Cash.Proof.aj ℝ q7 q239 q240)
                                                        have q242 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q236)) q241
                                                        have q243 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q229 q242 (@Cash.Proof.both ℝ _ _ _ q239 q240 _ _ _ (@Cash.Proof.left0 ℝ _ _ q226 q239 _ _ (@Cash.Proof.aj ℝ _ _ q239)
                                                          (@Cash.Proof.aj ℝ _ _ q226)) (@Cash.Proof.ajs ℝ _ _ q240) (@Cash.Proof.aj ℝ _ _ _))
                                                        let q244 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q211 125 Cash.Proof.eps)
                                                        let q245 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q211 250 Cash.Proof.eps)
                                                        have q246 := Cash.Proof.preB q211 _ _ _ 125 125 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                                        have q247 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q246 rfl
                                                        let q248 := Cash.Proof.pre (Cash.L.Lg q244) 1 Cash.Proof.eps
                                                        have q249 := @Cash.Proof.aLeaf ℝ q7 q248 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        have q250 := @Cash.Proof.cLeaf ℝ q7 q248 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        let q251 := Cash.Proof.pre (Cash.L.Lg q245) 1 Cash.Proof.eps
                                                        let q252 := Cash.Proof.leaf ⟨1, 0, 0⟩ q251
                                                        have q253 := Cash.Proof.left1 _ _ _ _ _ q250 (@Cash.Proof.azr ℝ q7 q252)
                                                        have q254 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q244) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q245) q247 q249 q253
                                                        have q255 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨39996, 0, 0⟩) (⟨39996, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q251) (@Eq.refl Bool true)
                                                        have q256 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨39996, 0, 0⟩) (⟨0, 79992, 0⟩) (@Cash.Proof.epsR ℝ q7 q248) (@Eq.refl Bool true)
                                                        let q257 := Cash.Proof.leaf ⟨39996, 0, 0⟩ q251
                                                        let q258 := Cash.Proof.leaf ⟨0, 79992, 0⟩ q248
                                                        have q259 := Cash.Proof.mulL _ _ _ _ _ _ q255 q256 (@Cash.Proof.aj ℝ q7 q257 q258)
                                                        have q260 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q254)) q259
                                                        let q261 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨17098477781069314511615844, 0, 17856⟩ Cash.Proof.eps) q225) q239
                                                        let q262 := Cash.Proof.node q261 q257
                                                        have q263 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q261 q257) (@Cash.Proof.aj ℝ q7 q262 q258)
                                                        let q264 := Cash.Proof.node q262 q258
                                                        have q265 := Cash.Proof.left0 _ _ _ _ _ q263 (@Cash.Proof.aj ℝ q7 q264 q226)
                                                        have q266 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q264 q226) (Cash.Proof.node q240 (Cash.Proof.leaf ⟨0, 24667888765543887600000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                          ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                                        have q267 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q243 q260 (Cash.Proof.left0 _ _ _ _ _ q265 q266)
                                                        let q268 : ℝ := Nat.cast q2.d
                                                        let q269 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q268 6250 Cash.Proof.eps)
                                                        let q270 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q268 12500 Cash.Proof.eps)
                                                        have q271 := Cash.Proof.preB q268 _ _ _ 6250 6250 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                                        have q272 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q271 rfl
                                                        let q273 := Cash.Proof.pre (Cash.L.Lg q269) 1 Cash.Proof.eps
                                                        have q274 := @Cash.Proof.aLeaf ℝ q7 q273 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        have q275 := @Cash.Proof.cLeaf ℝ q7 q273 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        let q276 := Cash.Proof.pre (Cash.L.Lg q270) 1 Cash.Proof.eps
                                                        let q277 := Cash.Proof.leaf ⟨1, 0, 0⟩ q276
                                                        have q278 := Cash.Proof.left1 _ _ _ _ _ q275 (@Cash.Proof.azr ℝ q7 q277)
                                                        have q279 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q269) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q270) q272 q274 q278
                                                        have q280 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨79992000, 0, 0⟩) (⟨79992000, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q276) (@Eq.refl Bool true)
                                                        have q281 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨79992000, 0, 0⟩) (⟨0, 159984000, 0⟩) (@Cash.Proof.epsR ℝ q7 q273) (@Eq.refl Bool true)
                                                        let q282 := Cash.Proof.leaf ⟨79992000, 0, 0⟩ q276
                                                        let q283 := Cash.Proof.leaf ⟨0, 159984000, 0⟩ q273
                                                        have q284 := Cash.Proof.mulL _ _ _ _ _ _ q280 q281 (@Cash.Proof.aj ℝ q7 q282 q283)
                                                        have q285 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q279)) q284
                                                        let q287 := Cash.Proof.node q100 q14
                                                        have q288 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q7 q5) (@Cash.Proof.normAtom ℝ _ _)
                                                        have q289 := @Cash.Proof.cLeaf ℝ q7 q55 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q290 := @Cash.Proof.left1 ℝ _ q53 (Cash.Proof.leaf ⟨0, 1, 0⟩ q55) (Cash.Proof.leaf ⟨1, 0, 0⟩ q55) Cash.Proof.z q53 q289 (@Cash.Proof.azr ℝ q7 q53)
                                                        have q291 := Cash.Proof.left1 _ _ _ _ _ q192 (@Cash.Proof.azr ℝ q7 q100)
                                                        let q297 := Cash.Proof.leaf ⟨1, 0, 0⟩ q248
                                                        let q298 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q211 124 Cash.Proof.eps)
                                                        let q299 := Cash.Proof.pre (Cash.L.Lg q298) 1 Cash.Proof.eps
                                                        let q300 := Cash.Proof.pre (Real.log q211) 1 Cash.Proof.eps
                                                        let q301 := Cash.Proof.leaf ⟨0, 1, 0⟩ q300
                                                        let q302 := Cash.Proof.node (Cash.Proof.node q297 (Cash.Proof.leaf ⟨0, 1, 0⟩ q299)) q301
                                                        have q303 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q7 q211) (@Cash.Proof.normAtom ℝ _ _)
                                                        have q304 := Cash.Proof.preB q211 _ _ _ 124 1 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                                        have q305 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q304 rfl
                                                        let q306 := Cash.Proof.leaf ⟨1, 0, 0⟩ q299
                                                        let q307 := Cash.Proof.leaf ⟨1, 0, 0⟩ q300
                                                        have q308 := @Cash.Proof.cLeaf ℝ q7 q300 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q309 := @Cash.Proof.cLeaf ℝ q7 q299 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q310 := @Cash.Proof.left1 ℝ _ q297 (Cash.Proof.leaf ⟨0, 1, 0⟩ q299) q306 Cash.Proof.z q297 q309 (@Cash.Proof.azr ℝ q7 q297)
                                                        have q311 := Cash.Proof.both _ _ _ _ _ _ _ q310 q308 (@Cash.Proof.azr ℝ q7 q297)
                                                        have q312 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q298) q303 (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q244) q305
                                                          (@Cash.Proof.aj ℝ q7 q306 q307) q311
                                                        let q316 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q211 62 Cash.Proof.eps)
                                                        let q318 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q211 31 Cash.Proof.eps)
                                                        let q320 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q211 30 Cash.Proof.eps)
                                                        let q322 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q211 15 Cash.Proof.eps)
                                                        let q324 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q211 14 Cash.Proof.eps)
                                                        let q326 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q211 7 Cash.Proof.eps)
                                                        let q330 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q211 2 Cash.Proof.eps)
                                                        let q332 := Cash.Proof.pre q211 1 Cash.Proof.eps
                                                        let q333 := Cash.Proof.leaf ⟨1, 0, 0⟩ q332
                                                        have q334 := And.right (And.right (@Cash.Rules.inv_rule ℝ q7 q210))
                                                        have q336 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q7) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q337 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.invOther ℝ _ q210 q210 _ q333 (@Cash.Proof.normAtom ℝ _ q210) (@Cash.Proof.normAtom ℝ _ q210)
                                                          (@Cash.Proof.normAtom ℝ q7 q211)) q336 (@Cash.Proof.azr ℝ q7 q333)
                                                        let q342 := Cash.Proof.pre q210 1 Cash.Proof.eps
                                                        have q343 := @Cash.Proof.cLeaf ℝ q7 q342 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q344 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q210) q343
                                                        have q345 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ q342)
                                                        have q346 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q7) q344 q345
                                                        have q348 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q210 _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q210) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                          (@Cash.Proof.normZero ℝ q7) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (And.left (And.right (Dial.geo t.toDial)))
                                                        have q350 := fun (q341 : q210 ≤ 0) => have q347 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q346 q341 :); have q349 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q347)
                                                          (Cash.L.negD _ _ 1 q343 (Cash.L.packD _ _ q348)) :); (Cash.L.botD _ q349 :)
                                                        have q351 := fun (q331 : Cash.L.D q333 6) => have q340 := (fun (q335 : 0 < q210⁻¹) => have q338 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q337 q335 :);
                                                          have q339 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q338) q331 :); (Cash.L.botD _ q339 :) :); (Or.elim (And.left q334) q340 q350 :)
                                                        have q352 := Cash.Proof.preB q211 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                                        have q353 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q352 rfl
                                                        have q355 := fun (q329 : Cash.L.D q330 6) => Cash.L.Product.conflict _ _ _ q353 _ _ _ (Cash.L.refute _ _ q351) (Cash.L.refute _ _ q351) q329 (@Eq.refl Bool true)
                                                        have q356 := Cash.Proof.preB q211 _ _ _ 2 1 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                                        have q357 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q356 rfl
                                                        have q359 := fun (q328 : Cash.L.D q212 6) => Cash.L.Product.conflict _ _ _ q357 _ _ _ (Cash.L.refute _ _ q355) (Cash.L.refute _ _ q351) q328 (@Eq.refl Bool true)
                                                        have q361 := fun (q327 : Cash.L.D q213 6) => Cash.L.Product.conflict _ _ _ q215 _ _ _ (Cash.L.refute _ _ q359) (Cash.L.refute _ _ q359) q327 rfl
                                                        have q362 := Cash.Proof.preB q211 _ _ _ 6 1 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                                        have q363 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q362 rfl
                                                        have q365 := fun (q325 : Cash.L.D q326 6) => Cash.L.Product.conflict _ _ _ q363 _ _ _ (Cash.L.refute _ _ q361) (Cash.L.refute _ _ q351) q325 (@Eq.refl Bool true)
                                                        have q366 := Cash.Proof.preB q211 _ _ _ 7 7 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                                        have q367 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q366 rfl
                                                        have q369 := fun (q323 : Cash.L.D q324 6) => Cash.L.Product.conflict _ _ _ q367 _ _ _ (Cash.L.refute _ _ q365) (Cash.L.refute _ _ q365) q323 (@Eq.refl Bool true)
                                                        have q370 := Cash.Proof.preB q211 _ _ _ 14 1 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                                        have q371 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q370 rfl
                                                        have q373 := fun (q321 : Cash.L.D q322 6) => Cash.L.Product.conflict _ _ _ q371 _ _ _ (Cash.L.refute _ _ q369) (Cash.L.refute _ _ q351) q321 (@Eq.refl Bool true)
                                                        have q374 := Cash.Proof.preB q211 _ _ _ 15 15 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                                        have q375 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q374 rfl
                                                        have q377 := fun (q319 : Cash.L.D q320 6) => Cash.L.Product.conflict _ _ _ q375 _ _ _ (Cash.L.refute _ _ q373) (Cash.L.refute _ _ q373) q319 (@Eq.refl Bool true)
                                                        have q378 := Cash.Proof.preB q211 _ _ _ 30 1 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                                        have q379 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q378 rfl
                                                        have q381 := fun (q317 : Cash.L.D q318 6) => Cash.L.Product.conflict _ _ _ q379 _ _ _ (Cash.L.refute _ _ q377) (Cash.L.refute _ _ q351) q317 (@Eq.refl Bool true)
                                                        have q382 := Cash.Proof.preB q211 _ _ _ 31 31 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                                        have q383 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q382 rfl
                                                        have q385 := fun (q315 : Cash.L.D q316 6) => Cash.L.Product.conflict _ _ _ q383 _ _ _ (Cash.L.refute _ _ q381) (Cash.L.refute _ _ q381) q315 (@Eq.refl Bool true)
                                                        have q386 := Cash.Proof.preB q211 _ _ _ 62 62 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                                        have q387 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q386 rfl
                                                        have q389 := fun (q314 : Cash.L.D q298 6) => Cash.L.Product.conflict _ _ _ q387 _ _ _ (Cash.L.refute _ _ q385) (Cash.L.refute _ _ q385) q314 (@Eq.refl Bool true)
                                                        have q391 := fun (q313 : Cash.L.D q244 6) => Cash.L.Product.conflict _ _ _ q305 _ _ _ (Cash.L.refute _ _ q389) (Cash.L.refute _ _ q351) q313 rfl
                                                        have q392 := @Cash.L.weaken ℝ _ q244 1 3 rfl (Cash.L.refute _ _ q391)
                                                        have q393 := fun (q296 : Cash.L.D q302 3) => Cash.L.orClash _ _ _ _ q312 q392 q296
                                                        have q394 := @Cash.L.unpackD ℝ q7 q302 Cash.Proof.Kind.eq (Cash.L.refute _ _ q393)
                                                        have q395 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨79992, 0, 0⟩) (⟨0, 79992, 0⟩) (@Cash.Proof.epsR ℝ q7 q300) rfl
                                                        have q396 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨79992, 0, 0⟩) (⟨79992, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q248) rfl
                                                        have q397 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨79992, 0, 0⟩) (⟨0, 79992, 0⟩) (@Cash.Proof.epsR ℝ q7 q299) (@Eq.refl Bool true)
                                                        let q398 := Cash.Proof.leaf ⟨79992, 0, 0⟩ q248
                                                        let q399 := Cash.Proof.leaf ⟨0, 79992, 0⟩ q299
                                                        have q400 := Cash.Proof.mulL _ _ _ _ _ _ q396 q397 (@Cash.Proof.aj ℝ q7 q398 q399)
                                                        let q401 := Cash.Proof.leaf ⟨0, 79992, 0⟩ q300
                                                        have q402 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q398 q399) q401
                                                        have q403 := Cash.Proof.heqMul _ _ _ q394 (Cash.Proof.mulL _ _ _ _ _ _ q400 q395 q402)
                                                        let q405 := Cash.Proof.pre q2.zmin 1 Cash.Proof.eps
                                                        let q406 := Cash.Proof.leaf ⟨1, 0, 0⟩ q405
                                                        let q407 := Cash.Proof.pre (Cash.L.Lg q406) 1 Cash.Proof.eps
                                                        let q408 := Cash.Proof.leaf ⟨1, 0, 0⟩ q407
                                                        let q409 := Cash.Proof.pre q211 1000 Cash.Proof.eps
                                                        let q410 := Cash.Proof.leaf ⟨1, 0, 0⟩ q409
                                                        let q411 := Cash.Proof.pre (Cash.L.Lg q410) 1 Cash.Proof.eps
                                                        let q412 := Cash.Proof.node q408 (Cash.Proof.leaf ⟨0, 1, 0⟩ q411)
                                                        let q415 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q211 500 Cash.Proof.eps)
                                                        have q418 := fun (q416 : Cash.L.D q245 6) => Cash.L.Product.conflict _ _ _ q247 _ _ _ (Cash.L.refute _ _ q391) (Cash.L.refute _ _ q391) q416 rfl
                                                        have q419 := Cash.Proof.preB q211 _ _ _ 250 250 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                                        have q420 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q419 rfl
                                                        have q422 := fun (q414 : Cash.L.D q415 6) => Cash.L.Product.conflict _ _ _ q420 _ _ _ (Cash.L.refute _ _ q418) (Cash.L.refute _ _ q418) q414 (@Eq.refl Bool true)
                                                        have q423 := Cash.Proof.preB q211 _ _ _ 500 500 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                                        have q424 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q423 rfl
                                                        have q426 := fun (q413 : Cash.L.D q410 6) => Cash.L.Product.conflict _ _ _ q424 _ _ _ (Cash.L.refute _ _ q422) (Cash.L.refute _ _ q422) q413 (@Eq.refl Bool true)
                                                        have q427 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q7 q211)
                                                        have q428 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q427 q353) (@Cash.Proof.normAtom ℝ q7 q211) q357
                                                        have q429 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q428 q215) (@Cash.Proof.normAtom ℝ q7 q211) q363
                                                        have q430 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q429 q367) (@Cash.Proof.normAtom ℝ q7 q211) q371
                                                        have q431 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q430 q375) (@Cash.Proof.normAtom ℝ q7 q211) q379
                                                        have q432 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q431 q383) q387
                                                        have q433 := Cash.Proof.powSucc _ _ _ _ _ q432 (@Cash.Proof.normAtom ℝ q7 q211) q305
                                                        have q434 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q433 q247) q420
                                                        have q435 := @Cash.Proof.cLeaf ℝ q7 q409 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q436 := @Cash.Proof.normNeg ℝ _ (q211 ^ 1000 :) q410 (Cash.Proof.leaf ⟨0, 1, 0⟩ q409) (Cash.Proof.powDouble _ _ _ _ q434 q424) q435
                                                        have q437 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q2.zmin) q436 (@Cash.Proof.ajs ℝ _ q406 _)
                                                        have q438 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q437 (And.left q68)
                                                        have q439 := @Cash.Proof.cLeaf ℝ q7 q409 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q440 := @Cash.Proof.cLeaf ℝ q7 q405 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q441 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q409) q406 q410 (Cash.Proof.leaf ⟨0, 1, 0⟩ q405) Cash.Proof.z Cash.Proof.z Cash.Proof.z q439 q440
                                                          (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q442 := @Cash.Proof.cLeaf ℝ q7 q405 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q443 := @Cash.Proof.both ℝ _ q410 (Cash.Proof.leaf ⟨0, 1, 0⟩ q405) (Cash.Proof.leaf ⟨0, 1, 0⟩ q409) q406 Cash.Proof.z Cash.Proof.z Cash.Proof.z q435 q442
                                                          (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q444 := Cash.L.negD _ _ 6 q443 (Cash.L.negD _ _ 5 q441 (Cash.L.packD _ _ q438))
                                                        have q445 := Cash.Proof.left0 _ _ _ _ _ q439 (@Cash.Proof.azl ℝ q7 q406)
                                                        have q446 := @Cash.Proof.cLeaf ℝ q7 q411 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q447 := @Cash.Proof.left1 ℝ _ q408 (Cash.Proof.leaf ⟨0, 1, 0⟩ q411) (Cash.Proof.leaf ⟨1, 0, 0⟩ q411) Cash.Proof.z q408 q446 (@Cash.Proof.azr ℝ q7 q408)
                                                        have q449 := fun (q404 : Cash.L.D q412 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q406)
                                                          (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q410) q445 q447 _ _ 5 _ (@Cash.L.topD ℝ q7 q406) (Cash.L.refute _ _ q426) q444 q404 (@Eq.refl Bool true)
                                                        have q450 := @Cash.L.unpackD ℝ q7 q412 Cash.Proof.Kind.ge (Cash.L.refute _ _ q449)
                                                        have q451 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨9999, 0, 0⟩) (⟨9999, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q407) rfl
                                                        have q452 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨9999, 0, 0⟩) (⟨0, 9999, 0⟩) (@Cash.Proof.epsR ℝ q7 q411) (@Eq.refl Bool true)
                                                        let q453 := Cash.Proof.leaf ⟨9999, 0, 0⟩ q407
                                                        let q454 := Cash.Proof.leaf ⟨0, 9999, 0⟩ q411
                                                        have q455 := Cash.Proof.mulL _ _ _ _ _ _ q451 q452 (@Cash.Proof.aj ℝ q7 q453 q454)
                                                        have q456 := Cash.Proof.hmul _ _ _ _ _ q450 (@Cash.Proof.hpos ℝ q7 (⟨9999, 0, 0⟩) rfl) q455
                                                        let q457 := Cash.Proof.node q398 q453
                                                        have q458 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q398 q453) (@Cash.Proof.aj ℝ q7 q457 q399)
                                                        let q459 := Cash.Proof.node q457 q399
                                                        have q460 := Cash.Proof.right0 _ _ _ _ _ q458 (@Cash.Proof.aj ℝ q7 q459 q454)
                                                        have q461 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q459 q454) q401
                                                        have q462 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q403 q456 (Cash.Proof.left0 _ _ _ _ _ q460 q461)
                                                        let q464 := Cash.Proof.pre (Cash.L.Lg q23) 1 Cash.Proof.eps
                                                        let q465 := Cash.Proof.leaf ⟨1, 0, 0⟩ q464
                                                        let q466 := Cash.Proof.pre (Cash.L.Lg q25) 1 Cash.Proof.eps
                                                        let q467 := Cash.Proof.node q465 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q466) q101)
                                                        let q468 := Cash.Proof.leaf ⟨1, 0, 0⟩ q466
                                                        have q469 := @Cash.Proof.cLeaf ℝ q7 q466 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q470 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q466) q101 q468 q95 Cash.Proof.z Cash.Proof.z Cash.Proof.z q469 q98 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q471 := Cash.Proof.left1 _ _ _ _ _ q470 (@Cash.Proof.azr ℝ q7 q465)
                                                        have q472 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q25) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q50)
                                                          (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q23) q171 (@Cash.Proof.aj ℝ q7 q468 q95) q471
                                                        have q476 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q464) (@Eq.refl Bool true)
                                                        have q477 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) (@Cash.Proof.epsR ℝ q7 q466) (@Eq.refl Bool true)
                                                        have q478 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) (@Cash.Proof.epsR ℝ q7 q94) rfl
                                                        let q479 := Cash.Proof.leaf ⟨0, 16, 0⟩ q466
                                                        let q480 := Cash.Proof.leaf ⟨0, 16, 0⟩ q94
                                                        have q481 := Cash.Proof.mulL _ _ _ _ _ _ q477 q478 (@Cash.Proof.aj ℝ q7 q479 q480)
                                                        let q482 := Cash.Proof.leaf ⟨16, 0, 0⟩ q464
                                                        let q483 := Cash.Proof.node q479 q480
                                                        have q484 := Cash.Proof.mulL _ _ _ _ _ _ q476 q481 (@Cash.Proof.aj ℝ q7 q482 q483)
                                                        let q485 := Cash.Proof.node q457 q482
                                                        have q486 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q457 q482) (@Cash.Proof.aj ℝ q7 q485 q399)
                                                        let q487 := Cash.Proof.node q485 q399
                                                        have q488 := Cash.Proof.left0 _ _ _ _ _ q486 (@Cash.Proof.aj ℝ q7 q487 q454)
                                                        let q489 := Cash.Proof.node q487 q454
                                                        have q490 := Cash.Proof.right0 _ _ _ _ _ q488 (@Cash.Proof.aj ℝ q7 q489 q483)
                                                        have q491 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q489 q483) q401
                                                        let q494 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q268 195 Cash.Proof.eps)
                                                        let q495 := Cash.Proof.pre (Cash.L.Lg q494) 1 Cash.Proof.eps
                                                        let q496 := Cash.Proof.leaf ⟨1, 0, 0⟩ q495
                                                        let q497 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q268 194 Cash.Proof.eps)
                                                        let q498 := Cash.Proof.pre (Cash.L.Lg q497) 1 Cash.Proof.eps
                                                        let q499 := Cash.Proof.pre q268 1 Cash.Proof.eps
                                                        let q500 := Cash.Proof.leaf ⟨1, 0, 0⟩ q499
                                                        let q501 := Cash.Proof.pre (Cash.L.Lg q500) 1 Cash.Proof.eps
                                                        let q502 := Cash.Proof.leaf ⟨0, 1, 0⟩ q501
                                                        let q503 := Cash.Proof.node (Cash.Proof.node q496 (Cash.Proof.leaf ⟨0, 1, 0⟩ q498)) q502
                                                        have q504 := Cash.Proof.preB q268 _ _ _ 194 1 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                                        have q505 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q504 rfl
                                                        let q506 := Cash.Proof.leaf ⟨1, 0, 0⟩ q498
                                                        let q507 := Cash.Proof.leaf ⟨1, 0, 0⟩ q501
                                                        have q508 := @Cash.Proof.cLeaf ℝ q7 q501 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q509 := @Cash.Proof.cLeaf ℝ q7 q498 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q510 := Cash.Proof.left1 _ _ _ _ _ q509 (@Cash.Proof.azr ℝ q7 q496)
                                                        have q511 := Cash.Proof.both _ _ _ _ _ _ _ q510 q508 (@Cash.Proof.azr ℝ q7 q496)
                                                        have q512 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q497) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q500)
                                                          (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q494) q505 (@Cash.Proof.aj ℝ q7 q506 q507) q511
                                                        let q516 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q268 97 Cash.Proof.eps)
                                                        let q518 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q268 96 Cash.Proof.eps)
                                                        let q520 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q268 48 Cash.Proof.eps)
                                                        let q522 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q268 24 Cash.Proof.eps)
                                                        let q524 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q268 12 Cash.Proof.eps)
                                                        let q526 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q268 6 Cash.Proof.eps)
                                                        let q528 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q268 3 Cash.Proof.eps)
                                                        let q530 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q268 2 Cash.Proof.eps)
                                                        have q532 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                                        have q533 := @Cash.Proof.aLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                                                        have q534 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                                        have q535 := @Cash.Proof.aLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                                        have q536 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                                        have q537 := @Cash.Proof.aLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        have q538 := Cash.L.assemble _ _ _ _ _ _ q196 q196 (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) q536 q537
                                                        have q539 := Cash.L.assemble _ _ _ _ _ _ q538 q196 (@Cash.Proof.hpos ℝ q7 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) q534 q535
                                                        have q540 := Cash.L.assemble _ _ _ _ _ _ q539 q539 (@Cash.Proof.hpos ℝ q7 (⟨8, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q7 (⟨8, 0, 0⟩) rfl) q532 q533
                                                        have q541 := @Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)
                                                        have q542 := Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                                        have q543 := Cash.L.assemble _ _ _ _ _ _ q540 q541 (@Cash.Proof.hpos ℝ q7 (⟨64, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q7 (⟨15625, 0, 0⟩) rfl) q542 (@Cash.Proof.ajs ℝ _ _ _)
                                                        have q544 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
                                                        have q545 := Cash.Proof.left0 _ _ _ _ _ q544 (@Cash.Proof.azl ℝ q7 q500)
                                                        have q546 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                                        have q547 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 0⟩) rfl)
                                                        have q548 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q7 (⟨1000000, 0, 0⟩) rfl) q546 q547
                                                        have q549 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
                                                        have q550 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q7 1000000) q549
                                                        have q551 := @Cash.Proof.ajs ℝ q7 q500 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps)
                                                        have q552 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q268) q550 q551
                                                        have q553 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q552 (And.left (Dial.geo t.toDial))
                                                        have q554 := @Cash.Proof.cLeaf ℝ q7 q499 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q555 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) q500 (Cash.Proof.leaf ⟨1000000, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
                                                          ⟨0, 1, 0⟩ q499) Cash.Proof.z Cash.Proof.z Cash.Proof.z q544 q554 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q556 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                                        have q557 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) (@Cash.Proof.epsR ℝ q7 q499) (@Eq.refl Bool true)
                                                        have q558 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 999999⟩ q499)
                                                        have q559 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 999999⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q556 q557 q558) (Cash.L.negD _ _ 5 q555 (Cash.L.packD _ _ q553))
                                                        have q560 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q561 := @Cash.Proof.cLeaf ℝ q7 q499 (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
                                                        have q562 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 999999⟩ q499) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
                                                          ⟨1, 0, 999999⟩ q499) Cash.Proof.z Cash.Proof.z Cash.Proof.z q560 q561 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q563 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                                        have q564 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q499) rfl
                                                        have q565 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) q500
                                                        have q566 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 999999⟩ q499) (Cash.Proof.leaf ⟨1000000, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
                                                          ⟨0, 1000000, 0⟩ Cash.Proof.eps) q500 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) q500) q563 q564 q565
                                                        have q567 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ q7 (⟨1000000, 0, 0⟩) rfl) q566 (Cash.L.negD _ _ _ q562 q559)
                                                        have q568 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q569 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
                                                        have q570 := Cash.Proof.both _ _ _ _ _ _ _ q508 q569 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q571 := Cash.Proof.both _ _ _ _ _ _ _ q568 q570 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        let q572 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node q502
                                                          (Cash.Proof.leaf ⟨6, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                                        have q573 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q574 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
                                                        have q575 := Cash.Proof.left1 _ _ _ _ _ q574 (@Cash.Proof.azr ℝ q7 q507)
                                                        have q576 := Cash.Proof.both _ _ _ _ _ _ _ q573 q575 (@Cash.Proof.azl ℝ q7 q507)
                                                        have q578 := fun (q531 : Cash.L.D q500 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q500) q543 q545 q576 _ _ _ 7 q531 q548 q567
                                                          (Cash.L.negD _ _ _ q571 (@Cash.L.topD ℝ q7 q572)) (@Eq.refl Bool true)
                                                        have q579 := Cash.Proof.preB q268 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                                        have q580 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q579 rfl
                                                        have q582 := fun (q529 : Cash.L.D q530 6) => Cash.L.Product.conflict _ _ _ q580 _ _ _ (Cash.L.refute _ _ q578) (Cash.L.refute _ _ q578) q529 (@Eq.refl Bool true)
                                                        have q583 := Cash.Proof.preB q268 _ _ _ 2 1 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                                        have q584 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q583 rfl
                                                        have q586 := fun (q527 : Cash.L.D q528 6) => Cash.L.Product.conflict _ _ _ q584 _ _ _ (Cash.L.refute _ _ q582) (Cash.L.refute _ _ q578) q527 (@Eq.refl Bool true)
                                                        have q587 := Cash.Proof.preB q268 _ _ _ 3 3 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                                        have q588 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q587 rfl
                                                        have q590 := fun (q525 : Cash.L.D q526 6) => Cash.L.Product.conflict _ _ _ q588 _ _ _ (Cash.L.refute _ _ q586) (Cash.L.refute _ _ q586) q525 (@Eq.refl Bool true)
                                                        have q591 := Cash.Proof.preB q268 _ _ _ 6 6 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                                        have q592 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q591 rfl
                                                        have q594 := fun (q523 : Cash.L.D q524 6) => Cash.L.Product.conflict _ _ _ q592 _ _ _ (Cash.L.refute _ _ q590) (Cash.L.refute _ _ q590) q523 (@Eq.refl Bool true)
                                                        have q595 := Cash.Proof.preB q268 _ _ _ 12 12 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                                        have q596 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q595 rfl
                                                        have q598 := fun (q521 : Cash.L.D q522 6) => Cash.L.Product.conflict _ _ _ q596 _ _ _ (Cash.L.refute _ _ q594) (Cash.L.refute _ _ q594) q521 (@Eq.refl Bool true)
                                                        have q599 := Cash.Proof.preB q268 _ _ _ 24 24 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                                        have q600 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q599 rfl
                                                        have q602 := fun (q519 : Cash.L.D q520 6) => Cash.L.Product.conflict _ _ _ q600 _ _ _ (Cash.L.refute _ _ q598) (Cash.L.refute _ _ q598) q519 (@Eq.refl Bool true)
                                                        have q603 := Cash.Proof.preB q268 _ _ _ 48 48 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                                        have q604 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q603 rfl
                                                        have q606 := fun (q517 : Cash.L.D q518 6) => Cash.L.Product.conflict _ _ _ q604 _ _ _ (Cash.L.refute _ _ q602) (Cash.L.refute _ _ q602) q517 (@Eq.refl Bool true)
                                                        have q607 := Cash.Proof.preB q268 _ _ _ 96 1 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                                        have q608 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q607 rfl
                                                        have q610 := fun (q515 : Cash.L.D q516 6) => Cash.L.Product.conflict _ _ _ q608 _ _ _ (Cash.L.refute _ _ q606) (Cash.L.refute _ _ q578) q515 (@Eq.refl Bool true)
                                                        have q611 := Cash.Proof.preB q268 _ _ _ 97 97 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                                        have q612 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q611 rfl
                                                        have q614 := fun (q514 : Cash.L.D q497 6) => Cash.L.Product.conflict _ _ _ q612 _ _ _ (Cash.L.refute _ _ q610) (Cash.L.refute _ _ q610) q514 (@Eq.refl Bool true)
                                                        have q616 := fun (q513 : Cash.L.D q494 6) => Cash.L.Product.conflict _ _ _ q505 _ _ _ (Cash.L.refute _ _ q614) (Cash.L.refute _ _ q578) q513 rfl
                                                        have q617 := @Cash.L.weaken ℝ _ q494 1 3 rfl (Cash.L.refute _ _ q616)
                                                        have q618 := fun (q493 : Cash.L.D q503 3) => Cash.L.orClash _ _ _ _ q512 q617 q493
                                                        have q619 := @Cash.L.unpackD ℝ q7 q503 Cash.Proof.Kind.eq (Cash.L.refute _ _ q618)
                                                        have q620 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨5119488000, 0, 0⟩) (⟨0, 5119488000, 0⟩) (@Cash.Proof.epsR ℝ q7 q501) rfl
                                                        have q621 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨5119488000, 0, 0⟩) (⟨5119488000, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q495) (@Eq.refl Bool true)
                                                        have q622 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨5119488000, 0, 0⟩) (⟨0, 5119488000, 0⟩) (@Cash.Proof.epsR ℝ q7 q498) rfl
                                                        let q623 := Cash.Proof.leaf ⟨5119488000, 0, 0⟩ q495
                                                        let q624 := Cash.Proof.leaf ⟨0, 5119488000, 0⟩ q498
                                                        have q625 := Cash.Proof.mulL _ _ _ _ _ _ q621 q622 (@Cash.Proof.aj ℝ q7 q623 q624)
                                                        let q626 := Cash.Proof.leaf ⟨0, 5119488000, 0⟩ q501
                                                        have q627 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q623 q624) q626
                                                        have q628 := Cash.Proof.heqMul _ _ _ q619 (Cash.Proof.mulL _ _ _ _ _ _ q625 q620 q627)
                                                        let q629 := Cash.Proof.node q485 q623
                                                        have q630 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q485 q623) (@Cash.Proof.aj ℝ q7 q629 q399)
                                                        let q631 := Cash.Proof.node q629 q399
                                                        have q632 := Cash.Proof.left0 _ _ _ _ _ q630 (@Cash.Proof.aj ℝ q7 q631 q454)
                                                        let q633 := Cash.Proof.node q624 q480
                                                        have q634 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q7 q480 q624) (@Cash.Proof.aj ℝ q7 q479 q633)
                                                        let q635 := Cash.Proof.node q631 q454
                                                        let q636 := Cash.Proof.node q479 q633
                                                        have q637 := Cash.Proof.both _ _ _ _ _ _ _ q632 q634 (@Cash.Proof.aj ℝ q7 q635 q636)
                                                        let q638 := Cash.Proof.node q401 q626
                                                        have q639 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q635 q636) q638
                                                        have q640 := Cash.Proof.both _ _ _ _ _ _ _ q637 (@Cash.Proof.aj ℝ q7 q401 q626) q639
                                                        let q642 := Cash.Proof.pre (Cash.L.Lg q316) 1 Cash.Proof.eps
                                                        have q643 := @Cash.Proof.aLeaf ℝ q7 q642 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        have q644 := @Cash.Proof.cLeaf ℝ q7 q642 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        have q645 := @Cash.Proof.left1 ℝ _ q306 (Cash.Proof.leaf ⟨0, 2, 0⟩ q642) (Cash.Proof.leaf ⟨2, 0, 0⟩ q642) Cash.Proof.z q306 q644 (@Cash.Proof.azr ℝ q7 q306)
                                                        have q646 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q316) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q298) q387 q643 q645
                                                        have q647 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨79992, 0, 0⟩) (⟨79992, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q299) rfl
                                                        have q648 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨79992, 0, 0⟩) (⟨0, 159984, 0⟩) (@Cash.Proof.epsR ℝ q7 q642) (@Eq.refl Bool true)
                                                        let q649 := Cash.Proof.leaf ⟨0, 159984, 0⟩ q642
                                                        have q650 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨79992, 0, 0⟩ q299) q649
                                                        have q651 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q646)) (Cash.Proof.mulL _ _ _ _ _ _ q647 q648 q650)
                                                        let q652 := Cash.Proof.pre (Cash.L.Lg q19) 1 Cash.Proof.eps
                                                        have q653 := @Cash.Proof.aLeaf ℝ q7 q652 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        have q654 := @Cash.Proof.cLeaf ℝ q7 q652 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        let q655 := Cash.Proof.pre (Cash.L.Lg q17) 1 Cash.Proof.eps
                                                        let q656 := Cash.Proof.leaf ⟨1, 0, 0⟩ q655
                                                        have q657 := Cash.Proof.left1 _ _ _ _ _ q654 (@Cash.Proof.azr ℝ q7 q656)
                                                        have q658 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q19) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q17) q179 q653 q657
                                                        have q659 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q655) (@Eq.refl Bool true)
                                                        have q660 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q7 q652) (@Eq.refl Bool true)
                                                        let q661 := Cash.Proof.leaf ⟨2, 0, 0⟩ q655
                                                        let q662 := Cash.Proof.leaf ⟨0, 4, 0⟩ q652
                                                        have q663 := Cash.Proof.mulL _ _ _ _ _ _ q659 q660 (@Cash.Proof.aj ℝ q7 q661 q662)
                                                        have q664 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q658)) q663
                                                        have q665 := Cash.Proof.hadd _ _ _ _ _ q651 q664 (@Cash.Proof.both ℝ _ _ q649 q661 q662 _ _ _ (@Cash.Proof.aj ℝ _ _ q661) (@Cash.Proof.ajs ℝ _ q649 q662) (@Cash.Proof.aj ℝ _ _ _))
                                                        have q666 := @Cash.Proof.cLeaf ℝ q7 q299 (⟨0, 79992, 0⟩) (⟨79992, 0, 0⟩) rfl
                                                        have q667 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨79992, 0, 0⟩ q299) q661 q399 Cash.Proof.z q661 q666 (@Cash.Proof.azl ℝ q7 q661)
                                                        have q668 := Cash.Proof.left1 _ _ _ _ _ q667 (@Cash.Proof.aj ℝ q7 q629 q661)
                                                        let q669 := Cash.Proof.node q629 q661
                                                        have q670 := Cash.Proof.left0 _ _ _ _ _ q668 (@Cash.Proof.aj ℝ q7 q669 q454)
                                                        let q671 := Cash.Proof.node q662 q479
                                                        let q672 := Cash.Proof.node q633 q649
                                                        have q673 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q7 q479 q662) (@Cash.Proof.aj ℝ q7 q633 q649) (@Cash.Proof.aj ℝ q7 q671 q672)
                                                        let q674 := Cash.Proof.node q669 q454
                                                        let q675 := Cash.Proof.node q671 q672
                                                        have q676 := Cash.Proof.both _ _ _ _ _ _ _ q670 q673 (@Cash.Proof.aj ℝ q7 q674 q675)
                                                        have q677 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q674 q675) q638
                                                        let q679 := Cash.Proof.node q282 q100
                                                        let q680 := Cash.Proof.node q679 q669
                                                        have q681 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q679 q669) (@Cash.Proof.aj ℝ q7 q680 q454)
                                                        let q682 := Cash.Proof.node q680 q454
                                                        have q683 := Cash.Proof.right0 _ _ _ _ _ q681 (@Cash.Proof.aj ℝ q7 q682 q675)
                                                        let q684 := Cash.Proof.node q283 q14
                                                        let q685 := Cash.Proof.node q401 q684
                                                        have q686 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q7 q684 q401) (@Cash.Proof.aj ℝ q7 q685 q626)
                                                        have q687 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q682 q675) (Cash.Proof.node q685 q626)
                                                        have q689 := @Cash.Proof.aLeaf ℝ q7 q300 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        have q690 := @Cash.Proof.cLeaf ℝ q7 q300 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        let q691 := Cash.Proof.pre (Cash.L.Lg q330) 1 Cash.Proof.eps
                                                        let q692 := Cash.Proof.leaf ⟨1, 0, 0⟩ q691
                                                        have q693 := Cash.Proof.left1 _ _ _ _ _ q690 (@Cash.Proof.azr ℝ q7 q692)
                                                        have q694 := Cash.L.sqLinked _ _ _ _ _ _ q303 (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q330) q353 q689 q693
                                                        have q695 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2559744, 0, 0⟩) (⟨2559744, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q691) (@Eq.refl Bool true)
                                                        have q696 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2559744, 0, 0⟩) (⟨0, 5119488, 0⟩) (@Cash.Proof.epsR ℝ q7 q300) rfl
                                                        let q697 := Cash.Proof.leaf ⟨2559744, 0, 0⟩ q691
                                                        have q698 := @Cash.Proof.aj ℝ q7 q697 (Cash.Proof.leaf ⟨0, 5119488, 0⟩ q300)
                                                        have q699 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q694)) (Cash.Proof.mulL _ _ _ _ _ _ q695 q696 q698)
                                                        let q700 := Cash.Proof.pre (Cash.L.Lg q415) 1 Cash.Proof.eps
                                                        have q701 := @Cash.Proof.aLeaf ℝ q7 q700 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        have q702 := @Cash.Proof.cLeaf ℝ q7 q700 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        have q703 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q411)
                                                        have q704 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q415) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q410) q424 q701
                                                          (Cash.Proof.left1 _ _ _ _ _ q702 q703)
                                                        have q705 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨9999, 0, 0⟩) (⟨9999, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q411) rfl
                                                        have q706 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨9999, 0, 0⟩) (⟨0, 19998, 0⟩) (@Cash.Proof.epsR ℝ q7 q700) (@Eq.refl Bool true)
                                                        let q707 := Cash.Proof.leaf ⟨9999, 0, 0⟩ q411
                                                        let q708 := Cash.Proof.leaf ⟨0, 19998, 0⟩ q700
                                                        have q709 := Cash.Proof.mulL _ _ _ _ _ _ q705 q706 (@Cash.Proof.aj ℝ q7 q707 q708)
                                                        have q710 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q704)) q709
                                                        let q711 := Cash.Proof.pre (Cash.L.Lg q526) 1 Cash.Proof.eps
                                                        have q712 := @Cash.Proof.aLeaf ℝ q7 q711 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        have q713 := @Cash.Proof.cLeaf ℝ q7 q711 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        let q714 := Cash.Proof.pre (Cash.L.Lg q524) 1 Cash.Proof.eps
                                                        let q715 := Cash.Proof.leaf ⟨1, 0, 0⟩ q714
                                                        have q716 := Cash.Proof.left1 _ _ _ _ _ q713 (@Cash.Proof.azr ℝ q7 q715)
                                                        have q717 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q526) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q524) q592 q712 q716
                                                        have q718 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨81911808000, 0, 0⟩) (⟨81911808000, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q714) (@Eq.refl Bool true)
                                                        have q719 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨81911808000, 0, 0⟩) (⟨0, 163823616000, 0⟩) (@Cash.Proof.epsR ℝ q7 q711) (@Eq.refl Bool true)
                                                        let q720 := Cash.Proof.leaf ⟨81911808000, 0, 0⟩ q714
                                                        have q721 := @Cash.Proof.aj ℝ q7 q720 (Cash.Proof.leaf ⟨0, 163823616000, 0⟩ q711)
                                                        have q722 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q717)) (Cash.Proof.mulL _ _ _ _ _ _ q718 q719 q721)
                                                        have q723 := Cash.Proof.hadd _ _ _ _ _ q710 q722 (@Cash.Proof.left0 ℝ _ q707 q708 _ _ _ (@Cash.Proof.right0 ℝ _ q720 _ q707 _ _ (@Cash.Proof.aj ℝ _ q707 q720) (@Cash.Proof.aj ℝ _ _ _))
                                                          (@Cash.Proof.aj ℝ _ _ q708))
                                                        let q724 := Cash.Proof.pre (Cash.L.Lg q528) 1 Cash.Proof.eps
                                                        have q725 := @Cash.Proof.aLeaf ℝ q7 q724 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        have q726 := @Cash.Proof.cLeaf ℝ q7 q724 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        have q727 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q711)
                                                        have q728 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q528) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q526) q588 q725
                                                          (Cash.Proof.left1 _ _ _ _ _ q726 q727)
                                                        have q729 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨163823616000, 0, 0⟩) (⟨163823616000, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q711) rfl
                                                        have q730 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨163823616000, 0, 0⟩) (⟨0, 327647232000, 0⟩) (@Cash.Proof.epsR ℝ q7 q724) (@Eq.refl Bool true)
                                                        let q731 := Cash.Proof.leaf ⟨0, 327647232000, 0⟩ q724
                                                        have q732 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨163823616000, 0, 0⟩ q711) q731
                                                        have q733 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q728)) (Cash.Proof.mulL _ _ _ _ _ _ q729 q730 q732)
                                                        have q734 := @Cash.Proof.cLeaf ℝ q7 q711 (⟨0, 163823616000, 0⟩) (⟨163823616000, 0, 0⟩) rfl
                                                        let q735 := Cash.Proof.node q707 q720
                                                        have q736 := Cash.Proof.left1 _ _ _ _ _ q734 (@Cash.Proof.azr ℝ q7 q735)
                                                        have q737 := Cash.Proof.right0 _ _ _ _ _ q736 (@Cash.Proof.aj ℝ q7 q735 q731)
                                                        have q738 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q735 q731) q708
                                                        have q739 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q723 q733 (Cash.Proof.left0 _ _ _ _ _ q737 q738)
                                                        let q740 := Cash.Proof.pre (Cash.L.Lg q326) 1 Cash.Proof.eps
                                                        have q741 := @Cash.Proof.aLeaf ℝ q7 q740 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        have q742 := @Cash.Proof.cLeaf ℝ q7 q740 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        let q743 := Cash.Proof.pre (Cash.L.Lg q324) 1 Cash.Proof.eps
                                                        let q744 := Cash.Proof.leaf ⟨1, 0, 0⟩ q743
                                                        have q745 := Cash.Proof.left1 _ _ _ _ _ q742 (@Cash.Proof.azr ℝ q7 q744)
                                                        have q746 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q326) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q324) q367 q741 q745
                                                        have q747 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨639936, 0, 0⟩) (⟨639936, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q743) (@Eq.refl Bool true)
                                                        have q748 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨639936, 0, 0⟩) (⟨0, 1279872, 0⟩) (@Cash.Proof.epsR ℝ q7 q740) (@Eq.refl Bool true)
                                                        let q749 := Cash.Proof.leaf ⟨639936, 0, 0⟩ q743
                                                        let q750 := Cash.Proof.leaf ⟨0, 1279872, 0⟩ q740
                                                        have q751 := Cash.Proof.mulL _ _ _ _ _ _ q747 q748 (@Cash.Proof.aj ℝ q7 q749 q750)
                                                        have q752 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q746)) q751
                                                        have q753 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q739 q752 (@Cash.Proof.both ℝ _ _ q708 q749 q750 _ _ _ (@Cash.Proof.left0 ℝ _ q735 q731 q749 _ _ (@Cash.Proof.aj ℝ _ q735 q749)
                                                          (@Cash.Proof.aj ℝ _ _ q731)) (@Cash.Proof.aj ℝ _ q708 q750) (@Cash.Proof.aj ℝ _ _ _))
                                                        have q754 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q699 q753 (@Cash.Proof.both ℝ _ q697 _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ q731 q697 _ _ (@Cash.Proof.aj ℝ _ q697 _)
                                                          (@Cash.Proof.aj ℝ _ _ q731)) (@Cash.Proof.right0 ℝ _ q708 q750 _ _ _ (@Cash.Proof.aj ℝ _ _ q708) (@Cash.Proof.aj ℝ _ _ q750)) (@Cash.Proof.aj ℝ _ _ _))
                                                        have q755 := @Cash.Proof.cLeaf ℝ q7 q411 (⟨0, 9999, 0⟩) (⟨9999, 0, 0⟩) rfl
                                                        have q756 := @Cash.Proof.right0 ℝ _ q707 q720 q454 Cash.Proof.z q720 q755 (@Cash.Proof.azl ℝ q7 q720)
                                                        let q757 := Cash.Proof.node q720 q749
                                                        have q758 := @Cash.Proof.right0 ℝ _ q735 q749 q454 q720 q757 q756 (@Cash.Proof.aj ℝ q7 q720 q749)
                                                        have q759 := Cash.Proof.right1 _ _ _ _ _ q758 (@Cash.Proof.aj ℝ q7 q697 q757)
                                                        let q760 := Cash.Proof.node q697 q757
                                                        have q761 := Cash.Proof.left1 _ _ _ _ _ q759 (@Cash.Proof.aj ℝ q7 q680 q760)
                                                        let q762 := Cash.Proof.node q649 q731
                                                        have q763 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q649 q731) (@Cash.Proof.aj ℝ q7 q633 q762)
                                                        let q764 := Cash.Proof.node q633 q762
                                                        have q765 := Cash.Proof.left1 _ _ _ _ _ q763 (@Cash.Proof.aj ℝ q7 q671 q764)
                                                        let q766 := Cash.Proof.node q680 q760
                                                        let q767 := Cash.Proof.node q671 q764
                                                        have q768 := Cash.Proof.both _ _ _ _ _ _ _ q761 q765 (@Cash.Proof.aj ℝ q7 q766 q767)
                                                        have q769 := @Cash.Proof.aLeaf ℝ q7 q300 (⟨0, 79992, 0⟩) (⟨0, 5119488, 0⟩) (⟨0, 5199480, 0⟩) rfl
                                                        let q770 := Cash.Proof.leaf ⟨0, 5199480, 0⟩ q300
                                                        let q771 := Cash.Proof.node q708 q684
                                                        have q772 := Cash.Proof.both _ _ _ _ _ _ _ q769 (@Cash.Proof.ajs ℝ q7 q684 q708) (@Cash.Proof.aj ℝ q7 q770 q771)
                                                        let q773 := Cash.Proof.node q770 q771
                                                        let q774 := Cash.Proof.node q626 q750
                                                        have q775 := Cash.Proof.both _ _ _ _ _ _ _ q772 (@Cash.Proof.aj ℝ q7 q626 q750) (@Cash.Proof.aj ℝ q7 q773 q774)
                                                        have q776 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q766 q767) (Cash.Proof.node q773 q774)
                                                        have q778 := @Cash.Proof.cLeaf ℝ q7 q248 (⟨0, 79992, 0⟩) (⟨79992, 0, 0⟩) rfl
                                                        have q779 := @Cash.Proof.right0 ℝ _ q398 q453 q258 Cash.Proof.z q453 q778 (@Cash.Proof.azl ℝ q7 q453)
                                                        let q780 := Cash.Proof.node q453 q482
                                                        have q781 := @Cash.Proof.right0 ℝ _ q457 q482 q258 q453 q780 q779 (@Cash.Proof.aj ℝ q7 q453 q482)
                                                        have q782 := Cash.Proof.right0 _ _ _ _ _ q781 (@Cash.Proof.aj ℝ q7 q780 q623)
                                                        let q783 := Cash.Proof.node q780 q623
                                                        have q784 := Cash.Proof.right0 _ _ _ _ _ q782 (@Cash.Proof.aj ℝ q7 q783 q661)
                                                        let q785 := Cash.Proof.node q783 q661
                                                        have q786 := Cash.Proof.right1 _ _ _ _ _ q784 (@Cash.Proof.aj ℝ q7 q679 q785)
                                                        let q787 := Cash.Proof.node q679 q785
                                                        have q788 := Cash.Proof.right0 _ _ _ _ _ q786 (@Cash.Proof.aj ℝ q7 q787 q760)
                                                        let q789 := Cash.Proof.node q787 q760
                                                        have q790 := Cash.Proof.left1 _ _ _ _ _ q788 (@Cash.Proof.aj ℝ q7 q262 q789)
                                                        let q791 := Cash.Proof.node q662 q226
                                                        have q792 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q7 q226 q662) (@Cash.Proof.aj ℝ q7 q791 q479)
                                                        let q793 := Cash.Proof.node q791 q479
                                                        have q794 := Cash.Proof.right0 _ _ _ _ _ q792 (@Cash.Proof.aj ℝ q7 q793 q764)
                                                        let q795 := Cash.Proof.node q262 q789
                                                        let q796 := Cash.Proof.node q793 q764
                                                        have q797 := Cash.Proof.both _ _ _ _ _ _ _ q790 q794 (@Cash.Proof.aj ℝ q7 q795 q796)
                                                        let q798 := Cash.Proof.node q240 q771
                                                        have q799 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q240 q771) (@Cash.Proof.aj ℝ q7 q770 q798)
                                                        have q800 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 24667888765543887600000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q750
                                                        let q801 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 24667888765543887600000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q750
                                                        have q802 := Cash.Proof.right1 _ _ _ _ _ q800 (@Cash.Proof.aj ℝ q7 q626 q801)
                                                        let q803 := Cash.Proof.node q770 q798
                                                        let q804 := Cash.Proof.node q626 q801
                                                        have q805 := Cash.Proof.both _ _ _ _ _ _ _ q799 q802 (@Cash.Proof.aj ℝ q7 q803 q804)
                                                        have q806 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q795 q796) (Cash.Proof.node q803 q804)
                                                        let q808 := Cash.Proof.pre (Cash.L.Lg q21) 1 Cash.Proof.eps
                                                        have q809 := @Cash.Proof.aLeaf ℝ q7 q808 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        have q810 := @Cash.Proof.cLeaf ℝ q7 q808 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        have q811 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q652)
                                                        have q812 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q21) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q19) q176 q809
                                                          (Cash.Proof.left1 _ _ _ _ _ q810 q811)
                                                        have q813 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q652) rfl
                                                        have q814 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (⟨0, 8, 0⟩) (@Cash.Proof.epsR ℝ q7 q808) (@Eq.refl Bool true)
                                                        let q815 := Cash.Proof.leaf ⟨4, 0, 0⟩ q652
                                                        let q816 := Cash.Proof.leaf ⟨0, 8, 0⟩ q808
                                                        have q817 := Cash.Proof.mulL _ _ _ _ _ _ q813 q814 (@Cash.Proof.aj ℝ q7 q815 q816)
                                                        have q818 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q812)) q817
                                                        let q820 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q268 781 Cash.Proof.eps)
                                                        let q821 := Cash.Proof.pre (Cash.L.Lg q820) 1 Cash.Proof.eps
                                                        let q822 := Cash.Proof.leaf ⟨1, 0, 0⟩ q821
                                                        let q823 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q268 780 Cash.Proof.eps)
                                                        let q824 := Cash.Proof.pre (Cash.L.Lg q823) 1 Cash.Proof.eps
                                                        let q825 := Cash.Proof.node q822 (Cash.Proof.node q502 (Cash.Proof.leaf ⟨0, 1, 0⟩ q824))
                                                        have q826 := Cash.Proof.preB q268 _ _ _ 780 1 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                                        have q827 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q826 rfl
                                                        let q828 := Cash.Proof.leaf ⟨1, 0, 0⟩ q824
                                                        have q829 := @Cash.Proof.cLeaf ℝ q7 q824 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q830 := Cash.Proof.both _ _ _ _ _ _ _ q508 q829 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q831 := Cash.Proof.left1 _ _ _ _ _ q830 (@Cash.Proof.azr ℝ q7 q822)
                                                        have q832 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q823) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q500)
                                                          (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q820) q827 (@Cash.Proof.ajs ℝ q7 q828 q507) q831
                                                        let q836 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q268 390 Cash.Proof.eps)
                                                        have q837 := Cash.Proof.preB q268 _ _ _ 195 195 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                                        have q838 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q837 rfl
                                                        have q840 := fun (q835 : Cash.L.D q836 6) => Cash.L.Product.conflict _ _ _ q838 _ _ _ (Cash.L.refute _ _ q616) (Cash.L.refute _ _ q616) q835 (@Eq.refl Bool true)
                                                        have q841 := Cash.Proof.preB q268 _ _ _ 390 390 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                                        have q842 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q841 rfl
                                                        have q844 := fun (q834 : Cash.L.D q823 6) => Cash.L.Product.conflict _ _ _ q842 _ _ _ (Cash.L.refute _ _ q840) (Cash.L.refute _ _ q840) q834 (@Eq.refl Bool true)
                                                        have q846 := fun (q833 : Cash.L.D q820 6) => Cash.L.Product.conflict _ _ _ q827 _ _ _ (Cash.L.refute _ _ q844) (Cash.L.refute _ _ q578) q833 rfl
                                                        have q847 := @Cash.L.weaken ℝ _ q820 1 3 rfl (Cash.L.refute _ _ q846)
                                                        have q848 := fun (q819 : Cash.L.D q825 3) => Cash.L.orClash _ _ _ _ q832 q847 q819
                                                        have q849 := @Cash.L.unpackD ℝ q7 q825 Cash.Proof.Kind.eq (Cash.L.refute _ _ q848)
                                                        have q850 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1279872000, 0, 0⟩) (⟨1279872000, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q821) (@Eq.refl Bool true)
                                                        have q851 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1279872000, 0, 0⟩) (⟨0, 1279872000, 0⟩) (@Cash.Proof.epsR ℝ q7 q501) rfl
                                                        have q852 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1279872000, 0, 0⟩) (⟨0, 1279872000, 0⟩) (@Cash.Proof.epsR ℝ q7 q824) rfl
                                                        have q853 := Cash.Proof.mulL _ _ _ _ _ _ q851 q852 (@Cash.Proof.aj ℝ _ _ _)
                                                        let q854 := Cash.Proof.leaf ⟨1279872000, 0, 0⟩ q821
                                                        let q855 := Cash.Proof.leaf ⟨0, 1279872000, 0⟩ q824
                                                        have q856 := @Cash.Proof.aj ℝ q7 q854 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1279872000, 0⟩ q501) q855)
                                                        have q857 := Cash.Proof.heqMul _ _ _ q849 (Cash.Proof.mulL _ _ _ _ _ _ q850 q853 q856)
                                                        have q858 := Cash.Proof.hadd _ _ _ _ _ q818 q857 (@Cash.Proof.both ℝ _ q815 q816 q854 _ _ _ _ (@Cash.Proof.aj ℝ _ q815 q854) (@Cash.Proof.right1 ℝ _ _ q855 q816 _ _
                                                          (@Cash.Proof.ajs ℝ _ q816 q855) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                        have q859 := @Cash.Proof.aLeaf ℝ q7 q495 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        have q860 := @Cash.Proof.cLeaf ℝ q7 q495 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        let q861 := Cash.Proof.pre (Cash.L.Lg q836) 1 Cash.Proof.eps
                                                        let q862 := Cash.Proof.leaf ⟨1, 0, 0⟩ q861
                                                        have q863 := Cash.Proof.left0 _ _ _ _ _ q860 (@Cash.Proof.azl ℝ q7 q862)
                                                        have q864 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q494) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q836) q838 q859 q863
                                                        have q865 := @Cash.Proof.cLeaf ℝ q7 q861 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q866 := Cash.Proof.both _ _ _ _ _ _ _ q860 q865 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q867 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q495) rfl
                                                        have q868 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q861) rfl
                                                        let q869 := Cash.Proof.leaf ⟨0, 1, 1⟩ q861
                                                        have q870 := Cash.Proof.mulL _ _ _ _ _ _ q867 q868 (@Cash.Proof.aj ℝ q7 q496 q869)
                                                        have q871 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl) q870 (Cash.L.negD _ _ 4 q866 (Cash.L.packD _ _ q864))
                                                        have q872 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node q496 q869) Cash.Proof.Kind.eq q871
                                                        have q873 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 5119488000, 0⟩) (⟨0, 5119488000, 0⟩) (@Cash.Proof.epsR ℝ q7 q495) rfl
                                                        have q874 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 5119488000, 0⟩) (⟨2559744000, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q861) rfl
                                                        let q875 := Cash.Proof.leaf ⟨0, 5119488000, 0⟩ q495
                                                        let q876 := Cash.Proof.leaf ⟨2559744000, 0, 0⟩ q861
                                                        have q877 := Cash.Proof.mulL _ _ _ _ _ _ q873 q874 (@Cash.Proof.aj ℝ q7 q875 q876)
                                                        let q879 := Cash.Proof.pre (Cash.L.Lg q318) 1 Cash.Proof.eps
                                                        let q880 := Cash.Proof.leaf ⟨1, 0, 0⟩ q879
                                                        let q881 := Cash.Proof.pre (Cash.L.Lg q320) 1 Cash.Proof.eps
                                                        let q882 := Cash.Proof.node (Cash.Proof.node q880 (Cash.Proof.leaf ⟨0, 1, 0⟩ q881)) q301
                                                        let q883 := Cash.Proof.leaf ⟨1, 0, 0⟩ q881
                                                        have q884 := @Cash.Proof.cLeaf ℝ q7 q881 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q885 := Cash.Proof.left1 _ _ _ _ _ q884 (@Cash.Proof.azr ℝ q7 q880)
                                                        have q886 := Cash.Proof.both _ _ _ _ _ _ _ q885 q308 (@Cash.Proof.azr ℝ q7 q880)
                                                        have q887 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q320) q303 (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q318) q379
                                                          (@Cash.Proof.aj ℝ q7 q883 q307) q886
                                                        have q888 := @Cash.L.weaken ℝ _ q318 1 3 rfl (Cash.L.refute _ _ q381)
                                                        have q889 := fun (q878 : Cash.L.D q882 3) => Cash.L.orClash _ _ _ _ q887 q888 q878
                                                        have q890 := @Cash.L.unpackD ℝ q7 q882 Cash.Proof.Kind.eq (Cash.L.refute _ _ q889)
                                                        have q891 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨319968, 0, 0⟩) (⟨0, 319968, 0⟩) (@Cash.Proof.epsR ℝ q7 q300) rfl
                                                        have q892 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨319968, 0, 0⟩) (⟨319968, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q879) (@Eq.refl Bool true)
                                                        have q893 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨319968, 0, 0⟩) (⟨0, 319968, 0⟩) (@Cash.Proof.epsR ℝ q7 q881) rfl
                                                        let q894 := Cash.Proof.leaf ⟨319968, 0, 0⟩ q879
                                                        let q895 := Cash.Proof.leaf ⟨0, 319968, 0⟩ q881
                                                        have q896 := Cash.Proof.mulL _ _ _ _ _ _ q892 q893 (@Cash.Proof.aj ℝ q7 q894 q895)
                                                        let q897 := Cash.Proof.leaf ⟨0, 319968, 0⟩ q300
                                                        have q898 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q894 q895) q897
                                                        have q899 := Cash.Proof.heqMul _ _ _ q890 (Cash.Proof.mulL _ _ _ _ _ _ q896 q891 q898)
                                                        let q901 := Cash.Proof.pre (Cash.L.Lg q516) 1 Cash.Proof.eps
                                                        let q902 := Cash.Proof.leaf ⟨1, 0, 0⟩ q901
                                                        let q903 := Cash.Proof.pre (Cash.L.Lg q518) 1 Cash.Proof.eps
                                                        let q904 := Cash.Proof.node q902 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q903) q502)
                                                        let q905 := Cash.Proof.leaf ⟨1, 0, 0⟩ q903
                                                        have q906 := @Cash.Proof.cLeaf ℝ q7 q903 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q907 := Cash.Proof.both _ _ _ _ _ _ _ q906 q508 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q908 := Cash.Proof.left1 _ _ _ _ _ q907 (@Cash.Proof.azr ℝ q7 q902)
                                                        have q909 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q518) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q500)
                                                          (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q516) q608 (@Cash.Proof.aj ℝ q7 q905 q507) q908
                                                        have q910 := @Cash.L.weaken ℝ _ q516 1 3 rfl (Cash.L.refute _ _ q610)
                                                        have q911 := fun (q900 : Cash.L.D q904 3) => Cash.L.orClash _ _ _ _ q909 q910 q900
                                                        have q912 := @Cash.L.unpackD ℝ q7 q904 Cash.Proof.Kind.eq (Cash.L.refute _ _ q911)
                                                        have q913 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10238976000, 0, 0⟩) (⟨10238976000, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q901) (@Eq.refl Bool true)
                                                        have q914 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10238976000, 0, 0⟩) (⟨0, 10238976000, 0⟩) (@Cash.Proof.epsR ℝ q7 q903) rfl
                                                        have q915 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10238976000, 0, 0⟩) (⟨0, 10238976000, 0⟩) (@Cash.Proof.epsR ℝ q7 q501) rfl
                                                        have q916 := Cash.Proof.mulL _ _ _ _ _ _ q914 q915 (@Cash.Proof.aj ℝ _ _ _)
                                                        let q917 := Cash.Proof.leaf ⟨10238976000, 0, 0⟩ q901
                                                        let q918 := Cash.Proof.leaf ⟨0, 10238976000, 0⟩ q903
                                                        let q919 := Cash.Proof.leaf ⟨0, 10238976000, 0⟩ q501
                                                        have q920 := @Cash.Proof.aj ℝ q7 q917 (Cash.Proof.node q918 q919)
                                                        have q921 := Cash.Proof.heqMul _ _ _ q912 (Cash.Proof.mulL _ _ _ _ _ _ q913 q916 q920)
                                                        have q922 := Cash.Proof.hadd _ _ _ _ _ q899 q921 (@Cash.Proof.both ℝ _ _ q897 q917 _ _ _ _ (@Cash.Proof.left0 ℝ _ q894 q895 q917 _ _ (@Cash.Proof.aj ℝ _ q894 q917)
                                                          (@Cash.Proof.aj ℝ _ _ q895)) (@Cash.Proof.right0 ℝ _ q918 q919 q897 _ _ (@Cash.Proof.aj ℝ _ q897 q918) (@Cash.Proof.aj ℝ _ _ q919)) (@Cash.Proof.aj ℝ _ _ _))
                                                        let q923 := Cash.Proof.node q894 q917
                                                        let q924 := Cash.Proof.node q876 q923
                                                        have q925 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q876 q923) (@Cash.Proof.aj ℝ q7 q924 q895)
                                                        let q926 := Cash.Proof.node q924 q895
                                                        have q927 := Cash.Proof.left1 _ _ _ _ _ q925 (@Cash.Proof.aj ℝ q7 q875 q926)
                                                        have q928 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q875 q926) (Cash.Proof.node (Cash.Proof.node q897 q918) q919)
                                                        have q929 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ q872 q877) q922 (Cash.Proof.right0 _ _ _ _ _ q927 q928)
                                                        have q930 := @Cash.Proof.aLeaf ℝ q7 q714 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        have q931 := @Cash.Proof.cLeaf ℝ q7 q714 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        let q932 := Cash.Proof.pre (Cash.L.Lg q522) 1 Cash.Proof.eps
                                                        let q933 := Cash.Proof.leaf ⟨1, 0, 0⟩ q932
                                                        have q934 := Cash.Proof.left0 _ _ _ _ _ q931 (@Cash.Proof.azl ℝ q7 q933)
                                                        have q935 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q524) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q522) q596 q930 q934
                                                        have q936 := @Cash.Proof.cLeaf ℝ q7 q932 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q937 := Cash.Proof.both _ _ _ _ _ _ _ q931 q936 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q938 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q714) rfl
                                                        have q939 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q932) rfl
                                                        let q940 := Cash.Proof.leaf ⟨0, 1, 1⟩ q932
                                                        have q941 := Cash.Proof.mulL _ _ _ _ _ _ q938 q939 (@Cash.Proof.aj ℝ q7 q715 q940)
                                                        have q942 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl) q941 (Cash.L.negD _ _ 4 q937 (Cash.L.packD _ _ q935))
                                                        have q943 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node q715 q940) Cash.Proof.Kind.eq q942
                                                        have q944 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 81911808000, 0⟩) (⟨0, 81911808000, 0⟩) (@Cash.Proof.epsR ℝ q7 q714) rfl
                                                        have q945 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 81911808000, 0⟩) (⟨40955904000, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q932) rfl
                                                        let q946 := Cash.Proof.leaf ⟨0, 81911808000, 0⟩ q714
                                                        let q947 := Cash.Proof.leaf ⟨40955904000, 0, 0⟩ q932
                                                        have q948 := Cash.Proof.mulL _ _ _ _ _ _ q944 q945 (@Cash.Proof.aj ℝ q7 q946 q947)
                                                        let q950 := Cash.Proof.node (Cash.Proof.node q692 (Cash.Proof.leaf ⟨0, 1, 0⟩ q216)) q307
                                                        have q951 := @Cash.Proof.cLeaf ℝ q7 q691 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        let q952 := Cash.Proof.leaf ⟨1, 0, 0⟩ q216
                                                        have q953 := Cash.Proof.left0 _ _ _ _ _ q951 (@Cash.Proof.azl ℝ q7 q952)
                                                        have q954 := Cash.Proof.both _ _ _ _ _ _ _ q953 q308 (@Cash.Proof.azr ℝ q7 q952)
                                                        have q955 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q330) q303 (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q212) q357
                                                          (@Cash.Proof.aj ℝ q7 q692 q307) q954
                                                        have q956 := @Cash.L.weaken ℝ _ q212 1 3 rfl (Cash.L.refute _ _ q359)
                                                        have q957 := @Cash.Proof.cLeaf ℝ q7 q300 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q958 := @Cash.Proof.cLeaf ℝ q7 q691 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q959 := @Cash.Proof.cLeaf ℝ q7 q216 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q960 := @Cash.Proof.both ℝ _ q692 (Cash.Proof.leaf ⟨0, 1, 0⟩ q216) (Cash.Proof.leaf ⟨0, 1, 0⟩ q691) q952 Cash.Proof.z Cash.Proof.z Cash.Proof.z q958 q959
                                                          (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q961 := Cash.Proof.both _ _ _ _ _ _ _ q960 q957 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q963 := fun (q949 : Cash.L.D q950 3) => Cash.L.orClash _ _ _ _ q955 q956 (Cash.L.negD _ _ _ q961 q949)
                                                        have q964 := @Cash.L.unpackD ℝ q7 q950 Cash.Proof.Kind.eq (Cash.L.refute _ _ q963)
                                                        have q965 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2559744, 0⟩) (⟨0, 2559744, 0⟩) (@Cash.Proof.epsR ℝ q7 q300) rfl
                                                        have q966 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2559744, 0⟩) (⟨0, 2559744, 0⟩) (@Cash.Proof.epsR ℝ q7 q691) rfl
                                                        have q967 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2559744, 0⟩) (⟨2559744, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q216) rfl
                                                        let q968 := Cash.Proof.leaf ⟨0, 2559744, 0⟩ q691
                                                        let q969 := Cash.Proof.leaf ⟨2559744, 0, 0⟩ q216
                                                        have q970 := Cash.Proof.mulL _ _ _ _ _ _ q966 q967 (@Cash.Proof.aj ℝ q7 q968 q969)
                                                        have q971 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q968 q969) (Cash.Proof.leaf ⟨0, 2559744, 0⟩ q300)
                                                        have q972 := Cash.Proof.heqMul _ _ _ q964 (Cash.Proof.mulL _ _ _ _ _ _ q970 q965 q971)
                                                        have q973 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q943 q948) q972 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ q946 q947 q968 q969 _ _ _
                                                          (@Cash.Proof.ajs ℝ _ q946 q968) (@Cash.Proof.aj ℝ _ q947 q969) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                        let q974 := Cash.Proof.node q968 q946
                                                        let q975 := Cash.Proof.node q947 q969
                                                        let q976 := Cash.Proof.node q924 q975
                                                        have q977 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q924 q975) (@Cash.Proof.aj ℝ q7 q976 q895)
                                                        let q978 := Cash.Proof.node q875 q974
                                                        let q979 := Cash.Proof.node q976 q895
                                                        have q980 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q875 q974) q977 (@Cash.Proof.aj ℝ q7 q978 q979)
                                                        have q981 := @Cash.Proof.aLeaf ℝ q7 q300 (⟨0, 319968, 0⟩) (⟨0, 2559744, 0⟩) (⟨0, 2879712, 0⟩) rfl
                                                        let q982 := Cash.Proof.leaf ⟨0, 2879712, 0⟩ q300
                                                        have q983 := Cash.Proof.left0 _ _ _ _ _ q981 (@Cash.Proof.aj ℝ q7 q982 q918)
                                                        let q984 := Cash.Proof.node q982 q918
                                                        have q985 := Cash.Proof.left0 _ _ _ _ _ q983 (@Cash.Proof.aj ℝ q7 q984 q919)
                                                        have q986 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q978 q979) (Cash.Proof.node q984 q919)
                                                        have q987 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q929 q973 (Cash.Proof.both _ _ _ _ _ _ _ q980 q985 q986)
                                                        let q988 := Cash.Proof.node q815 q854
                                                        let q989 := Cash.Proof.node q988 q976
                                                        have q990 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q988 q976) (@Cash.Proof.aj ℝ q7 q989 q895)
                                                        let q991 := Cash.Proof.node q989 q895
                                                        have q992 := Cash.Proof.right1 _ _ _ _ _ q990 (@Cash.Proof.aj ℝ q7 q978 q991)
                                                        have q993 := @Cash.Proof.aLeaf ℝ q7 q501 (⟨0, 1279872000, 0⟩) (⟨0, 10238976000, 0⟩) (⟨0, 11518848000, 0⟩) rfl
                                                        let q994 := Cash.Proof.leaf ⟨0, 11518848000, 0⟩ q501
                                                        let q995 := Cash.Proof.node q855 q816
                                                        have q996 := Cash.Proof.left0 _ _ _ _ _ q993 (@Cash.Proof.aj ℝ q7 q994 q995)
                                                        let q997 := Cash.Proof.node q994 q995
                                                        have q998 := Cash.Proof.right1 _ _ _ _ _ q996 (@Cash.Proof.aj ℝ q7 q984 q997)
                                                        have q999 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q978 q991) (Cash.Proof.node q984 q997)
                                                        have q1000 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q858 q987 (Cash.Proof.both _ _ _ _ _ _ _ q992 q998 q999)
                                                        let q1002 := Cash.Proof.pre (Cash.L.Lg q322) 1 Cash.Proof.eps
                                                        let q1003 := Cash.Proof.node (Cash.Proof.node q744 (Cash.Proof.leaf ⟨0, 1, 0⟩ q1002)) q307
                                                        have q1004 := @Cash.Proof.cLeaf ℝ q7 q743 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        let q1005 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1002
                                                        have q1006 := Cash.Proof.left0 _ _ _ _ _ q1004 (@Cash.Proof.azl ℝ q7 q1005)
                                                        have q1007 := Cash.Proof.both _ _ _ _ _ _ _ q1006 q308 (@Cash.Proof.azr ℝ q7 q1005)
                                                        have q1008 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q324) q303 (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q322) q371
                                                          (@Cash.Proof.aj ℝ q7 q744 q307) q1007
                                                        have q1009 := @Cash.L.weaken ℝ _ q322 1 3 rfl (Cash.L.refute _ _ q373)
                                                        have q1010 := @Cash.Proof.cLeaf ℝ q7 q743 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q1011 := @Cash.Proof.cLeaf ℝ q7 q1002 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q1012 := @Cash.Proof.both ℝ _ q744 (Cash.Proof.leaf ⟨0, 1, 0⟩ q1002) (Cash.Proof.leaf ⟨0, 1, 0⟩ q743) q1005 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1010 q1011
                                                          (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q1013 := Cash.Proof.both _ _ _ _ _ _ _ q1012 q957 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q1015 := fun (q1001 : Cash.L.D q1003 3) => Cash.L.orClash _ _ _ _ q1008 q1009 (Cash.L.negD _ _ _ q1013 q1001)
                                                        have q1016 := @Cash.L.unpackD ℝ q7 q1003 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1015)
                                                        have q1017 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 639936, 0⟩) (⟨0, 639936, 0⟩) (@Cash.Proof.epsR ℝ q7 q300) rfl
                                                        have q1018 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 639936, 0⟩) (⟨0, 639936, 0⟩) (@Cash.Proof.epsR ℝ q7 q743) rfl
                                                        have q1019 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 639936, 0⟩) (⟨639936, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q1002) rfl
                                                        let q1020 := Cash.Proof.leaf ⟨0, 639936, 0⟩ q743
                                                        let q1021 := Cash.Proof.leaf ⟨639936, 0, 0⟩ q1002
                                                        have q1022 := Cash.Proof.mulL _ _ _ _ _ _ q1018 q1019 (@Cash.Proof.aj ℝ q7 q1020 q1021)
                                                        have q1023 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q1020 q1021) (Cash.Proof.leaf ⟨0, 639936, 0⟩ q300)
                                                        have q1024 := Cash.Proof.heqMul _ _ _ q1016 (Cash.Proof.mulL _ _ _ _ _ _ q1022 q1017 q1023)
                                                        let q1025 := Cash.Proof.pre (Cash.L.Lg q27) 1 Cash.Proof.eps
                                                        have q1026 := @Cash.Proof.aLeaf ℝ q7 q1025 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        have q1027 := @Cash.Proof.cLeaf ℝ q7 q1025 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        have q1028 := @Cash.Proof.left1 ℝ _ q468 (Cash.Proof.leaf ⟨0, 2, 0⟩ q1025) (Cash.Proof.leaf ⟨2, 0, 0⟩ q1025) Cash.Proof.z q468 q1027 (@Cash.Proof.azr ℝ q7 q468)
                                                        have q1029 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q27) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q25) q168 q1026 q1028
                                                        have q1030 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q466) rfl
                                                        have q1031 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨16, 0, 0⟩) (⟨0, 32, 0⟩) (@Cash.Proof.epsR ℝ q7 q1025) (@Eq.refl Bool true)
                                                        let q1032 := Cash.Proof.leaf ⟨16, 0, 0⟩ q466
                                                        let q1033 := Cash.Proof.leaf ⟨0, 32, 0⟩ q1025
                                                        have q1034 := Cash.Proof.mulL _ _ _ _ _ _ q1030 q1031 (@Cash.Proof.aj ℝ q7 q1032 q1033)
                                                        have q1035 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1029)) q1034
                                                        have q1036 := Cash.Proof.hadd _ _ _ _ _ q1024 q1035 (@Cash.Proof.both ℝ _ _ _ q1032 q1033 _ _ _ (@Cash.Proof.left1 ℝ _ q1020 q1021 q1032 _ _ (@Cash.Proof.aj ℝ _ q1021 q1032)
                                                          (@Cash.Proof.aj ℝ _ q1020 _)) (@Cash.Proof.aj ℝ _ _ q1033) (@Cash.Proof.aj ℝ _ _ _))
                                                        let q1037 := Cash.Proof.node q946 q1020
                                                        have q1038 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q946 q1020) (@Cash.Proof.aj ℝ q7 q968 q1037)
                                                        let q1039 := Cash.Proof.node q968 q1037
                                                        have q1040 := Cash.Proof.left1 _ _ _ _ _ q1038 (@Cash.Proof.aj ℝ q7 q875 q1039)
                                                        let q1041 := Cash.Proof.node q1021 q1032
                                                        let q1042 := Cash.Proof.node q989 q1041
                                                        have q1043 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q989 q1041) (@Cash.Proof.aj ℝ q7 q1042 q895)
                                                        let q1044 := Cash.Proof.node q875 q1039
                                                        let q1045 := Cash.Proof.node q1042 q895
                                                        have q1046 := Cash.Proof.both _ _ _ _ _ _ _ q1040 q1043 (@Cash.Proof.aj ℝ q7 q1044 q1045)
                                                        have q1047 := @Cash.Proof.aLeaf ℝ q7 q300 (⟨0, 2879712, 0⟩) (⟨0, 639936, 0⟩) (⟨0, 3519648, 0⟩) rfl
                                                        let q1048 := Cash.Proof.leaf ⟨0, 3519648, 0⟩ q300
                                                        let q1049 := Cash.Proof.node q918 q1033
                                                        have q1050 := Cash.Proof.both _ _ _ _ _ _ _ q1047 (@Cash.Proof.aj ℝ q7 q918 q1033) (@Cash.Proof.aj ℝ q7 q1048 q1049)
                                                        let q1051 := Cash.Proof.node q1048 q1049
                                                        have q1052 := Cash.Proof.left0 _ _ _ _ _ q1050 (@Cash.Proof.aj ℝ q7 q1051 q997)
                                                        have q1053 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q1044 q1045) (Cash.Proof.node q1051 q997)
                                                        have q1054 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q1000 q1036 (Cash.Proof.both _ _ _ _ _ _ _ q1046 q1052 q1053)
                                                        let q1055 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q268 1562 Cash.Proof.eps)
                                                        let q1056 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q268 3124 Cash.Proof.eps)
                                                        have q1057 := Cash.Proof.preB q268 _ _ _ 1562 1562 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                                        have q1058 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1057 rfl
                                                        let q1059 := Cash.Proof.pre (Cash.L.Lg q1055) 1 Cash.Proof.eps
                                                        have q1060 := @Cash.Proof.aLeaf ℝ q7 q1059 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        have q1061 := @Cash.Proof.cLeaf ℝ q7 q1059 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        let q1062 := Cash.Proof.pre (Cash.L.Lg q1056) 1 Cash.Proof.eps
                                                        let q1063 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1062
                                                        have q1064 := Cash.Proof.left1 _ _ _ _ _ q1061 (@Cash.Proof.azr ℝ q7 q1063)
                                                        have q1065 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q1055) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q1056) q1058 q1060 q1064
                                                        have q1066 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨319968000, 0, 0⟩) (⟨319968000, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q1062) (@Eq.refl Bool true)
                                                        have q1067 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨319968000, 0, 0⟩) (⟨0, 639936000, 0⟩) (@Cash.Proof.epsR ℝ q7 q1059) (@Eq.refl Bool true)
                                                        let q1068 := Cash.Proof.leaf ⟨319968000, 0, 0⟩ q1062
                                                        let q1069 := Cash.Proof.leaf ⟨0, 639936000, 0⟩ q1059
                                                        have q1070 := Cash.Proof.mulL _ _ _ _ _ _ q1066 q1067 (@Cash.Proof.aj ℝ q7 q1068 q1069)
                                                        have q1071 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1065)) q1070
                                                        have q1072 := @Cash.Proof.aLeaf ℝ q7 q901 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        have q1073 := @Cash.Proof.cLeaf ℝ q7 q901 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        have q1074 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q901) q506 (Cash.Proof.leaf ⟨2, 0, 0⟩ q901) Cash.Proof.z q506 q1073 (@Cash.Proof.azl ℝ q7 q506)
                                                        have q1075 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q516) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q497) q612 q1072 q1074
                                                        have q1076 := @Cash.Proof.cLeaf ℝ q7 q498 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q1077 := Cash.Proof.both _ _ _ _ _ _ _ q1073 q1076 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q1078 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q901) rfl
                                                        have q1079 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q498) rfl
                                                        let q1080 := Cash.Proof.leaf ⟨0, 1, 1⟩ q498
                                                        have q1081 := Cash.Proof.mulL _ _ _ _ _ _ q1078 q1079 (@Cash.Proof.aj ℝ q7 q902 q1080)
                                                        have q1082 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl) q1081 (Cash.L.negD _ _ 4 q1077 (Cash.L.packD _ _ q1075))
                                                        have q1083 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node q902 q1080) Cash.Proof.Kind.eq q1082
                                                        have q1084 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 10238976000, 0⟩) (⟨0, 10238976000, 0⟩) (@Cash.Proof.epsR ℝ q7 q901) rfl
                                                        have q1085 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 10238976000, 0⟩) (⟨5119488000, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q498) rfl
                                                        let q1086 := Cash.Proof.leaf ⟨0, 10238976000, 0⟩ q901
                                                        let q1087 := Cash.Proof.leaf ⟨5119488000, 0, 0⟩ q498
                                                        have q1088 := Cash.Proof.mulL _ _ _ _ _ _ q1084 q1085 (@Cash.Proof.aj ℝ q7 q1086 q1087)
                                                        have q1090 := Cash.Proof.left1 _ _ _ _ _ q98 (@Cash.Proof.azr ℝ q7 q408)
                                                        have q1093 := fun (q1091 : Cash.L.D q406 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q406)
                                                          (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q410) q445 q447 _ _ 5 _ q1091 (Cash.L.refute _ _ q426) q444 (@Cash.L.topD ℝ q7 q412) rfl
                                                        have q1094 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q8 _ q50 _ _ (@Cash.Proof.normAtom ℝ q7 q8) (@Cash.Proof.normNeg ℝ _ _ q406 _
                                                          (@Cash.Proof.normAtom ℝ q7 q2.zmin) q440) (@Cash.Proof.ajs ℝ _ q50 _)) (And.left (And.right q68))
                                                        have q1095 := Cash.L.negD _ _ 5 (@Cash.Proof.both ℝ _ _ q50 q406 _ _ _ _ q442 q86 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) (Cash.L.packD _ _ q1094)
                                                        have q1097 := fun (q1089 : Cash.L.D (Cash.Proof.node q408 q101) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q406)
                                                          (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q50) (@Cash.Proof.left1 ℝ _ q406 _ q50 _ q406 q88 (@Cash.Proof.azr ℝ _ q406)) q1090 _ _ 6 _ (Cash.L.refute _ _ q1093)
                                                          (@Cash.L.topD ℝ q7 q50) q1095 q1089 rfl
                                                        have q1098 := @Cash.Proof.cLeaf ℝ q7 q407 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q1099 := Cash.Proof.both _ _ _ _ _ _ _ q1098 q98 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q1100 := Cash.L.negD _ _ _ q1099 (Cash.L.refute _ _ q1097)
                                                        have q1101 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q407) q95) Cash.Proof.Kind.ge q1100
                                                        have q1102 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨9999, 0, 0⟩) (⟨0, 9999, 0⟩) (@Cash.Proof.epsR ℝ q7 q407) rfl
                                                        have q1103 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨9999, 0, 0⟩) (⟨9999, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q94) rfl
                                                        have q1104 := Cash.Proof.mulL _ _ _ _ _ _ q1102 q1103 (@Cash.Proof.aj ℝ _ _ _)
                                                        have q1105 := Cash.Proof.hmul _ _ _ _ _ q1101 (@Cash.Proof.hpos ℝ q7 (⟨9999, 0, 0⟩) rfl) q1104
                                                        have q1106 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (Cash.Proof.heqMul _ _ _ q1083 q1088) q1105 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ q1086 q1087 _ _ _
                                                          (@Cash.Proof.aj ℝ _ q1087 _) (@Cash.Proof.aj ℝ _ q1086 _)) (@Cash.Proof.aj ℝ _ _ _))
                                                        have q1107 := @Cash.Proof.aLeaf ℝ q7 q1002 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        have q1108 := @Cash.Proof.cLeaf ℝ q7 q1002 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        have q1109 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q1002) q883 (Cash.Proof.leaf ⟨2, 0, 0⟩ q1002) Cash.Proof.z q883 q1108 (@Cash.Proof.azl ℝ q7 q883)
                                                        have q1110 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q322) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q320) q375 q1107 q1109
                                                        have q1111 := @Cash.Proof.cLeaf ℝ q7 q881 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q1112 := Cash.Proof.both _ _ _ _ _ _ _ q1108 q1111 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q1113 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q1002) rfl
                                                        have q1114 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q881) rfl
                                                        have q1115 := Cash.Proof.mulL _ _ _ _ _ _ q1113 q1114 (@Cash.Proof.aj ℝ _ q1005 _)
                                                        have q1116 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl) q1115 (Cash.L.negD _ _ 4 q1112 (Cash.L.packD _ _ q1110))
                                                        have q1117 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node q1005 (Cash.Proof.leaf ⟨0, 1, 1⟩ q881)) Cash.Proof.Kind.eq q1116
                                                        have q1118 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 639936, 0⟩) (⟨0, 639936, 0⟩) (@Cash.Proof.epsR ℝ q7 q1002) rfl
                                                        have q1119 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 639936, 0⟩) (⟨319968, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q881) rfl
                                                        have q1120 := Cash.Proof.mulL _ _ _ _ _ _ q1118 q1119 (@Cash.Proof.aj ℝ _ _ _)
                                                        have q1121 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q1106 (Cash.Proof.heqMul _ _ _ q1117 q1120) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ q1086 _ _ _ _ _ _
                                                          (@Cash.Proof.aj ℝ _ q1086 _) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                        let q1122 := Cash.Proof.node q1087 (Cash.Proof.leaf ⟨9999, 0, 0⟩ q94)
                                                        let q1123 := Cash.Proof.node q1122 (Cash.Proof.leaf ⟨319968, 0, 0⟩ q881)
                                                        let q1124 := Cash.Proof.leaf ⟨0, 639936, 0⟩ q1002
                                                        let q1125 := Cash.Proof.node q1086 q1124
                                                        let q1126 := Cash.Proof.node q1068 q1123
                                                        have q1127 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q1068 q1123) (@Cash.Proof.aj ℝ q7 q1125 q1126)
                                                        let q1128 := Cash.Proof.leaf ⟨0, 9999, 0⟩ q407
                                                        let q1129 := Cash.Proof.node q1125 q1126
                                                        have q1130 := Cash.Proof.right1 _ _ _ _ _ q1127 (@Cash.Proof.aj ℝ q7 q1128 q1129)
                                                        have q1131 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q1128 q1129) q1069
                                                        have q1132 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q1071 q1121 (Cash.Proof.left0 _ _ _ _ _ q1130 q1131)
                                                        have q1133 := @Cash.Proof.aLeaf ℝ q7 q879 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        have q1134 := @Cash.Proof.cLeaf ℝ q7 q879 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        have q1135 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q642)
                                                        have q1136 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q318) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q316) q383 q1133
                                                          (Cash.Proof.left0 _ _ _ _ _ q1134 q1135)
                                                        have q1137 := @Cash.Proof.cLeaf ℝ q7 q642 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q1138 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q879) (Cash.Proof.leaf ⟨1, 0, 0⟩ q642) (Cash.Proof.leaf ⟨2, 0, 0⟩ q879) (Cash.Proof.leaf
                                                          ⟨0, 1, 0⟩ q642) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1134 q1137 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q1139 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q879) rfl
                                                        have q1140 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q642) rfl
                                                        let q1141 := Cash.Proof.leaf ⟨0, 1, 1⟩ q642
                                                        have q1142 := Cash.Proof.mulL _ _ _ _ _ _ q1139 q1140 (@Cash.Proof.aj ℝ q7 q880 q1141)
                                                        have q1143 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl) q1142 (Cash.L.negD _ _ 4 q1138 (Cash.L.packD _ _ q1136))
                                                        have q1144 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node q880 q1141) Cash.Proof.Kind.eq q1143
                                                        have q1145 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 319968, 0⟩) (⟨0, 319968, 0⟩) (@Cash.Proof.epsR ℝ q7 q879) rfl
                                                        have q1146 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 319968, 0⟩) (⟨159984, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q642) rfl
                                                        let q1147 := Cash.Proof.leaf ⟨0, 319968, 0⟩ q879
                                                        let q1148 := Cash.Proof.leaf ⟨159984, 0, 0⟩ q642
                                                        have q1149 := Cash.Proof.mulL _ _ _ _ _ _ q1145 q1146 (@Cash.Proof.aj ℝ q7 q1147 q1148)
                                                        let q1151 := Cash.Proof.leaf ⟨1, 0, 0⟩ q724
                                                        let q1152 := Cash.Proof.pre (Cash.L.Lg q530) 1 Cash.Proof.eps
                                                        let q1153 := Cash.Proof.node q1151 (Cash.Proof.node q502 (Cash.Proof.leaf ⟨0, 1, 0⟩ q1152))
                                                        let q1154 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1152
                                                        have q1155 := @Cash.Proof.cLeaf ℝ q7 q1152 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q1156 := Cash.Proof.both _ _ _ _ _ _ _ q508 q1155 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q1157 := Cash.Proof.left1 _ _ _ _ _ q1156 (@Cash.Proof.azr ℝ q7 q1151)
                                                        have q1158 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q530) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q500)
                                                          (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q528) q584 (@Cash.Proof.ajs ℝ q7 q1154 q507) q1157
                                                        have q1159 := @Cash.L.weaken ℝ _ q528 1 3 rfl (Cash.L.refute _ _ q586)
                                                        have q1160 := fun (q1150 : Cash.L.D q1153 3) => Cash.L.orClash _ _ _ _ q1158 q1159 q1150
                                                        have q1161 := @Cash.L.unpackD ℝ q7 q1153 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1160)
                                                        have q1162 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨327647232000, 0, 0⟩) (⟨327647232000, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q724) rfl
                                                        have q1163 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨327647232000, 0, 0⟩) (⟨0, 327647232000, 0⟩) (@Cash.Proof.epsR ℝ q7 q501) rfl
                                                        have q1164 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨327647232000, 0, 0⟩) (⟨0, 327647232000, 0⟩) (@Cash.Proof.epsR ℝ q7 q1152) rfl
                                                        have q1165 := Cash.Proof.mulL _ _ _ _ _ _ q1163 q1164 (@Cash.Proof.aj ℝ _ _ _)
                                                        let q1166 := Cash.Proof.leaf ⟨327647232000, 0, 0⟩ q724
                                                        let q1167 := Cash.Proof.leaf ⟨0, 327647232000, 0⟩ q1152
                                                        let q1168 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 327647232000, 0⟩ q501) q1167
                                                        have q1169 := Cash.Proof.mulL _ _ _ _ _ _ q1162 q1165 (@Cash.Proof.aj ℝ q7 q1166 q1168)
                                                        have q1170 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q1144 q1149) (Cash.Proof.heqMul _ _ _ q1161 q1169) (@Cash.Proof.right0 ℝ _ q1166 q1168 _ _ _
                                                          (@Cash.Proof.left1 ℝ _ q1147 q1148 q1166 _ _ (@Cash.Proof.aj ℝ _ q1148 q1166) (@Cash.Proof.aj ℝ _ q1147 _)) (@Cash.Proof.aj ℝ _ _ q1168))
                                                        have q1171 := @Cash.Proof.epsL ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                        have q1172 := Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 0⟩) (⟨248776, 0, 0⟩) q1171 rfl
                                                        have q1173 := @Cash.Proof.epsL ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                        have q1174 := Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 0⟩) (⟨17857, 0, 0⟩) q1173 (@Eq.refl Bool true)
                                                        have q1175 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 248776, 0⟩) (⟨248776, 0, 0⟩) rfl
                                                        have q1176 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨17857, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                        have q1177 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q196 q541 (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q7 (⟨15625, 0, 0⟩) rfl) q1172 q1174
                                                          (Cash.Proof.left1 _ _ _ _ _ q1175 q1176) (@Eq.refl Bool true)
                                                        have q1178 := Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 0⟩) (⟨1, 0, 17856⟩) (⟨0, 248776, 17856⟩) q201 rfl
                                                        have q1179 := @Cash.Proof.epsR ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                        have q1180 := Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 17856⟩) (⟨1, 0, 0⟩) q1179 (@Eq.refl Bool true)
                                                        have q1181 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                                          ⟨0, 248776, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                        have q1182 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 17856⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q1180 q1178 q1181) (Cash.L.packD _ _ q1177)
                                                        have q1183 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                          (Cash.Proof.leaf ⟨0, 248776, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q1182
                                                        have q1184 := Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 17856⟩) (⟨999900000000, 0, 0⟩) (⟨0, 248751122400000000, 17856⟩) q201 rfl
                                                        have q1185 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨999900000000, 0, 0⟩) (⟨999900000000, 0, 0⟩) q1179 rfl
                                                        have q1186 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨999900000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                                          ⟨0, 248751122400000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                        have q1187 := Cash.Proof.hmul _ _ _ _ _ q1183 (@Cash.Proof.hpos ℝ q7 (⟨999900000000, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q1185 q1184 q1186)
                                                        have q1188 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q1170 q1187 (@Cash.Proof.both ℝ _ _ q1168 _ _ _ _ _ (@Cash.Proof.left1 ℝ _ q1147 _ _ _ _
                                                          (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ q1147 _)) (@Cash.Proof.aj ℝ _ q1168 _) (@Cash.Proof.aj ℝ _ _ _))
                                                        let q1189 := Cash.Proof.pre (Cash.L.Lg q47) 1 Cash.Proof.eps
                                                        have q1190 := @Cash.Proof.aLeaf ℝ q7 q1189 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        have q1191 := @Cash.Proof.cLeaf ℝ q7 q1189 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        let q1192 := Cash.Proof.pre (Cash.L.Lg q45) 1 Cash.Proof.eps
                                                        let q1193 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1192
                                                        have q1194 := Cash.Proof.left1 _ _ _ _ _ q1191 (@Cash.Proof.azr ℝ q7 q1193)
                                                        have q1195 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q47) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q45) q143 q1190 q1194
                                                        have q1196 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2048, 0, 0⟩) (⟨2048, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q1192) (@Eq.refl Bool true)
                                                        have q1197 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2048, 0, 0⟩) (⟨0, 4096, 0⟩) (@Cash.Proof.epsR ℝ q7 q1189) (@Eq.refl Bool true)
                                                        let q1198 := Cash.Proof.leaf ⟨2048, 0, 0⟩ q1192
                                                        let q1199 := Cash.Proof.leaf ⟨0, 4096, 0⟩ q1189
                                                        have q1200 := Cash.Proof.mulL _ _ _ _ _ _ q1196 q1197 (@Cash.Proof.aj ℝ q7 q1198 q1199)
                                                        have q1201 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1195)) q1200
                                                        have q1202 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q1188 q1201 (@Cash.Proof.both ℝ _ _ _ q1198 q1199 _ _ _ (@Cash.Proof.left1 ℝ _ q1147 _ q1198 _ _ (@Cash.Proof.aj ℝ _ _ q1198)
                                                          (@Cash.Proof.aj ℝ _ q1147 _)) (@Cash.Proof.ajs ℝ _ _ q1199) (@Cash.Proof.aj ℝ _ _ _))
                                                        let q1203 := Cash.Proof.node q1147 q1086
                                                        have q1204 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q7 q1086 q1147) (@Cash.Proof.aj ℝ q7 q1203 q1124)
                                                        let q1205 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.node q1148 q1166) (Cash.Proof.leaf ⟨999900000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                          ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q1198
                                                        let q1206 := Cash.Proof.node q1203 q1124
                                                        let q1207 := Cash.Proof.node q1126 q1205
                                                        have q1208 := Cash.Proof.both _ _ _ _ _ _ _ q1204 (@Cash.Proof.aj ℝ q7 q1126 q1205) (@Cash.Proof.aj ℝ q7 q1206 q1207)
                                                        let q1209 := Cash.Proof.node q1206 q1207
                                                        have q1210 := Cash.Proof.left1 _ _ _ _ _ q1208 (@Cash.Proof.aj ℝ q7 q1128 q1209)
                                                        let q1211 := Cash.Proof.node q1199 q1069
                                                        let q1212 := Cash.Proof.node q1168 (Cash.Proof.leaf ⟨0, 248751122400000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                        have q1213 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q7 q1069 q1199) (@Cash.Proof.aj ℝ q7 q1211 q1212)
                                                        have q1214 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q1128 q1209) (Cash.Proof.node q1211 q1212)
                                                        have q1215 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q1132 q1202 (Cash.Proof.both _ _ _ _ _ _ _ q1210 q1213 q1214)
                                                        have q1216 := @Cash.Proof.cLeaf ℝ q7 q879 (⟨319968, 0, 0⟩) (⟨0, 319968, 0⟩) rfl
                                                        have q1217 := @Cash.Proof.cLeaf ℝ q7 q901 (⟨10238976000, 0, 0⟩) (⟨0, 10238976000, 0⟩) rfl
                                                        have q1218 := @Cash.Proof.both ℝ _ q894 q917 q1147 q1086 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1216 q1217 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q1219 := @Cash.Proof.left1 ℝ _ q876 q923 q1203 Cash.Proof.z q876 q1218 (@Cash.Proof.azr ℝ q7 q876)
                                                        let q1220 := Cash.Proof.node q876 q975
                                                        have q1221 := @Cash.Proof.left0 ℝ _ q924 q975 q1203 q876 q1220 q1219 (@Cash.Proof.aj ℝ q7 q876 q975)
                                                        let q1222 := Cash.Proof.node q988 q1220
                                                        have q1223 := @Cash.Proof.left1 ℝ _ q988 q976 q1203 q1220 q1222 q1221 (@Cash.Proof.aj ℝ q7 q988 q1220)
                                                        have q1224 := @Cash.Proof.cLeaf ℝ q7 q1002 (⟨639936, 0, 0⟩) (⟨0, 639936, 0⟩) rfl
                                                        have q1225 := @Cash.Proof.left0 ℝ _ q1021 q1032 q1124 Cash.Proof.z q1032 q1224 (@Cash.Proof.azl ℝ q7 q1032)
                                                        have q1226 := @Cash.Proof.both ℝ _ q989 q1041 q1203 q1124 q1222 q1032 (Cash.Proof.node q1222 q1032) q1223 q1225 (@Cash.Proof.aj ℝ q7 q1222 q1032)
                                                        have q1227 := @Cash.Proof.cLeaf ℝ q7 q881 (⟨0, 319968, 0⟩) (⟨319968, 0, 0⟩) rfl
                                                        have q1228 := @Cash.Proof.right1 ℝ _ q1122 (Cash.Proof.leaf ⟨319968, 0, 0⟩ q881) q895 Cash.Proof.z q1122 q1227 (@Cash.Proof.azr ℝ q7 q1122)
                                                        have q1229 := Cash.Proof.right1 _ _ _ _ _ q1228 (@Cash.Proof.aj ℝ q7 q1068 q1122)
                                                        let q1230 := Cash.Proof.node q1068 q1122
                                                        have q1231 := Cash.Proof.right0 _ _ _ _ _ q1229 (@Cash.Proof.aj ℝ q7 q1230 q1205)
                                                        have q1232 := Cash.Proof.both _ _ _ _ _ _ _ q1226 q1231 (@Cash.Proof.aj ℝ _ _ _)
                                                        let q1233 := Cash.Proof.node q1128 q875
                                                        have q1234 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q7 q875 q1128) (@Cash.Proof.aj ℝ q7 q1233 q1039)
                                                        have q1235 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q1233 q1039) (Cash.Proof.node (Cash.Proof.node q1222 q1032) (Cash.Proof.node q1230 q1205))
                                                        let q1236 := Cash.Proof.node q1048 q1211
                                                        have q1237 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q1048 q1211) (@Cash.Proof.aj ℝ q7 q1236 q1049)
                                                        have q1238 := @Cash.Proof.aLeaf ℝ q7 q501 (⟨0, 11518848000, 0⟩) (⟨0, 327647232000, 0⟩) (⟨0, 339166080000, 0⟩) rfl
                                                        let q1239 := Cash.Proof.leaf ⟨0, 339166080000, 0⟩ q501
                                                        have q1240 := Cash.Proof.right0 _ _ _ _ _ q1238 (@Cash.Proof.aj ℝ q7 q1239 q1167)
                                                        have q1241 := @Cash.Proof.aj ℝ q7 q855 (Cash.Proof.leaf ⟨0, 248751122400000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                        let q1242 := Cash.Proof.node q855 (Cash.Proof.leaf ⟨0, 248751122400000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                        have q1243 := Cash.Proof.left0 _ _ _ _ _ q1241 (@Cash.Proof.aj ℝ q7 q1242 q816)
                                                        let q1244 := Cash.Proof.node q1239 q1167
                                                        let q1245 := Cash.Proof.node q1242 q816
                                                        have q1246 := Cash.Proof.both _ _ _ _ _ _ _ q1240 q1243 (@Cash.Proof.aj ℝ q7 q1244 q1245)
                                                        have q1247 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q1236 q1049) (Cash.Proof.node q1244 q1245)
                                                        have q1248 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q1234 q1232 q1235) (Cash.Proof.both _ _ _ _ _ _ _ q1237 q1246 q1247) (@Cash.Proof.aj ℝ _ _ _)
                                                        have q1249 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q1054 q1215 q1248
                                                        have q1250 := @Cash.Proof.cLeaf ℝ q7 q407 (⟨9999, 0, 0⟩) (⟨0, 9999, 0⟩) rfl
                                                        have q1251 := @Cash.Proof.left0 ℝ _ q453 q482 q1128 Cash.Proof.z q482 q1250 (@Cash.Proof.azl ℝ q7 q482)
                                                        have q1252 := @Cash.Proof.cLeaf ℝ q7 q495 (⟨5119488000, 0, 0⟩) (⟨0, 5119488000, 0⟩) rfl
                                                        have q1253 := @Cash.Proof.both ℝ _ q780 q623 q1128 q875 q482 Cash.Proof.z q482 q1251 q1252 (@Cash.Proof.azr ℝ q7 q482)
                                                        let q1254 := Cash.Proof.node q482 q661
                                                        have q1255 := @Cash.Proof.left0 ℝ _ q783 q661 q1233 q482 q1254 q1253 (@Cash.Proof.aj ℝ q7 q482 q661)
                                                        let q1256 := Cash.Proof.node q679 q1254
                                                        have q1257 := @Cash.Proof.left1 ℝ _ q679 q785 q1233 q1254 q1256 q1255 (@Cash.Proof.aj ℝ q7 q679 q1254)
                                                        have q1258 := @Cash.Proof.cLeaf ℝ q7 q691 (⟨2559744, 0, 0⟩) (⟨0, 2559744, 0⟩) rfl
                                                        have q1259 := @Cash.Proof.cLeaf ℝ q7 q714 (⟨81911808000, 0, 0⟩) (⟨0, 81911808000, 0⟩) rfl
                                                        have q1260 := @Cash.Proof.cLeaf ℝ q7 q743 (⟨639936, 0, 0⟩) (⟨0, 639936, 0⟩) rfl
                                                        have q1261 := @Cash.Proof.both ℝ _ q720 q749 q946 q1020 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1259 q1260 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q1262 := @Cash.Proof.both ℝ _ q697 q757 q968 q1037 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1258 q1261 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q1263 := @Cash.Proof.both ℝ _ q787 q760 q1233 q1039 q1256 Cash.Proof.z q1256 q1257 q1262 (@Cash.Proof.azr ℝ q7 q1256)
                                                        have q1264 := @Cash.Proof.left1 ℝ _ q262 q789 (Cash.Proof.node q1233 q1039) q1256 (Cash.Proof.node q262 q1256) q1263 (@Cash.Proof.aj ℝ q7 q262 q1256)
                                                        have q1265 := @Cash.Proof.cLeaf ℝ q7 q652 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                                        have q1266 := @Cash.Proof.right0 ℝ _ q815 q854 q662 Cash.Proof.z q854 q1265 (@Cash.Proof.azl ℝ q7 q854)
                                                        have q1267 := @Cash.Proof.cLeaf ℝ q7 q216 (⟨0, 2559744, 0⟩) (⟨2559744, 0, 0⟩) rfl
                                                        have q1268 := @Cash.Proof.right1 ℝ _ q947 q969 q226 Cash.Proof.z q947 q1267 (@Cash.Proof.azr ℝ q7 q947)
                                                        let q1269 := Cash.Proof.node q876 q947
                                                        have q1270 := @Cash.Proof.right1 ℝ _ q876 q975 q226 q947 q1269 q1268 (@Cash.Proof.aj ℝ q7 q876 q947)
                                                        have q1271 := Cash.Proof.both _ _ _ _ _ _ _ q1266 q1270 (@Cash.Proof.aj ℝ q7 q854 q1269)
                                                        have q1272 := @Cash.Proof.cLeaf ℝ q7 q466 (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) rfl
                                                        have q1273 := @Cash.Proof.azr ℝ q7 (Cash.Proof.node q854 q1269)
                                                        have q1274 := @Cash.Proof.cLeaf ℝ q7 q642 (⟨0, 159984, 0⟩) (⟨159984, 0, 0⟩) rfl
                                                        have q1275 := @Cash.Proof.cLeaf ℝ q7 q724 (⟨0, 327647232000, 0⟩) (⟨327647232000, 0, 0⟩) rfl
                                                        have q1276 := @Cash.Proof.both ℝ _ q649 q731 q1148 q1166 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1274 q1275 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q1277 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨999900000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                        have q1278 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨999900000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q1198
                                                        have q1279 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q1276 q1277) q1278
                                                        have q1280 := @Cash.Proof.cLeaf ℝ q7 q498 (⟨0, 5119488000, 0⟩) (⟨5119488000, 0, 0⟩) rfl
                                                        have q1281 := @Cash.Proof.aLeaf ℝ q7 q94 (⟨0, 16, 0⟩) (⟨9999, 0, 0⟩) (⟨9983, 0, 0⟩) rfl
                                                        have q1282 := Cash.Proof.both _ _ _ _ _ _ _ q1280 q1281 (@Cash.Proof.azl ℝ _ _)
                                                        let q1283 := Cash.Proof.leaf ⟨9983, 0, 0⟩ q94
                                                        have q1284 := Cash.Proof.right1 _ _ _ _ _ q1282 (@Cash.Proof.aj ℝ q7 q1068 q1283)
                                                        have q1285 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q1068 q1283) (Cash.Proof.node (Cash.Proof.leaf ⟨999900000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                          ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q1198)
                                                        have q1286 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q1271 q1272 q1273) (Cash.Proof.both _ _ _ _ _ _ _ q1284 q1279 q1285) (@Cash.Proof.aj ℝ _ _ _)
                                                        have q1287 := Cash.Proof.both _ _ _ _ _ _ _ q1264 q1286 (@Cash.Proof.aj ℝ _ _ _)
                                                        have q1288 := @Cash.Proof.aLeaf ℝ q7 q300 (⟨0, 5199480, 0⟩) (⟨0, 3519648, 0⟩) (⟨0, 8719128, 0⟩) rfl
                                                        let q1289 := Cash.Proof.leaf ⟨0, 8719128, 0⟩ q300
                                                        have q1290 := Cash.Proof.right0 _ _ _ _ _ q1288 (@Cash.Proof.aj ℝ q7 q1289 q1211)
                                                        let q1291 := Cash.Proof.node q1033 q708
                                                        have q1292 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q7 q708 q1033) (@Cash.Proof.aj ℝ q7 q1291 q684)
                                                        let q1293 := Cash.Proof.node q240 q918
                                                        let q1294 := Cash.Proof.node q1291 q684
                                                        have q1295 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q240 q918) q1292 (@Cash.Proof.aj ℝ q7 q1293 q1294)
                                                        have q1296 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q1289 q1211) (Cash.Proof.node q1293 q1294)
                                                        have q1297 := @Cash.Proof.aLeaf ℝ q7 q501 (⟨0, 5119488000, 0⟩) (⟨0, 339166080000, 0⟩) (⟨0, 344285568000, 0⟩) rfl
                                                        let q1298 := Cash.Proof.leaf ⟨0, 344285568000, 0⟩ q501
                                                        have q1299 := Cash.Proof.right0 _ _ _ _ _ q1297 (@Cash.Proof.aj ℝ q7 q1298 q1167)
                                                        have q1300 := @Cash.Proof.aLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 24667888765543887600000000, 17856⟩)
                                                          (⟨0, 248751122400000000, 17856⟩) (⟨0, 24667889014295010000000000, 17856⟩) rfl
                                                        have q1301 := @Cash.Proof.aj ℝ q7 q855 (Cash.Proof.leaf ⟨0, 24667889014295010000000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                        let q1302 := Cash.Proof.node q855 (Cash.Proof.leaf ⟨0, 24667889014295010000000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                        let q1303 := Cash.Proof.node q816 q750
                                                        have q1304 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q1300 q1301) (@Cash.Proof.ajs ℝ q7 q750 q816) (@Cash.Proof.aj ℝ q7 q1302 q1303)
                                                        have q1305 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q1298 q1167) (Cash.Proof.node q1302 q1303)
                                                        have q1306 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q1290 q1295 q1296) (Cash.Proof.both _ _ _ _ _ _ _ q1299 q1304 q1305) (@Cash.Proof.aj ℝ _ _ _)
                                                        have q1307 := Cash.Proof.both _ _ _ _ _ _ _ q1287 q1306 (@Cash.Proof.aj ℝ _ _ _)
                                                        let q1310 := Cash.Proof.pre q268 100000 Cash.Proof.eps
                                                        let q1311 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1310
                                                        let q1312 := Cash.Proof.pre (Cash.L.Lg q1311) 1 Cash.Proof.eps
                                                        let q1313 := Cash.Proof.node q307 (Cash.Proof.leaf ⟨0, 1, 0⟩ q1312)
                                                        let q1316 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q268 50000 Cash.Proof.eps)
                                                        let q1318 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q268 25000 Cash.Proof.eps)
                                                        let q1322 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q268 3125 Cash.Proof.eps)
                                                        have q1325 := Cash.Proof.preB q268 _ _ _ 781 781 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                                        have q1326 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1325 rfl
                                                        have q1328 := fun (q1324 : Cash.L.D q1055 6) => Cash.L.Product.conflict _ _ _ q1326 _ _ _ (Cash.L.refute _ _ q846) (Cash.L.refute _ _ q846) q1324 (@Eq.refl Bool true)
                                                        have q1330 := fun (q1323 : Cash.L.D q1056 6) => Cash.L.Product.conflict _ _ _ q1058 _ _ _ (Cash.L.refute _ _ q1328) (Cash.L.refute _ _ q1328) q1323 rfl
                                                        have q1331 := Cash.Proof.preB q268 _ _ _ 3124 1 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                                        have q1332 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1331 rfl
                                                        have q1334 := fun (q1321 : Cash.L.D q1322 6) => Cash.L.Product.conflict _ _ _ q1332 _ _ _ (Cash.L.refute _ _ q1330) (Cash.L.refute _ _ q578) q1321 (@Eq.refl Bool true)
                                                        have q1335 := Cash.Proof.preB q268 _ _ _ 3125 3125 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                                        have q1336 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1335 rfl
                                                        have q1338 := fun (q1320 : Cash.L.D q269 6) => Cash.L.Product.conflict _ _ _ q1336 _ _ _ (Cash.L.refute _ _ q1334) (Cash.L.refute _ _ q1334) q1320 (@Eq.refl Bool true)
                                                        have q1340 := fun (q1319 : Cash.L.D q270 6) => Cash.L.Product.conflict _ _ _ q272 _ _ _ (Cash.L.refute _ _ q1338) (Cash.L.refute _ _ q1338) q1319 rfl
                                                        have q1341 := Cash.Proof.preB q268 _ _ _ 12500 12500 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                                        have q1342 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1341 rfl
                                                        have q1344 := fun (q1317 : Cash.L.D q1318 6) => Cash.L.Product.conflict _ _ _ q1342 _ _ _ (Cash.L.refute _ _ q1340) (Cash.L.refute _ _ q1340) q1317 (@Eq.refl Bool true)
                                                        have q1345 := Cash.Proof.preB q268 _ _ _ 25000 25000 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                                        have q1346 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1345 rfl
                                                        have q1348 := fun (q1315 : Cash.L.D q1316 6) => Cash.L.Product.conflict _ _ _ q1346 _ _ _ (Cash.L.refute _ _ q1344) (Cash.L.refute _ _ q1344) q1315 (@Eq.refl Bool true)
                                                        have q1349 := Cash.Proof.preB q268 _ _ _ 50000 50000 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                                        have q1350 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1349 rfl
                                                        have q1352 := fun (q1314 : Cash.L.D q1311 6) => Cash.L.Product.conflict _ _ _ q1350 _ _ _ (Cash.L.refute _ _ q1348) (Cash.L.refute _ _ q1348) q1314 (@Eq.refl Bool true)
                                                        have q1353 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q7 q268)
                                                        have q1354 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1353 q580) (@Cash.Proof.normAtom ℝ q7 q268) q584
                                                        have q1355 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1354 q588) q592
                                                        have q1356 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1355 q596) q600
                                                        have q1357 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1356 q604) (@Cash.Proof.normAtom ℝ q7 q268) q608
                                                        have q1358 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1357 q612) (@Cash.Proof.normAtom ℝ q7 q268) q505
                                                        have q1359 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1358 q838) q842
                                                        have q1360 := Cash.Proof.powSucc _ _ _ _ _ q1359 (@Cash.Proof.normAtom ℝ q7 q268) q827
                                                        have q1361 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1360 q1326) q1058
                                                        have q1362 := Cash.Proof.powSucc _ _ _ _ _ q1361 (@Cash.Proof.normAtom ℝ q7 q268) q1332
                                                        have q1363 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1362 q1336) q272
                                                        have q1364 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1363 q1342) q1346
                                                        have q1365 := @Cash.Proof.cLeaf ℝ q7 q1310 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q1366 := @Cash.Proof.normNeg ℝ _ (q268 ^ 100000 :) q1311 (Cash.Proof.leaf ⟨0, 1, 0⟩ q1310) (Cash.Proof.powDouble _ _ _ _ q1364 q1350) q1365
                                                        have q1367 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q211) q1366 (@Cash.Proof.ajs ℝ _ q333 _)
                                                        have q1368 := And.left (And.right (And.right (Dial.geo t.toDial)))
                                                        have q1369 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q1367 q1368
                                                        have q1370 := @Cash.Proof.cLeaf ℝ q7 q1310 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q1371 := @Cash.Proof.cLeaf ℝ q7 q332 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q1372 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q1310) q333 q1311 (Cash.Proof.leaf ⟨0, 1, 0⟩ q332) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1370 q1371
                                                          (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q1373 := @Cash.Proof.cLeaf ℝ q7 q332 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q1374 := @Cash.Proof.left1 ℝ _ q1311 (Cash.Proof.leaf ⟨0, 1, 0⟩ q332) q333 Cash.Proof.z q1311 q1373 (@Cash.Proof.azr ℝ q7 q1311)
                                                        have q1375 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q1312)
                                                        have q1376 := @Cash.Proof.cLeaf ℝ q7 q1312 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q1377 := Cash.Proof.both _ _ _ _ _ _ _ q957 q1376 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q1379 := fun (q1309 : Cash.L.D q1313 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q1311) q303 q1374
                                                          (Cash.Proof.left0 _ _ _ _ _ q308 q1375) _ _ 6 1 (Cash.L.refute _ _ q1352) (@Cash.L.topD ℝ q7 q333) (Cash.L.negD _ _ 5 q1372 (Cash.L.packD _ _ q1369)) (Cash.L.negD _ _ _ q1377 q1309)
                                                          (@Eq.refl Bool true)
                                                        have q1380 := @Cash.L.unpackD ℝ q7 q1313 Cash.Proof.Kind.ge (Cash.L.refute _ _ q1379)
                                                        have q1381 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨9999000, 0, 0⟩) (⟨9999000, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q300) rfl
                                                        have q1382 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨9999000, 0, 0⟩) (⟨0, 9999000, 0⟩) (@Cash.Proof.epsR ℝ q7 q1312) rfl
                                                        have q1383 := Cash.Proof.mulL _ _ _ _ _ _ q1381 q1382 (@Cash.Proof.aj ℝ _ _ _)
                                                        have q1384 := Cash.Proof.hmul _ _ _ _ _ q1380 (@Cash.Proof.hpos ℝ q7 (⟨9999000, 0, 0⟩) rfl) q1383
                                                        let q1385 := Cash.Proof.pre (Cash.L.Lg q37) 1 Cash.Proof.eps
                                                        have q1386 := @Cash.Proof.aLeaf ℝ q7 q1385 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        have q1387 := @Cash.Proof.cLeaf ℝ q7 q1385 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        let q1388 := Cash.Proof.pre (Cash.L.Lg q35) 1 Cash.Proof.eps
                                                        let q1389 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1388
                                                        have q1390 := Cash.Proof.left1 _ _ _ _ _ q1387 (@Cash.Proof.azr ℝ q7 q1389)
                                                        have q1391 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q37) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q35) q156 q1386 q1390
                                                        have q1392 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨256, 0, 0⟩) (⟨256, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q1388) (@Eq.refl Bool true)
                                                        have q1393 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨256, 0, 0⟩) (⟨0, 512, 0⟩) (@Cash.Proof.epsR ℝ q7 q1385) (@Eq.refl Bool true)
                                                        let q1394 := Cash.Proof.leaf ⟨256, 0, 0⟩ q1388
                                                        let q1395 := Cash.Proof.leaf ⟨0, 512, 0⟩ q1385
                                                        have q1396 := Cash.Proof.mulL _ _ _ _ _ _ q1392 q1393 (@Cash.Proof.aj ℝ q7 q1394 q1395)
                                                        have q1397 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1391)) q1396
                                                        have q1398 := @Cash.Proof.aLeaf ℝ q7 q655 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        have q1399 := @Cash.Proof.cLeaf ℝ q7 q655 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        let q1400 := Cash.Proof.leaf ⟨0, 2, 0⟩ q655
                                                        have q1401 := @Cash.Proof.left0 ℝ _ q1400 q12 q661 Cash.Proof.z q12 q1399 (@Cash.Proof.azl ℝ q7 q12)
                                                        have q1402 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q17) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q10) q181 q1398 q1401
                                                        have q1403 := Cash.Proof.both _ _ _ _ _ _ _ q1399 q191 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q1404 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q655) rfl
                                                        have q1405 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q11) rfl
                                                        let q1406 := Cash.Proof.leaf ⟨0, 1, 1⟩ q11
                                                        have q1407 := Cash.Proof.mulL _ _ _ _ _ _ q1404 q1405 (@Cash.Proof.aj ℝ q7 q656 q1406)
                                                        have q1408 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl) q1407 (Cash.L.negD _ _ 4 q1403 (Cash.L.packD _ _ q1402))
                                                        have q1409 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node q656 q1406) Cash.Proof.Kind.eq q1408
                                                        have q1410 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q7 q655) rfl
                                                        have q1411 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q11) rfl
                                                        have q1412 := @Cash.Proof.mulL ℝ _ q656 q1406 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q1400 q12 (Cash.Proof.node q1400 q12) q1410 q1411 (@Cash.Proof.aj ℝ q7 q1400 q12)
                                                        have q1413 := Cash.Proof.hadd _ _ _ _ _ q1397 (Cash.Proof.heqMul _ _ _ q1409 q1412) (@Cash.Proof.right1 ℝ _ q1400 q12 _ _ _ (@Cash.Proof.left0 ℝ _ q1394 q1395 q12 _ _
                                                          (@Cash.Proof.aj ℝ _ q1394 q12) (@Cash.Proof.aj ℝ _ _ q1395)) (@Cash.Proof.aj ℝ _ q1400 _))
                                                        have q1414 := @Cash.Proof.aLeaf ℝ q7 q932 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        have q1415 := @Cash.Proof.cLeaf ℝ q7 q932 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        let q1416 := Cash.Proof.pre (Cash.L.Lg q520) 1 Cash.Proof.eps
                                                        let q1417 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1416
                                                        have q1418 := Cash.Proof.left0 _ _ _ _ _ q1415 (@Cash.Proof.azl ℝ q7 q1417)
                                                        have q1419 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q522) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q520) q600 q1414 q1418
                                                        have q1420 := @Cash.Proof.cLeaf ℝ q7 q1416 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q1421 := Cash.Proof.both _ _ _ _ _ _ _ q1415 q1420 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q1422 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q932) rfl
                                                        have q1423 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q1416) rfl
                                                        have q1424 := Cash.Proof.mulL _ _ _ _ _ _ q1422 q1423 (@Cash.Proof.aj ℝ _ q933 _)
                                                        have q1425 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl) q1424 (Cash.L.negD _ _ 4 q1421 (Cash.L.packD _ _ q1419))
                                                        have q1426 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node q933 (Cash.Proof.leaf ⟨0, 1, 1⟩ q1416)) Cash.Proof.Kind.eq q1425
                                                        have q1427 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 40955904000, 0⟩) (⟨0, 40955904000, 0⟩) (@Cash.Proof.epsR ℝ q7 q932) rfl
                                                        have q1428 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 40955904000, 0⟩) (⟨20477952000, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q1416) rfl
                                                        have q1429 := Cash.Proof.mulL _ _ _ _ _ _ q1427 q1428 (@Cash.Proof.aj ℝ _ _ _)
                                                        have q1430 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q1413 (Cash.Proof.heqMul _ _ _ q1426 q1429) (@Cash.Proof.both ℝ _ q1400 _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ q1400 _)
                                                          (@Cash.Proof.left0 ℝ _ _ q1395 _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ q1395)) (@Cash.Proof.aj ℝ _ _ _))
                                                        have q1431 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ q1384 q1430 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ q1395 _ _ _ (@Cash.Proof.aj ℝ _ _ _)
                                                          (@Cash.Proof.ajs ℝ _ _ q1395) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                        have q1432 := @Cash.Proof.aLeaf ℝ q7 q94 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        have q1433 := @Cash.Proof.cLeaf ℝ q7 q94 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        have q1434 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q1189)
                                                        have q1435 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q50) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q47) q141 q1432
                                                          (Cash.Proof.left0 _ _ _ _ _ q1433 q1434)
                                                        have q1436 := @Cash.Proof.cLeaf ℝ q7 q1189 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q1437 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q94) (Cash.Proof.leaf ⟨1, 0, 0⟩ q1189) (Cash.Proof.leaf ⟨2, 0, 0⟩ q94) (Cash.Proof.leaf
                                                          ⟨0, 1, 0⟩ q1189) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1433 q1436 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q1438 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q94) rfl
                                                        have q1439 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q1189) rfl
                                                        let q1440 := Cash.Proof.leaf ⟨0, 1, 1⟩ q1189
                                                        have q1441 := Cash.Proof.mulL _ _ _ _ _ _ q1438 q1439 (@Cash.Proof.aj ℝ q7 q95 q1440)
                                                        have q1442 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl) q1441 (Cash.L.negD _ _ 4 q1437 (Cash.L.packD _ _ q1435))
                                                        have q1443 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node q95 q1440) Cash.Proof.Kind.eq q1442
                                                        have q1444 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8192, 0⟩) (⟨0, 8192, 0⟩) (@Cash.Proof.epsR ℝ q7 q94) rfl
                                                        have q1445 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 8192, 0⟩) (⟨4096, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q1189) rfl
                                                        let q1446 := Cash.Proof.leaf ⟨0, 8192, 0⟩ q94
                                                        let q1447 := Cash.Proof.leaf ⟨4096, 0, 0⟩ q1189
                                                        have q1448 := Cash.Proof.mulL _ _ _ _ _ _ q1444 q1445 (@Cash.Proof.aj ℝ q7 q1446 q1447)
                                                        have q1449 := @Cash.Proof.aLeaf ℝ q7 q821 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        have q1450 := @Cash.Proof.cLeaf ℝ q7 q821 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        have q1451 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q1059)
                                                        have q1452 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q820) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q1055) q1326 q1449
                                                          (Cash.Proof.left0 _ _ _ _ _ q1450 q1451)
                                                        have q1453 := @Cash.Proof.cLeaf ℝ q7 q1059 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q1454 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q821) (Cash.Proof.leaf ⟨1, 0, 0⟩ q1059) (Cash.Proof.leaf ⟨2, 0, 0⟩ q821) (Cash.Proof.leaf
                                                          ⟨0, 1, 0⟩ q1059) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1450 q1453 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q1455 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q821) rfl
                                                        have q1456 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q1059) rfl
                                                        let q1457 := Cash.Proof.leaf ⟨0, 1, 1⟩ q1059
                                                        have q1458 := Cash.Proof.mulL _ _ _ _ _ _ q1455 q1456 (@Cash.Proof.aj ℝ q7 q822 q1457)
                                                        have q1459 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl) q1458 (Cash.L.negD _ _ 4 q1454 (Cash.L.packD _ _ q1452))
                                                        have q1460 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node q822 q1457) Cash.Proof.Kind.eq q1459
                                                        have q1461 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1279872000, 0⟩) (⟨0, 1279872000, 0⟩) (@Cash.Proof.epsR ℝ q7 q821) rfl
                                                        have q1462 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1279872000, 0⟩) (⟨639936000, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q1059) rfl
                                                        let q1463 := Cash.Proof.leaf ⟨0, 1279872000, 0⟩ q821
                                                        let q1464 := Cash.Proof.leaf ⟨639936000, 0, 0⟩ q1059
                                                        have q1465 := Cash.Proof.mulL _ _ _ _ _ _ q1461 q1462 (@Cash.Proof.aj ℝ q7 q1463 q1464)
                                                        have q1466 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q1443 q1448) (Cash.Proof.heqMul _ _ _ q1460 q1465) (@Cash.Proof.both ℝ _ q1446 q1447 q1463 q1464 _ _ _
                                                          (@Cash.Proof.ajs ℝ _ q1446 q1463) (@Cash.Proof.aj ℝ _ q1447 q1464) (@Cash.Proof.aj ℝ _ _ _))
                                                        let q1467 := Cash.Proof.leaf ⟨0, 40955904000, 0⟩ q932
                                                        let q1468 := Cash.Proof.node q1463 q1467
                                                        have q1469 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q7 q1467 q1463) (@Cash.Proof.aj ℝ q7 q1468 q1446)
                                                        let q1470 := Cash.Proof.node q1468 q1446
                                                        have q1471 := Cash.Proof.left1 _ _ _ _ _ q1469 (@Cash.Proof.aj ℝ q7 q1400 q1470)
                                                        let q1472 := Cash.Proof.leaf ⟨9999000, 0, 0⟩ q300
                                                        let q1473 := Cash.Proof.node q1394 q12
                                                        let q1474 := Cash.Proof.node q1472 (Cash.Proof.node q1473 (Cash.Proof.leaf ⟨20477952000, 0, 0⟩ q1416))
                                                        let q1475 := Cash.Proof.node q1447 q1464
                                                        let q1476 := Cash.Proof.node q1474 q1475
                                                        let q1477 := Cash.Proof.leaf ⟨0, 9999000, 0⟩ q1312
                                                        let q1478 := Cash.Proof.node q1395 q1477
                                                        have q1479 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q1474 q1475) (@Cash.Proof.aj ℝ q7 q1476 q1478)
                                                        have q1480 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q1400 q1470) (Cash.Proof.node q1476 q1478)
                                                        have q1481 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ q1431 q1466 (Cash.Proof.both _ _ _ _ _ _ _ q1471 q1479 q1480)
                                                        let q1482 := Cash.Proof.pre (Cash.L.Lg q33) 1 Cash.Proof.eps
                                                        have q1483 := @Cash.Proof.aLeaf ℝ q7 q1482 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        have q1484 := @Cash.Proof.cLeaf ℝ q7 q1482 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        have q1485 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q230)
                                                        have q1486 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q33) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q31) q161 q1483
                                                          (Cash.Proof.left1 _ _ _ _ _ q1484 q1485)
                                                        have q1487 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨128, 0, 0⟩) (⟨128, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q230) rfl
                                                        have q1488 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨128, 0, 0⟩) (⟨0, 256, 0⟩) (@Cash.Proof.epsR ℝ q7 q1482) (@Eq.refl Bool true)
                                                        let q1489 := Cash.Proof.leaf ⟨128, 0, 0⟩ q230
                                                        let q1490 := Cash.Proof.leaf ⟨0, 256, 0⟩ q1482
                                                        have q1491 := Cash.Proof.mulL _ _ _ _ _ _ q1487 q1488 (@Cash.Proof.aj ℝ q7 q1489 q1490)
                                                        have q1492 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1486)) q1491
                                                        have q1493 := @Cash.Proof.aLeaf ℝ q7 q1416 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        have q1494 := @Cash.Proof.cLeaf ℝ q7 q1416 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        have q1495 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q1416) q905 (Cash.Proof.leaf ⟨2, 0, 0⟩ q1416) Cash.Proof.z q905 q1494 (@Cash.Proof.azl ℝ q7 q905)
                                                        have q1496 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q520) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q518) q604 q1493 q1495
                                                        have q1497 := @Cash.Proof.cLeaf ℝ q7 q903 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q1498 := Cash.Proof.both _ _ _ _ _ _ _ q1494 q1497 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q1499 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q1416) rfl
                                                        have q1500 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q903) rfl
                                                        have q1501 := Cash.Proof.mulL _ _ _ _ _ _ q1499 q1500 (@Cash.Proof.aj ℝ _ q1417 _)
                                                        have q1502 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl) q1501 (Cash.L.negD _ _ 4 q1498 (Cash.L.packD _ _ q1496))
                                                        have q1503 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node q1417 (Cash.Proof.leaf ⟨0, 1, 1⟩ q903)) Cash.Proof.Kind.eq q1502
                                                        have q1504 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 20477952000, 0⟩) (⟨0, 20477952000, 0⟩) (@Cash.Proof.epsR ℝ q7 q1416) rfl
                                                        have q1505 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 20477952000, 0⟩) (⟨10238976000, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q903) rfl
                                                        have q1506 := Cash.Proof.mulL _ _ _ _ _ _ q1504 q1505 (@Cash.Proof.aj ℝ _ _ _)
                                                        have q1507 := Cash.Proof.hadd _ _ _ _ _ q1492 (Cash.Proof.heqMul _ _ _ q1503 q1506) (@Cash.Proof.left0 ℝ _ q1489 q1490 _ _ _ (@Cash.Proof.right1 ℝ _ _ _ q1489 _ _
                                                          (@Cash.Proof.aj ℝ _ q1489 _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ q1490))
                                                        let q1508 := Cash.Proof.pre (Cash.L.Lg q1318) 1 Cash.Proof.eps
                                                        have q1509 := @Cash.Proof.aLeaf ℝ q7 q1508 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        have q1510 := @Cash.Proof.cLeaf ℝ q7 q1508 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        let q1511 := Cash.Proof.pre (Cash.L.Lg q1316) 1 Cash.Proof.eps
                                                        let q1512 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1511
                                                        have q1513 := Cash.Proof.left1 _ _ _ _ _ q1510 (@Cash.Proof.azr ℝ q7 q1512)
                                                        have q1514 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q1318) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q1316) q1346 q1509 q1513
                                                        have q1515 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨19998000, 0, 0⟩) (⟨19998000, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q1511) (@Eq.refl Bool true)
                                                        have q1516 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨19998000, 0, 0⟩) (⟨0, 39996000, 0⟩) (@Cash.Proof.epsR ℝ q7 q1508) (@Eq.refl Bool true)
                                                        let q1517 := Cash.Proof.leaf ⟨19998000, 0, 0⟩ q1511
                                                        let q1518 := Cash.Proof.leaf ⟨0, 39996000, 0⟩ q1508
                                                        have q1519 := Cash.Proof.mulL _ _ _ _ _ _ q1515 q1516 (@Cash.Proof.aj ℝ q7 q1517 q1518)
                                                        have q1520 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1514)) q1519
                                                        have q1521 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q1507 q1520 (@Cash.Proof.both ℝ _ _ q1490 q1517 q1518 _ _ _ (@Cash.Proof.left1 ℝ _ _ _ q1517 _ _ (@Cash.Proof.aj ℝ _ _ q1517)
                                                          (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.ajs ℝ _ q1490 q1518) (@Cash.Proof.aj ℝ _ _ _))
                                                        have q1522 := @Cash.Proof.aLeaf ℝ q7 q233 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        have q1523 := @Cash.Proof.cLeaf ℝ q7 q233 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        have q1524 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q1025)
                                                        have q1525 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q29) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q27) q166 q1522
                                                          (Cash.Proof.left0 _ _ _ _ _ q1523 q1524)
                                                        have q1526 := @Cash.Proof.cLeaf ℝ q7 q1025 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q1527 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q233) (Cash.Proof.leaf ⟨1, 0, 0⟩ q1025) (Cash.Proof.leaf ⟨2, 0, 0⟩ q233) (Cash.Proof.leaf
                                                          ⟨0, 1, 0⟩ q1025) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1523 q1526 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q1528 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q233) rfl
                                                        have q1529 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q1025) rfl
                                                        let q1530 := Cash.Proof.leaf ⟨0, 1, 1⟩ q1025
                                                        have q1531 := Cash.Proof.mulL _ _ _ _ _ _ q1528 q1529 (@Cash.Proof.aj ℝ q7 q234 q1530)
                                                        have q1532 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl) q1531 (Cash.L.negD _ _ 4 q1527 (Cash.L.packD _ _ q1525))
                                                        have q1533 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node q234 q1530) Cash.Proof.Kind.eq q1532
                                                        have q1534 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 64, 0⟩) (⟨0, 64, 0⟩) (@Cash.Proof.epsR ℝ q7 q233) rfl
                                                        have q1535 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 64, 0⟩) (⟨32, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q1025) rfl
                                                        let q1536 := Cash.Proof.leaf ⟨0, 64, 0⟩ q233
                                                        let q1537 := Cash.Proof.leaf ⟨32, 0, 0⟩ q1025
                                                        have q1538 := Cash.Proof.mulL _ _ _ _ _ _ q1534 q1535 (@Cash.Proof.aj ℝ q7 q1536 q1537)
                                                        have q1539 := @Cash.Proof.aLeaf ℝ q7 q251 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        have q1540 := @Cash.Proof.cLeaf ℝ q7 q251 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        have q1541 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q700)
                                                        have q1542 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q245) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q415) q420 q1539
                                                          (Cash.Proof.left0 _ _ _ _ _ q1540 q1541)
                                                        have q1543 := @Cash.Proof.cLeaf ℝ q7 q700 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q1544 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q251) (Cash.Proof.leaf ⟨1, 0, 0⟩ q700) (Cash.Proof.leaf ⟨2, 0, 0⟩ q251) (Cash.Proof.leaf
                                                          ⟨0, 1, 0⟩ q700) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1540 q1543 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q1545 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q251) rfl
                                                        have q1546 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q700) rfl
                                                        let q1547 := Cash.Proof.leaf ⟨0, 1, 1⟩ q700
                                                        have q1548 := Cash.Proof.mulL _ _ _ _ _ _ q1545 q1546 (@Cash.Proof.aj ℝ q7 q252 q1547)
                                                        have q1549 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl) q1548 (Cash.L.negD _ _ 4 q1544 (Cash.L.packD _ _ q1542))
                                                        have q1550 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node q252 q1547) Cash.Proof.Kind.eq q1549
                                                        have q1551 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 39996, 0⟩) (⟨0, 39996, 0⟩) (@Cash.Proof.epsR ℝ q7 q251) rfl
                                                        have q1552 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 39996, 0⟩) (⟨19998, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q700) rfl
                                                        let q1553 := Cash.Proof.leaf ⟨0, 39996, 0⟩ q251
                                                        let q1554 := Cash.Proof.leaf ⟨19998, 0, 0⟩ q700
                                                        have q1555 := Cash.Proof.mulL _ _ _ _ _ _ q1551 q1552 (@Cash.Proof.aj ℝ q7 q1553 q1554)
                                                        have q1556 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q1533 q1538) (Cash.Proof.heqMul _ _ _ q1550 q1555) (@Cash.Proof.both ℝ _ q1536 q1537 q1553 q1554 _ _ _
                                                          (@Cash.Proof.aj ℝ _ q1536 q1553) (@Cash.Proof.aj ℝ _ q1537 q1554) (@Cash.Proof.aj ℝ _ _ _))
                                                        let q1558 := Cash.Proof.pre (Cash.L.Lg q41) 1 Cash.Proof.eps
                                                        let q1559 := Cash.Proof.pre (Cash.L.Lg q43) 1 Cash.Proof.eps
                                                        let q1560 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1559
                                                        let q1561 := Cash.Proof.node q95 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q1558) q1560)
                                                        have q1562 := @Cash.Proof.cLeaf ℝ q7 q1559 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        let q1563 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1558
                                                        have q1564 := Cash.Proof.left1 _ _ _ _ _ q1562 (@Cash.Proof.azr ℝ q7 q1563)
                                                        have q1565 := Cash.Proof.both _ _ _ _ _ _ _ q98 q1564 (@Cash.Proof.azl ℝ q7 q1563)
                                                        have q1566 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q43) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q50)
                                                          (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q41) q148 (@Cash.Proof.ajs ℝ q7 q1560 q95) q1565
                                                        have q1568 := @Cash.Proof.cLeaf ℝ q7 q94 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q1569 := @Cash.Proof.cLeaf ℝ q7 q1558 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q1570 := @Cash.Proof.cLeaf ℝ q7 q1559 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q1571 := Cash.Proof.both _ _ _ _ _ _ _ q1569 q1570 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q1572 := Cash.Proof.both _ _ _ _ _ _ _ q1568 q1571 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q1576 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1024, 0⟩) (⟨0, 1024, 0⟩) (@Cash.Proof.epsR ℝ q7 q94) rfl
                                                        have q1577 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1024, 0⟩) (⟨1024, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q1558) rfl
                                                        have q1578 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1024, 0⟩) (⟨0, 1024, 0⟩) (@Cash.Proof.epsR ℝ q7 q1559) rfl
                                                        have q1579 := Cash.Proof.mulL _ _ _ _ _ _ q1577 q1578 (@Cash.Proof.aj ℝ _ _ _)
                                                        let q1580 := Cash.Proof.leaf ⟨1024, 0, 0⟩ q1558
                                                        let q1581 := Cash.Proof.leaf ⟨0, 1024, 0⟩ q1559
                                                        have q1582 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 1024, 0⟩ q94) (Cash.Proof.node q1580 q1581)
                                                        let q1585 := Cash.Proof.pre (Cash.L.Lg q1322) 1 Cash.Proof.eps
                                                        have q1586 := @Cash.Proof.aLeaf ℝ q7 q1585 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        have q1587 := @Cash.Proof.cLeaf ℝ q7 q1585 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        have q1588 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q273)
                                                        have q1589 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q1322) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q269) q1336 q1586
                                                          (Cash.Proof.left1 _ _ _ _ _ q1587 q1588)
                                                        have q1590 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨159984000, 0, 0⟩) (⟨159984000, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q273) rfl
                                                        have q1591 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨159984000, 0, 0⟩) (⟨0, 319968000, 0⟩) (@Cash.Proof.epsR ℝ q7 q1585) (@Eq.refl Bool true)
                                                        let q1592 := Cash.Proof.leaf ⟨159984000, 0, 0⟩ q273
                                                        let q1593 := Cash.Proof.leaf ⟨0, 319968000, 0⟩ q1585
                                                        have q1594 := Cash.Proof.mulL _ _ _ _ _ _ q1590 q1591 (@Cash.Proof.aj ℝ q7 q1592 q1593)
                                                        have q1595 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1589)) q1594
                                                        let q1599 := Cash.Proof.leaf ⟨0, 1, 0⟩ q92
                                                        have q1602 := @Cash.Proof.aLeaf ℝ q7 q94 (⟨0, 1024, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1023, 0⟩) rfl
                                                        let q1603 := Cash.Proof.node q1536 q1553
                                                        let q1604 := Cash.Proof.node q1603 q1599
                                                        let q1605 := Cash.Proof.leaf ⟨0, 1023, 0⟩ q94
                                                        have q1606 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q1603 q1599) q1602 (@Cash.Proof.aj ℝ q7 q1604 q1605)
                                                        let q1607 := Cash.Proof.node q1537 q1554
                                                        let q1608 := Cash.Proof.node q1607 q1580
                                                        let q1609 := Cash.Proof.node q1608 q1592
                                                        let q1610 := Cash.Proof.node q1593 q1581
                                                        have q1611 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q1608 q1592) (@Cash.Proof.ajs ℝ q7 q1581 q1593) (@Cash.Proof.aj ℝ q7 q1609 q1610)
                                                        let q1612 := Cash.Proof.node q1604 q1605
                                                        have q1613 := @Cash.Proof.aj ℝ q7 q1612 (Cash.Proof.node q1609 q1610)
                                                        let q1615 := Cash.Proof.node q1489 (Cash.Proof.leaf ⟨10238976000, 0, 0⟩ q903)
                                                        let q1616 := Cash.Proof.node q1615 q1517
                                                        let q1617 := Cash.Proof.leaf ⟨0, 20477952000, 0⟩ q1416
                                                        let q1618 := Cash.Proof.node q1616 q1609
                                                        have q1619 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q1616 q1609) (@Cash.Proof.aj ℝ q7 q1617 q1618)
                                                        let q1620 := Cash.Proof.node q1518 q1593
                                                        have q1621 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q1518 q1593) (@Cash.Proof.aj ℝ q7 q1620 q1581)
                                                        let q1622 := Cash.Proof.node q1620 q1581
                                                        have q1623 := Cash.Proof.left0 _ _ _ _ _ q1621 (@Cash.Proof.aj ℝ q7 q1622 q1490)
                                                        let q1624 := Cash.Proof.node q1617 q1618
                                                        let q1625 := Cash.Proof.node q1622 q1490
                                                        have q1626 := Cash.Proof.both _ _ _ _ _ _ _ q1619 q1623 (@Cash.Proof.aj ℝ q7 q1624 q1625)
                                                        have q1627 := @Cash.Proof.aj ℝ q7 q1612 (Cash.Proof.node q1624 q1625)
                                                        have q1629 := @Cash.Proof.cLeaf ℝ q7 q1416 (⟨20477952000, 0, 0⟩) (⟨0, 20477952000, 0⟩) rfl
                                                        have q1630 := @Cash.Proof.left1 ℝ _ q1473 (Cash.Proof.leaf ⟨20477952000, 0, 0⟩ q1416) q1617 Cash.Proof.z q1473 q1629 (@Cash.Proof.azr ℝ q7 q1473)
                                                        have q1631 := Cash.Proof.left1 _ _ _ _ _ q1630 (@Cash.Proof.aj ℝ q7 q1472 q1473)
                                                        let q1632 := Cash.Proof.node q1472 q1473
                                                        have q1633 := Cash.Proof.left0 _ _ _ _ _ q1631 (@Cash.Proof.aj ℝ q7 q1632 q1475)
                                                        let q1634 := Cash.Proof.node q1632 q1475
                                                        have q1635 := Cash.Proof.right0 _ _ _ _ _ q1633 (@Cash.Proof.aj ℝ q7 q1634 q1618)
                                                        let q1636 := Cash.Proof.node q1395 q1581
                                                        have q1637 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q1395 q1581) (@Cash.Proof.aj ℝ q7 q1620 q1636)
                                                        let q1638 := Cash.Proof.node q1620 q1636
                                                        let q1639 := Cash.Proof.node q1490 q1477
                                                        have q1640 := Cash.Proof.both _ _ _ _ _ _ _ q1637 (@Cash.Proof.ajs ℝ q7 q1477 q1490) (@Cash.Proof.aj ℝ q7 q1638 q1639)
                                                        let q1641 := Cash.Proof.node q1634 q1618
                                                        let q1642 := Cash.Proof.node q1638 q1639
                                                        have q1643 := Cash.Proof.both _ _ _ _ _ _ _ q1635 q1640 (@Cash.Proof.aj ℝ q7 q1641 q1642)
                                                        let q1644 := Cash.Proof.node q1599 q1400
                                                        have q1645 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q7 q1400 q1599) (@Cash.Proof.aj ℝ q7 q1603 q1644)
                                                        have q1646 := @Cash.Proof.aLeaf ℝ q7 q94 (⟨0, 8192, 0⟩) (⟨0, 1023, 0⟩) (⟨0, 9215, 0⟩) rfl
                                                        let q1647 := Cash.Proof.leaf ⟨0, 9215, 0⟩ q94
                                                        have q1648 := Cash.Proof.left1 _ _ _ _ _ q1646 (@Cash.Proof.aj ℝ q7 q1468 q1647)
                                                        let q1649 := Cash.Proof.node q1603 q1644
                                                        let q1650 := Cash.Proof.node q1468 q1647
                                                        have q1651 := Cash.Proof.both _ _ _ _ _ _ _ q1645 q1648 (@Cash.Proof.aj ℝ q7 q1649 q1650)
                                                        have q1652 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q1649 q1650) (Cash.Proof.node q1641 q1642)
                                                        have q1654 := @Cash.Proof.aLeaf ℝ q7 q276 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        have q1655 := @Cash.Proof.cLeaf ℝ q7 q276 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        have q1656 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q1508)
                                                        have q1657 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q270) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q1318) q1342 q1654
                                                          (Cash.Proof.left0 _ _ _ _ _ q1655 q1656)
                                                        have q1658 := @Cash.Proof.cLeaf ℝ q7 q1508 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q1659 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q276) (Cash.Proof.leaf ⟨1, 0, 0⟩ q1508) (Cash.Proof.leaf ⟨2, 0, 0⟩ q276) (Cash.Proof.leaf
                                                          ⟨0, 1, 0⟩ q1508) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1655 q1658 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q1660 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q276) rfl
                                                        have q1661 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q1508) rfl
                                                        let q1662 := Cash.Proof.leaf ⟨0, 1, 1⟩ q1508
                                                        have q1663 := Cash.Proof.mulL _ _ _ _ _ _ q1660 q1661 (@Cash.Proof.aj ℝ q7 q277 q1662)
                                                        have q1664 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl) q1663 (Cash.L.negD _ _ 4 q1659 (Cash.L.packD _ _ q1657))
                                                        have q1665 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node q277 q1662) Cash.Proof.Kind.eq q1664
                                                        have q1666 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 79992000, 0⟩) (⟨0, 79992000, 0⟩) (@Cash.Proof.epsR ℝ q7 q276) rfl
                                                        have q1667 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 79992000, 0⟩) (⟨39996000, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q1508) rfl
                                                        let q1668 := Cash.Proof.leaf ⟨0, 79992000, 0⟩ q276
                                                        let q1669 := Cash.Proof.leaf ⟨39996000, 0, 0⟩ q1508
                                                        have q1670 := Cash.Proof.mulL _ _ _ _ _ _ q1666 q1667 (@Cash.Proof.aj ℝ q7 q1668 q1669)
                                                        have q1673 := fun (q1671 : Cash.L.D q572 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q500) q543 q545 q576 _ _ _ 2
                                                          (@Cash.L.topD ℝ q7 q500) q548 q567 (@Cash.L.negD ℝ _ q572 _ 1 q571 q1671) rfl
                                                        have q1674 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                          (Cash.Proof.node q507 (Cash.Proof.leaf ⟨0, 6, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))) Cash.Proof.Kind.ge
                                                          (Cash.L.negD _ _ _ q571 (Cash.L.refute _ _ q1673))
                                                        have q1675 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨999900000000, 0, 0⟩) (⟨0, 999900000000, 0⟩) q1179 rfl
                                                        have q1676 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨999900000000, 0, 0⟩) (⟨999900000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q501) rfl
                                                        have q1677 := Cash.Proof.mLeaf _ _ _ (⟨0, 6, 0⟩) (⟨999900000000, 0, 0⟩) (⟨0, 5999400000000, 0⟩) q201 rfl
                                                        have q1678 := Cash.Proof.mulL _ _ _ _ _ _ q1676 q1677 (@Cash.Proof.aj ℝ _ _ _)
                                                        have q1679 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 999900000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node
                                                          (Cash.Proof.leaf ⟨999900000000, 0, 0⟩ q501) (Cash.Proof.leaf ⟨0, 5999400000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                                        have q1680 := Cash.Proof.hmul _ _ _ _ _ q1674 (@Cash.Proof.hpos ℝ q7 (⟨999900000000, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q1675 q1678 q1679)
                                                        let q1682 := Cash.Proof.node q1063 (Cash.Proof.node q507 (Cash.Proof.leaf ⟨0, 1, 0⟩ q1585))
                                                        have q1683 := @Cash.Proof.cLeaf ℝ q7 q1062 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q1684 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q1585)
                                                        have q1685 := Cash.Proof.both _ _ _ _ _ _ _ q1683 (Cash.Proof.left0 _ _ _ _ _ q508 q1684) q1684
                                                        have q1686 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q1056) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q500)
                                                          (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q1322) q1332 (@Cash.Proof.aj ℝ q7 q1063 q507) q1685
                                                        have q1687 := @Cash.L.weaken ℝ _ q1322 1 3 rfl (Cash.L.refute _ _ q1334)
                                                        have q1688 := @Cash.Proof.cLeaf ℝ q7 q1062 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q1689 := @Cash.Proof.cLeaf ℝ q7 q501 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q1690 := @Cash.Proof.cLeaf ℝ q7 q1585 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q1691 := @Cash.Proof.both ℝ _ q507 (Cash.Proof.leaf ⟨0, 1, 0⟩ q1585) q502 (Cash.Proof.leaf ⟨1, 0, 0⟩ q1585) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1689 q1690
                                                          (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q1692 := Cash.Proof.both _ _ _ _ _ _ _ q1688 q1691 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q1694 := fun (q1681 : Cash.L.D q1682 3) => Cash.L.orClash _ _ _ _ q1686 q1687 (Cash.L.negD _ _ _ q1692 q1681)
                                                        have q1695 := @Cash.L.unpackD ℝ q7 q1682 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1694)
                                                        have q1696 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 319968000, 0⟩) (⟨0, 319968000, 0⟩) (@Cash.Proof.epsR ℝ q7 q1062) rfl
                                                        have q1697 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 319968000, 0⟩) (⟨0, 319968000, 0⟩) (@Cash.Proof.epsR ℝ q7 q501) rfl
                                                        have q1698 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 319968000, 0⟩) (⟨319968000, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q1585) rfl
                                                        let q1699 := Cash.Proof.leaf ⟨0, 319968000, 0⟩ q501
                                                        let q1700 := Cash.Proof.leaf ⟨319968000, 0, 0⟩ q1585
                                                        have q1701 := Cash.Proof.mulL _ _ _ _ _ _ q1697 q1698 (@Cash.Proof.aj ℝ q7 q1699 q1700)
                                                        let q1702 := Cash.Proof.leaf ⟨0, 319968000, 0⟩ q1062
                                                        have q1703 := @Cash.Proof.aj ℝ q7 q1702 (Cash.Proof.node q1699 q1700)
                                                        have q1704 := Cash.Proof.heqMul _ _ _ q1695 (Cash.Proof.mulL _ _ _ _ _ _ q1696 q1701 q1703)
                                                        have q1705 := @Cash.Proof.aLeaf ℝ q7 q501 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        have q1706 := @Cash.Proof.cLeaf ℝ q7 q501 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        have q1707 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q501) q1154 (Cash.Proof.leaf ⟨2, 0, 0⟩ q501) Cash.Proof.z q1154 q1706 (@Cash.Proof.azl ℝ q7 q1154)
                                                        have q1708 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q500) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q530) q580 q1705 q1707
                                                        have q1709 := @Cash.Proof.cLeaf ℝ q7 q1152 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q1710 := Cash.Proof.both _ _ _ _ _ _ _ q1706 q1709 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q1711 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q501) rfl
                                                        have q1712 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q1152) rfl
                                                        have q1713 := Cash.Proof.mulL _ _ _ _ _ _ q1711 q1712 (@Cash.Proof.aj ℝ _ q507 _)
                                                        have q1714 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl) q1713 (Cash.L.negD _ _ 4 q1710 (Cash.L.packD _ _ q1708))
                                                        have q1715 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node q507 (Cash.Proof.leaf ⟨0, 1, 1⟩ q1152)) Cash.Proof.Kind.eq q1714
                                                        have q1716 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 655294464000, 0⟩) (⟨0, 655294464000, 0⟩) (@Cash.Proof.epsR ℝ q7 q501) rfl
                                                        have q1717 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 655294464000, 0⟩) (⟨327647232000, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q1152) rfl
                                                        have q1718 := Cash.Proof.mulL _ _ _ _ _ _ q1716 q1717 (@Cash.Proof.aj ℝ _ _ _)
                                                        have q1719 := @Cash.Proof.aLeaf ℝ q7 q501 (⟨0, 319968000, 0⟩) (⟨0, 655294464000, 0⟩) (⟨0, 655614432000, 0⟩) rfl
                                                        let q1720 := Cash.Proof.leaf ⟨327647232000, 0, 0⟩ q1152
                                                        let q1721 := Cash.Proof.leaf ⟨0, 655614432000, 0⟩ q501
                                                        let q1722 := Cash.Proof.node q1700 q1720
                                                        have q1723 := Cash.Proof.both _ _ _ _ _ _ _ q1719 (@Cash.Proof.aj ℝ q7 q1700 q1720) (@Cash.Proof.aj ℝ q7 q1721 q1722)
                                                        have q1724 := @Cash.Proof.aj ℝ q7 q1702 (Cash.Proof.node q1721 q1722)
                                                        have q1725 := Cash.Proof.hadd _ _ _ _ _ q1704 (Cash.Proof.heqMul _ _ _ q1715 q1718) (Cash.Proof.left1 _ _ _ _ _ q1723 q1724)
                                                        have q1726 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.leaf ⟨0, 999900000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q1702
                                                        have q1727 := @Cash.Proof.aLeaf ℝ q7 q501 (⟨999900000000, 0, 0⟩) (⟨0, 655614432000, 0⟩) (⟨344285568000, 0, 0⟩) rfl
                                                        let q1728 := Cash.Proof.leaf ⟨344285568000, 0, 0⟩ q501
                                                        have q1729 := Cash.Proof.right0 _ _ _ _ _ q1727 (@Cash.Proof.aj ℝ q7 q1728 q1722)
                                                        let q1730 := Cash.Proof.node q1728 q1722
                                                        have q1731 := @Cash.Proof.aj ℝ q7 q1730 (Cash.Proof.leaf ⟨0, 5999400000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                        have q1732 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q1702 (Cash.Proof.leaf ⟨0, 999900000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                          ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.node q1730 (Cash.Proof.leaf ⟨0, 5999400000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                          ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                                        have q1733 := Cash.Proof.both _ _ _ _ _ _ _ q1726 (Cash.Proof.left0 _ _ _ _ _ q1729 q1731) q1732
                                                        have q1734 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ q1680 q1725 q1733
                                                        have q1735 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (Cash.Proof.heqMul _ _ _ q1665 q1670) q1734 (@Cash.Proof.both ℝ _ q1668 q1669 _ _ _ _ _ (@Cash.Proof.aj ℝ _ q1668 _)
                                                          (@Cash.Proof.right0 ℝ _ q1730 _ q1669 _ _ (@Cash.Proof.aj ℝ _ q1669 q1730) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                        let q1737 := Cash.Proof.pre (Cash.L.Lg q39) 1 Cash.Proof.eps
                                                        let q1738 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1737
                                                        let q1739 := Cash.Proof.node q95 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q1385) q1738)
                                                        have q1740 := @Cash.Proof.cLeaf ℝ q7 q1737 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        let q1741 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1385
                                                        have q1742 := Cash.Proof.left1 _ _ _ _ _ q1740 (@Cash.Proof.azr ℝ q7 q1741)
                                                        have q1743 := Cash.Proof.both _ _ _ _ _ _ _ q98 q1742 (@Cash.Proof.azl ℝ q7 q1741)
                                                        have q1744 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q39) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q50)
                                                          (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q37) q153 (@Cash.Proof.ajs ℝ q7 q1738 q95) q1743
                                                        have q1746 := @Cash.Proof.cLeaf ℝ q7 q1385 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q1747 := @Cash.Proof.cLeaf ℝ q7 q1737 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q1748 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q1385) q1738 q1741 (Cash.Proof.leaf ⟨0, 1, 0⟩ q1737) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1746 q1747
                                                          (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q1749 := Cash.Proof.both _ _ _ _ _ _ _ q1568 q1748 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q1753 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 512, 0⟩) (⟨0, 512, 0⟩) (@Cash.Proof.epsR ℝ q7 q94) rfl
                                                        have q1754 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 512, 0⟩) (⟨512, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q1385) rfl
                                                        have q1755 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 512, 0⟩) (⟨0, 512, 0⟩) (@Cash.Proof.epsR ℝ q7 q1737) rfl
                                                        let q1756 := Cash.Proof.leaf ⟨512, 0, 0⟩ q1385
                                                        let q1757 := Cash.Proof.leaf ⟨0, 512, 0⟩ q1737
                                                        have q1758 := Cash.Proof.mulL _ _ _ _ _ _ q1754 q1755 (@Cash.Proof.aj ℝ q7 q1756 q1757)
                                                        let q1759 := Cash.Proof.leaf ⟨0, 512, 0⟩ q94
                                                        have q1760 := @Cash.Proof.aj ℝ q7 q1759 (Cash.Proof.node q1756 q1757)
                                                        have q1762 := @Cash.Proof.aLeaf ℝ q7 q1192 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        have q1763 := @Cash.Proof.cLeaf ℝ q7 q1192 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        have q1764 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q1192) q1560 (Cash.Proof.leaf ⟨2, 0, 0⟩ q1192) Cash.Proof.z q1560 q1763 (@Cash.Proof.azl ℝ q7 q1560)
                                                        have q1765 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q45) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q43) q146 q1762 q1764
                                                        have q1766 := Cash.Proof.both _ _ _ _ _ _ _ q1763 q1570 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q1767 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q1192) rfl
                                                        have q1768 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q1559) rfl
                                                        let q1769 := Cash.Proof.leaf ⟨0, 1, 1⟩ q1559
                                                        have q1770 := Cash.Proof.mulL _ _ _ _ _ _ q1767 q1768 (@Cash.Proof.aj ℝ q7 q1193 q1769)
                                                        have q1771 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl) q1770 (Cash.L.negD _ _ 4 q1766 (Cash.L.packD _ _ q1765))
                                                        have q1772 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node q1193 q1769) Cash.Proof.Kind.eq q1771
                                                        have q1773 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2048, 0⟩) (⟨0, 2048, 0⟩) (@Cash.Proof.epsR ℝ q7 q1192) rfl
                                                        have q1774 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2048, 0⟩) (⟨1024, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q1559) rfl
                                                        let q1775 := Cash.Proof.leaf ⟨0, 2048, 0⟩ q1192
                                                        let q1776 := Cash.Proof.leaf ⟨1024, 0, 0⟩ q1559
                                                        have q1777 := Cash.Proof.mulL _ _ _ _ _ _ q1773 q1774 (@Cash.Proof.aj ℝ q7 q1775 q1776)
                                                        have q1779 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 999900000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q1775
                                                        let q1780 := Cash.Proof.node q1702 q1759
                                                        let q1781 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 999900000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q1775
                                                        have q1782 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q1702 q1759) q1779 (@Cash.Proof.aj ℝ q7 q1780 q1781)
                                                        let q1783 := Cash.Proof.node q1780 q1781
                                                        have q1784 := Cash.Proof.left1 _ _ _ _ _ q1782 (@Cash.Proof.aj ℝ q7 q1668 q1783)
                                                        let q1785 := Cash.Proof.node q1669 q1730
                                                        let q1786 := Cash.Proof.node q1756 q1776
                                                        have q1787 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 5999400000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q1757
                                                        let q1788 := Cash.Proof.node q1785 q1786
                                                        let q1789 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 5999400000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q1757
                                                        have q1790 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q1785 q1786) q1787 (@Cash.Proof.aj ℝ q7 q1788 q1789)
                                                        have q1791 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q1668 q1783) (Cash.Proof.node q1788 q1789)
                                                        have q1793 := @Cash.Proof.aLeaf ℝ q7 q861 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        have q1794 := @Cash.Proof.cLeaf ℝ q7 q861 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        have q1795 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q861) q828 (Cash.Proof.leaf ⟨2, 0, 0⟩ q861) Cash.Proof.z q828 q1794 (@Cash.Proof.azl ℝ q7 q828)
                                                        have q1796 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q836) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q823) q842 q1793 q1795
                                                        have q1797 := @Cash.Proof.cLeaf ℝ q7 q824 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q1798 := Cash.Proof.both _ _ _ _ _ _ _ q1794 q1797 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q1799 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q861) rfl
                                                        have q1800 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q824) rfl
                                                        have q1801 := Cash.Proof.mulL _ _ _ _ _ _ q1799 q1800 (@Cash.Proof.aj ℝ _ q862 _)
                                                        have q1802 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl) q1801 (Cash.L.negD _ _ 4 q1798 (Cash.L.packD _ _ q1796))
                                                        have q1803 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node q862 (Cash.Proof.leaf ⟨0, 1, 1⟩ q824)) Cash.Proof.Kind.eq q1802
                                                        have q1804 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2559744000, 0⟩) (⟨0, 2559744000, 0⟩) (@Cash.Proof.epsR ℝ q7 q861) rfl
                                                        have q1805 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2559744000, 0⟩) (⟨1279872000, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q824) rfl
                                                        have q1806 := Cash.Proof.mulL _ _ _ _ _ _ q1804 q1805 (@Cash.Proof.aj ℝ _ _ _)
                                                        let q1808 := Cash.Proof.node q95 (Cash.Proof.node q1389 (Cash.Proof.leaf ⟨0, 1, 0⟩ q1482))
                                                        have q1809 := @Cash.Proof.cLeaf ℝ q7 q1388 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q1810 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q1482)
                                                        have q1811 := Cash.Proof.both _ _ _ _ _ _ _ q98 (Cash.Proof.left0 _ _ _ _ _ q1809 q1810) q1810
                                                        have q1812 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q35) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q50)
                                                          (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q33) q158 (@Cash.Proof.ajs ℝ q7 q1389 q95) q1811
                                                        have q1814 := @Cash.Proof.cLeaf ℝ q7 q1388 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q1815 := @Cash.Proof.cLeaf ℝ q7 q1482 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q1816 := @Cash.Proof.both ℝ _ q1389 (Cash.Proof.leaf ⟨0, 1, 0⟩ q1482) (Cash.Proof.leaf ⟨0, 1, 0⟩ q1388) (Cash.Proof.leaf
                                                          ⟨1, 0, 0⟩ q1482) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1814 q1815 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q1817 := Cash.Proof.both _ _ _ _ _ _ _ q1568 q1816 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q1821 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 256, 0⟩) (⟨0, 256, 0⟩) (@Cash.Proof.epsR ℝ q7 q94) rfl
                                                        have q1822 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 256, 0⟩) (⟨0, 256, 0⟩) (@Cash.Proof.epsR ℝ q7 q1388) rfl
                                                        have q1823 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 256, 0⟩) (⟨256, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q1482) rfl
                                                        let q1824 := Cash.Proof.leaf ⟨0, 256, 0⟩ q1388
                                                        let q1825 := Cash.Proof.leaf ⟨256, 0, 0⟩ q1482
                                                        have q1826 := Cash.Proof.mulL _ _ _ _ _ _ q1822 q1823 (@Cash.Proof.aj ℝ q7 q1824 q1825)
                                                        let q1827 := Cash.Proof.leaf ⟨0, 256, 0⟩ q94
                                                        have q1828 := @Cash.Proof.aj ℝ q7 q1827 (Cash.Proof.node q1824 q1825)
                                                        have q1830 := @Cash.Proof.hpos ℝ q7 (⟨50000000, 0, 34657358⟩) rfl
                                                        have q1831 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                                        have q1832 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                        have q1833 := Cash.L.log2Lower _ _ q196 (Cash.Proof.left0 _ _ _ _ _ q1831 q1832)
                                                        have q1834 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q1835 := Cash.Proof.both _ _ _ _ _ _ _ q1831 q1834 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q1836 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                                        have q1837 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q201 rfl
                                                        have q1838 := Cash.Proof.mulL _ _ _ _ _ _ q1836 q1837 (@Cash.Proof.aj ℝ _ _ _)
                                                        have q1839 := Cash.L.posScaleD _ _ _ 2 q1830 q1838 (Cash.L.negD _ _ 1 q1835 (Cash.L.packD _ _ q1833))
                                                        have q1840 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                                        have q1841 := Cash.Proof.both _ _ _ _ _ _ _ q560 q1840 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q1842 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                          ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q1841 q1839)
                                                        have q1843 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨17098477781069314511615844, 0, 17856⟩) (⟨0, 17098477781069314511615844, 17856⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                                        have q1844 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨17098477781069314511615844, 0, 17856⟩) (⟨24667889121426295800000000, 0, 17856⟩) q201 rfl
                                                        have q1845 := Cash.Proof.mulL _ _ _ _ _ _ q1843 q1844 (@Cash.Proof.aj ℝ _ _ _)
                                                        have q1848 := @Cash.Proof.aLeaf ℝ q7 q1558 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        have q1849 := @Cash.Proof.cLeaf ℝ q7 q1558 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        have q1850 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q1558) q1738 (Cash.Proof.leaf ⟨2, 0, 0⟩ q1558) Cash.Proof.z q1738 q1849 (@Cash.Proof.azl ℝ q7 q1738)
                                                        have q1851 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q41) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q39) q151 q1848 q1850
                                                        have q1852 := Cash.Proof.both _ _ _ _ _ _ _ q1849 q1747 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q1853 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q1558) rfl
                                                        have q1854 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q1737) rfl
                                                        have q1855 := Cash.Proof.mulL _ _ _ _ _ _ q1853 q1854 (@Cash.Proof.aj ℝ _ q1563 _)
                                                        have q1856 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl) q1855 (Cash.L.negD _ _ 4 q1852 (Cash.L.packD _ _ q1851))
                                                        have q1857 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node q1563 (Cash.Proof.leaf ⟨0, 1, 1⟩ q1737)) Cash.Proof.Kind.eq q1856
                                                        have q1858 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1024, 0⟩) (⟨0, 1024, 0⟩) (@Cash.Proof.epsR ℝ q7 q1558) rfl
                                                        have q1859 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1024, 0⟩) (⟨512, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q1737) rfl
                                                        have q1860 := Cash.Proof.mulL _ _ _ _ _ _ q1858 q1859 (@Cash.Proof.aj ℝ _ _ _)
                                                        have q1861 := @Cash.Proof.aLeaf ℝ q7 q464 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        have q1862 := @Cash.Proof.cLeaf ℝ q7 q464 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        have q1863 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q808)
                                                        have q1864 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q23) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q21) q174 q1861
                                                          (Cash.Proof.left0 _ _ _ _ _ q1862 q1863)
                                                        have q1865 := @Cash.Proof.cLeaf ℝ q7 q808 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q1866 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q464) (Cash.Proof.leaf ⟨1, 0, 0⟩ q808) (Cash.Proof.leaf ⟨2, 0, 0⟩ q464) (Cash.Proof.leaf
                                                          ⟨0, 1, 0⟩ q808) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1862 q1865 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q1867 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q464) rfl
                                                        have q1868 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q808) rfl
                                                        let q1869 := Cash.Proof.leaf ⟨0, 1, 1⟩ q808
                                                        have q1870 := Cash.Proof.mulL _ _ _ _ _ _ q1867 q1868 (@Cash.Proof.aj ℝ q7 q465 q1869)
                                                        have q1871 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl) q1870 (Cash.L.negD _ _ 4 q1866 (Cash.L.packD _ _ q1864))
                                                        have q1872 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node q465 q1869) Cash.Proof.Kind.eq q1871
                                                        have q1873 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@Cash.Proof.epsR ℝ q7 q464) rfl
                                                        have q1874 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 16, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q808) rfl
                                                        let q1875 := Cash.Proof.leaf ⟨0, 16, 0⟩ q464
                                                        let q1876 := Cash.Proof.leaf ⟨8, 0, 0⟩ q808
                                                        have q1877 := Cash.Proof.mulL _ _ _ _ _ _ q1873 q1874 (@Cash.Proof.aj ℝ q7 q1875 q1876)
                                                        let q1879 := Cash.Proof.node q220 (Cash.Proof.node q307 (Cash.Proof.leaf ⟨0, 1, 0⟩ q740))
                                                        have q1880 := @Cash.Proof.cLeaf ℝ q7 q219 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q1881 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q740)
                                                        have q1882 := Cash.Proof.both _ _ _ _ _ _ _ q1880 (Cash.Proof.left0 _ _ _ _ _ q308 q1881) q1881
                                                        have q1883 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q213) q303 (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q326) q363
                                                          (@Cash.Proof.aj ℝ q7 q220 q307) q1882
                                                        have q1884 := @Cash.L.weaken ℝ _ q326 1 3 rfl (Cash.L.refute _ _ q365)
                                                        have q1885 := @Cash.Proof.cLeaf ℝ q7 q219 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q1886 := @Cash.Proof.cLeaf ℝ q7 q740 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q1887 := @Cash.Proof.both ℝ _ q307 (Cash.Proof.leaf ⟨0, 1, 0⟩ q740) q301 (Cash.Proof.leaf ⟨1, 0, 0⟩ q740) Cash.Proof.z Cash.Proof.z Cash.Proof.z q957 q1886
                                                          (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q1888 := Cash.Proof.both _ _ _ _ _ _ _ q1885 q1887 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q1890 := fun (q1878 : Cash.L.D q1879 3) => Cash.L.orClash _ _ _ _ q1883 q1884 (Cash.L.negD _ _ _ q1888 q1878)
                                                        have q1891 := @Cash.L.unpackD ℝ q7 q1879 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1890)
                                                        have q1892 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1279872, 0⟩) (⟨0, 1279872, 0⟩) (@Cash.Proof.epsR ℝ q7 q219) rfl
                                                        have q1893 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1279872, 0⟩) (⟨0, 1279872, 0⟩) (@Cash.Proof.epsR ℝ q7 q300) rfl
                                                        have q1894 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1279872, 0⟩) (⟨1279872, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q740) rfl
                                                        let q1895 := Cash.Proof.leaf ⟨0, 1279872, 0⟩ q300
                                                        let q1896 := Cash.Proof.leaf ⟨1279872, 0, 0⟩ q740
                                                        have q1897 := Cash.Proof.mulL _ _ _ _ _ _ q1893 q1894 (@Cash.Proof.aj ℝ q7 q1895 q1896)
                                                        let q1898 := Cash.Proof.leaf ⟨0, 1279872, 0⟩ q219
                                                        have q1899 := @Cash.Proof.aj ℝ q7 q1898 (Cash.Proof.node q1895 q1896)
                                                        have q1900 := Cash.Proof.heqMul _ _ _ q1891 (Cash.Proof.mulL _ _ _ _ _ _ q1892 q1897 q1899)
                                                        have q1901 := @Cash.Proof.aLeaf ℝ q7 q1511 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        have q1902 := @Cash.Proof.cLeaf ℝ q7 q1511 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        have q1903 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q1511) (Cash.Proof.leaf ⟨1, 0, 0⟩ q1312) (Cash.Proof.leaf ⟨2, 0, 0⟩ q1511) Cash.Proof.z (Cash.Proof.leaf
                                                          ⟨1, 0, 0⟩ q1312) q1902 q1375
                                                        have q1904 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q1316) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q1311) q1350 q1901 q1903
                                                        have q1905 := @Cash.Proof.cLeaf ℝ q7 q1312 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q1906 := Cash.Proof.both _ _ _ _ _ _ _ q1902 q1905 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q1907 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q1511) rfl
                                                        have q1908 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q1312) rfl
                                                        let q1909 := Cash.Proof.leaf ⟨0, 1, 1⟩ q1312
                                                        have q1910 := Cash.Proof.mulL _ _ _ _ _ _ q1907 q1908 (@Cash.Proof.aj ℝ q7 q1512 q1909)
                                                        have q1911 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl) q1910 (Cash.L.negD _ _ 4 q1906 (Cash.L.packD _ _ q1904))
                                                        have q1912 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node q1512 q1909) Cash.Proof.Kind.eq q1911
                                                        have q1913 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 19998000, 0⟩) (⟨0, 19998000, 0⟩) (@Cash.Proof.epsR ℝ q7 q1511) rfl
                                                        have q1914 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 19998000, 0⟩) (⟨9999000, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q1312) rfl
                                                        let q1915 := Cash.Proof.leaf ⟨0, 19998000, 0⟩ q1511
                                                        let q1916 := Cash.Proof.leaf ⟨9999000, 0, 0⟩ q1312
                                                        have q1917 := Cash.Proof.mulL _ _ _ _ _ _ q1913 q1914 (@Cash.Proof.aj ℝ q7 q1915 q1916)
                                                        have q1918 := Cash.Proof.hadd _ _ _ _ _ q1900 (Cash.Proof.heqMul _ _ _ q1912 q1917) (@Cash.Proof.left1 ℝ _ q1898 _ _ _ _ (@Cash.Proof.both ℝ _ q1895 q1896 q1915 q1916 _ _ _
                                                          (@Cash.Proof.aj ℝ _ q1895 q1915) (@Cash.Proof.aj ℝ _ q1896 q1916) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ q1898 _))
                                                        have q1919 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ q1872 q1877) q1918 (@Cash.Proof.both ℝ _ q1875 q1876 q1898 _ _ _ _ (@Cash.Proof.ajs ℝ _ q1875 q1898)
                                                          (@Cash.Proof.right1 ℝ _ _ _ q1876 _ _ (@Cash.Proof.aj ℝ _ q1876 _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                        let q1920 := Cash.Proof.leaf ⟨0, 1024, 0⟩ q1558
                                                        let q1921 := Cash.Proof.node q1915 q1920
                                                        have q1922 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q7 q1920 q1915) (@Cash.Proof.aj ℝ q7 q1895 q1921)
                                                        let q1923 := Cash.Proof.leaf ⟨512, 0, 0⟩ q1737
                                                        let q1924 := Cash.Proof.node q1876 (Cash.Proof.node q1896 q1916)
                                                        let q1925 := Cash.Proof.node q1895 q1921
                                                        let q1926 := Cash.Proof.node q1923 q1924
                                                        have q1927 := Cash.Proof.both _ _ _ _ _ _ _ q1922 (@Cash.Proof.aj ℝ q7 q1923 q1924) (@Cash.Proof.aj ℝ q7 q1925 q1926)
                                                        have q1928 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q1898 q1875) (Cash.Proof.node q1925 q1926)
                                                        have q1929 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ q1857 q1860) q1919 (Cash.Proof.right1 _ _ _ _ _ q1927 q1928)
                                                        have q1930 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 17098477781069314511615844, 17856⟩ Cash.Proof.eps) q1898
                                                        let q1931 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 17098477781069314511615844, 17856⟩ Cash.Proof.eps) q1898
                                                        have q1932 := Cash.Proof.right0 _ _ _ _ _ q1930 (@Cash.Proof.aj ℝ q7 q1931 q1875)
                                                        let q1933 := Cash.Proof.node q1931 q1875
                                                        let q1934 := Cash.Proof.leaf ⟨0, 2559744000, 0⟩ q861
                                                        let q1935 := Cash.Proof.node q1934 q1827
                                                        have q1936 := Cash.Proof.left0 _ _ _ _ _ q1932 (@Cash.Proof.aj ℝ q7 q1933 q1935)
                                                        let q1937 := Cash.Proof.node q1895 q1824
                                                        have q1938 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q7 q1824 q1895) (@Cash.Proof.aj ℝ q7 q1937 q1921)
                                                        let q1939 := Cash.Proof.leaf ⟨1279872000, 0, 0⟩ q824
                                                        let q1940 := Cash.Proof.node q1939 (Cash.Proof.node q1825 (Cash.Proof.leaf ⟨24667889121426295800000000, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                          ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                                        let q1941 := Cash.Proof.node q1937 q1921
                                                        let q1942 := Cash.Proof.node q1940 q1926
                                                        have q1943 := Cash.Proof.both _ _ _ _ _ _ _ q1938 (@Cash.Proof.aj ℝ q7 q1940 q1926) (@Cash.Proof.aj ℝ q7 q1941 q1942)
                                                        have q1944 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q1933 q1935) (Cash.Proof.node q1941 q1942)
                                                        have q1946 := @Cash.Proof.aLeaf ℝ q7 q94 (⟨0, 512, 0⟩) (⟨0, 256, 0⟩) (⟨0, 768, 0⟩) rfl
                                                        let q1947 := Cash.Proof.leaf ⟨0, 768, 0⟩ q94
                                                        have q1948 := Cash.Proof.left1 _ _ _ _ _ q1946 (@Cash.Proof.aj ℝ q7 q1702 q1947)
                                                        let q1949 := Cash.Proof.node q1702 q1947
                                                        have q1950 := Cash.Proof.left0 _ _ _ _ _ q1948 (@Cash.Proof.aj ℝ q7 q1949 q1781)
                                                        let q1951 := Cash.Proof.node q1949 q1781
                                                        have q1952 := Cash.Proof.right1 _ _ _ _ _ q1950 (@Cash.Proof.aj ℝ q7 q1934 q1951)
                                                        let q1953 := Cash.Proof.node q1668 q1875
                                                        have q1954 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q1668 q1875) (@Cash.Proof.aj ℝ q7 q1931 q1953)
                                                        have q1955 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q1931 q1953) (Cash.Proof.node q1934 q1951)
                                                        have q1956 := @Cash.Proof.cLeaf ℝ q7 q1737 (⟨0, 512, 0⟩) (⟨512, 0, 0⟩) rfl
                                                        have q1957 := @Cash.Proof.right0 ℝ _ q1923 q1924 q1757 Cash.Proof.z q1924 q1956 (@Cash.Proof.azl ℝ q7 q1924)
                                                        have q1958 := @Cash.Proof.aLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 5999400000000, 0⟩)
                                                          (⟨24667889121426295800000000, 0, 17856⟩) (⟨24667889014295010000000000, 0, 17856⟩) rfl
                                                        have q1959 := @Cash.Proof.aj ℝ q7 q1825 (Cash.Proof.leaf ⟨24667889014295010000000000, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                          ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                        let q1960 := Cash.Proof.node q1825 (Cash.Proof.leaf ⟨24667889014295010000000000, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                        have q1961 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q1958 q1959) (@Cash.Proof.aj ℝ q7 q1939 q1960)
                                                        let q1962 := Cash.Proof.node q1939 q1960
                                                        have q1963 := Cash.Proof.both _ _ _ _ _ _ _ q1961 q1957 (@Cash.Proof.aj ℝ q7 q1962 q1924)
                                                        let q1964 := Cash.Proof.node q1962 q1924
                                                        have q1965 := Cash.Proof.left1 _ _ _ _ _ q1963 (@Cash.Proof.aj ℝ q7 q1788 q1964)
                                                        have q1966 := @Cash.Proof.aj ℝ q7 q1941 (Cash.Proof.node q1788 q1964)
                                                        have q1967 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q1954 q1952 q1955) (Cash.Proof.right1 _ _ _ _ _ q1965 q1966) (@Cash.Proof.aj ℝ _ _ _)
                                                        let q1969 := Cash.Proof.node q1934 q1467
                                                        have q1970 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q7 q1467 q1934) (@Cash.Proof.aj ℝ q7 q1463 q1969)
                                                        have q1971 := @Cash.Proof.aLeaf ℝ q7 q94 (⟨0, 9215, 0⟩) (⟨0, 768, 0⟩) (⟨0, 9983, 0⟩) rfl
                                                        let q1972 := Cash.Proof.leaf ⟨0, 9983, 0⟩ q94
                                                        have q1973 := Cash.Proof.right1 _ _ _ _ _ q1971 (@Cash.Proof.aj ℝ q7 q1702 q1972)
                                                        let q1974 := Cash.Proof.node q1702 q1972
                                                        have q1975 := Cash.Proof.right0 _ _ _ _ _ q1973 (@Cash.Proof.aj ℝ q7 q1974 q1781)
                                                        let q1976 := Cash.Proof.node q1463 q1969
                                                        let q1977 := Cash.Proof.node q1974 q1781
                                                        have q1978 := Cash.Proof.both _ _ _ _ _ _ _ q1970 q1975 (@Cash.Proof.aj ℝ q7 q1976 q1977)
                                                        let q1979 := Cash.Proof.node q1931 q1536
                                                        have q1980 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q7 q1536 q1931) (@Cash.Proof.aj ℝ q7 q1979 q1553)
                                                        let q1981 := Cash.Proof.node q1668 q1599
                                                        let q1982 := Cash.Proof.node q1875 q1400
                                                        have q1983 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q7 q1599 q1668) (@Cash.Proof.ajs ℝ q7 q1400 q1875) (@Cash.Proof.aj ℝ q7 q1981 q1982)
                                                        let q1984 := Cash.Proof.node q1979 q1553
                                                        let q1985 := Cash.Proof.node q1981 q1982
                                                        have q1986 := Cash.Proof.both _ _ _ _ _ _ _ q1980 q1983 (@Cash.Proof.aj ℝ q7 q1984 q1985)
                                                        have q1987 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q1984 q1985) (Cash.Proof.node q1976 q1977)
                                                        have q1988 := @Cash.Proof.aLeaf ℝ q7 q300 (⟨9999000, 0, 0⟩) (⟨0, 1279872, 0⟩) (⟨8719128, 0, 0⟩) rfl
                                                        have q1989 := @Cash.Proof.cLeaf ℝ q7 q1388 (⟨256, 0, 0⟩) (⟨0, 256, 0⟩) rfl
                                                        have q1990 := @Cash.Proof.left0 ℝ _ q1394 q12 q1824 Cash.Proof.z q12 q1989 (@Cash.Proof.azl ℝ q7 q12)
                                                        let q1991 := Cash.Proof.leaf ⟨8719128, 0, 0⟩ q300
                                                        have q1992 := Cash.Proof.both _ _ _ _ _ _ _ q1988 q1990 (@Cash.Proof.aj ℝ q7 q1991 q12)
                                                        have q1993 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q1991 q12) q1475
                                                        have q1994 := @Cash.Proof.cLeaf ℝ q7 q1511 (⟨19998000, 0, 0⟩) (⟨0, 19998000, 0⟩) rfl
                                                        have q1995 := @Cash.Proof.left1 ℝ _ q1615 q1517 q1915 Cash.Proof.z q1615 q1994 (@Cash.Proof.azr ℝ q7 q1615)
                                                        have q1996 := @Cash.Proof.cLeaf ℝ q7 q1558 (⟨1024, 0, 0⟩) (⟨0, 1024, 0⟩) rfl
                                                        have q1997 := @Cash.Proof.left1 ℝ _ q1607 q1580 q1920 Cash.Proof.z q1607 q1996 (@Cash.Proof.azr ℝ q7 q1607)
                                                        have q1998 := @Cash.Proof.left0 ℝ _ q1608 q1592 q1920 q1607 (Cash.Proof.node q1607 q1592) q1997 (@Cash.Proof.aj ℝ q7 q1607 q1592)
                                                        have q1999 := @Cash.Proof.aj ℝ q7 q1615 (Cash.Proof.node q1607 q1592)
                                                        have q2000 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q1992 q1993) (Cash.Proof.both _ _ _ _ _ _ _ q1995 q1998 q1999) (@Cash.Proof.aj ℝ _ _ _)
                                                        have q2001 := @Cash.Proof.cLeaf ℝ q7 q1508 (⟨0, 39996000, 0⟩) (⟨39996000, 0, 0⟩) rfl
                                                        have q2002 := @Cash.Proof.cLeaf ℝ q7 q1585 (⟨0, 319968000, 0⟩) (⟨319968000, 0, 0⟩) rfl
                                                        have q2003 := @Cash.Proof.right0 ℝ _ q1700 q1720 q1593 Cash.Proof.z q1720 q2002 (@Cash.Proof.azl ℝ q7 q1720)
                                                        let q2004 := Cash.Proof.node q1728 q1720
                                                        have q2005 := @Cash.Proof.right1 ℝ _ q1728 q1722 q1593 q1720 q2004 q2003 (@Cash.Proof.aj ℝ q7 q1728 q1720)
                                                        have q2006 := Cash.Proof.both _ _ _ _ _ _ _ q2001 q2005 (@Cash.Proof.azl ℝ q7 q2004)
                                                        have q2007 := @Cash.Proof.cLeaf ℝ q7 q1385 (⟨0, 512, 0⟩) (⟨512, 0, 0⟩) rfl
                                                        have q2008 := @Cash.Proof.cLeaf ℝ q7 q1559 (⟨0, 1024, 0⟩) (⟨1024, 0, 0⟩) rfl
                                                        have q2009 := @Cash.Proof.both ℝ _ q1395 q1581 q1756 q1776 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2007 q2008 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q2010 := @Cash.Proof.both ℝ _ q1620 q1636 q1785 q1786 q2004 Cash.Proof.z q2004 q2006 q2009 (@Cash.Proof.azr ℝ q7 q2004)
                                                        have q2011 := @Cash.Proof.cLeaf ℝ q7 q1482 (⟨0, 256, 0⟩) (⟨256, 0, 0⟩) rfl
                                                        have q2012 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨24667889014295010000000000, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                        have q2013 := @Cash.Proof.aj ℝ q7 q1939 (Cash.Proof.leaf ⟨24667889014295010000000000, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                          ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                        have q2014 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q2011 q2012) q2013
                                                        have q2015 := @Cash.Proof.cLeaf ℝ q7 q1312 (⟨0, 9999000, 0⟩) (⟨9999000, 0, 0⟩) rfl
                                                        have q2016 := @Cash.Proof.right1 ℝ _ q1896 q1916 q1477 Cash.Proof.z q1896 q2015 (@Cash.Proof.azr ℝ q7 q1896)
                                                        have q2017 := @Cash.Proof.right1 ℝ _ q1876 (Cash.Proof.node q1896 q1916) q1477 q1896 (Cash.Proof.node q1876 q1896) q2016 (@Cash.Proof.aj ℝ q7 q1876 q1896)
                                                        have q2018 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q1939 (Cash.Proof.leaf ⟨24667889014295010000000000, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                          ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.node q1876 q1896)
                                                        have q2019 := Cash.Proof.both _ _ _ _ _ _ _ q2010 (Cash.Proof.both _ _ _ _ _ _ _ q2014 q2017 q2018) (@Cash.Proof.aj ℝ _ q2004 _)
                                                        have q2020 := Cash.Proof.both _ _ _ _ _ _ _ q2000 q2019 (@Cash.Proof.aj ℝ _ _ _)
                                                        have q2021 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q1986 q1978 q1987) q2020 (@Cash.Proof.aj ℝ _ _ _)
                                                        have q2023 := @Cash.Proof.cLeaf ℝ q7 q251 (⟨39996, 0, 0⟩) (⟨0, 39996, 0⟩) rfl
                                                        have q2024 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨17098477781069314511615844, 0, 17856⟩) (⟨0, 17098477781069314511615844, 17856⟩) rfl
                                                        have q2025 := @Cash.Proof.cLeaf ℝ q7 q219 (⟨1279872, 0, 0⟩) (⟨0, 1279872, 0⟩) rfl
                                                        have q2026 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨17098477781069314511615844, 0, 17856⟩ Cash.Proof.eps) q225 (Cash.Proof.leaf
                                                          ⟨0, 17098477781069314511615844, 17856⟩ Cash.Proof.eps) q1898 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2024 q2025 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q2027 := @Cash.Proof.cLeaf ℝ q7 q233 (⟨64, 0, 0⟩) (⟨0, 64, 0⟩) rfl
                                                        have q2028 := @Cash.Proof.both ℝ _ (Cash.Proof.node (Cash.Proof.leaf
                                                          ⟨17098477781069314511615844, 0, 17856⟩ Cash.Proof.eps) q225) q239 q1931 q1536 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2026 q2027 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q2029 := Cash.Proof.both _ _ _ _ _ _ _ q2028 q2023 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q2030 := @Cash.Proof.cLeaf ℝ q7 q276 (⟨79992000, 0, 0⟩) (⟨0, 79992000, 0⟩) rfl
                                                        have q2031 := @Cash.Proof.both ℝ _ q282 q100 q1668 q1599 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2030 q97 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q2032 := @Cash.Proof.cLeaf ℝ q7 q464 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
                                                        have q2033 := @Cash.Proof.cLeaf ℝ q7 q655 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                        have q2034 := @Cash.Proof.both ℝ _ q482 q661 q1875 q1400 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2032 q2033 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q2035 := @Cash.Proof.both ℝ _ q679 q1254 q1981 q1982 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2031 q2034 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q2036 := @Cash.Proof.both ℝ _ q262 q1256 q1984 q1985 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2029 q2035 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q2037 := @Cash.Proof.cLeaf ℝ q7 q821 (⟨1279872000, 0, 0⟩) (⟨0, 1279872000, 0⟩) rfl
                                                        have q2038 := @Cash.Proof.cLeaf ℝ q7 q861 (⟨2559744000, 0, 0⟩) (⟨0, 2559744000, 0⟩) rfl
                                                        have q2039 := @Cash.Proof.cLeaf ℝ q7 q932 (⟨40955904000, 0, 0⟩) (⟨0, 40955904000, 0⟩) rfl
                                                        have q2040 := Cash.Proof.both _ _ _ _ _ _ _ q2038 q2039 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q2041 := @Cash.Proof.both ℝ _ q854 q1269 q1463 q1969 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2037 q2040 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q2042 := @Cash.Proof.cLeaf ℝ q7 q1062 (⟨319968000, 0, 0⟩) (⟨0, 319968000, 0⟩) rfl
                                                        have q2043 := @Cash.Proof.cLeaf ℝ q7 q94 (⟨9983, 0, 0⟩) (⟨0, 9983, 0⟩) rfl
                                                        have q2044 := @Cash.Proof.both ℝ _ q1068 q1283 q1702 q1972 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2042 q2043 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q2045 := @Cash.Proof.cLeaf ℝ q7 q1192 (⟨2048, 0, 0⟩) (⟨0, 2048, 0⟩) rfl
                                                        have q2046 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨999900000000, 0, 0⟩) (⟨0, 999900000000, 0⟩) rfl
                                                        have q2047 := Cash.Proof.both _ _ _ _ _ _ _ q2046 q2045 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q2048 := Cash.Proof.both _ _ _ _ _ _ _ q2044 q2047 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q2049 := Cash.Proof.both _ _ _ _ _ _ _ q2041 q2048 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q2050 := Cash.Proof.both _ _ _ _ _ _ _ q2036 q2049 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q2051 := @Cash.Proof.cLeaf ℝ q7 q1025 (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                                                        have q2052 := @Cash.Proof.cLeaf ℝ q7 q700 (⟨0, 19998, 0⟩) (⟨19998, 0, 0⟩) rfl
                                                        have q2053 := @Cash.Proof.both ℝ _ q1033 q708 q1537 q1554 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2051 q2052 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q2054 := @Cash.Proof.cLeaf ℝ q7 q273 (⟨0, 159984000, 0⟩) (⟨159984000, 0, 0⟩) rfl
                                                        have q2055 := @Cash.Proof.left0 ℝ _ q283 q14 q1592 Cash.Proof.z q14 q2054 (@Cash.Proof.azl ℝ q7 q14)
                                                        have q2056 := @Cash.Proof.both ℝ _ q1291 q684 q1607 q1592 Cash.Proof.z q14 q14 q2053 q2055 (@Cash.Proof.azl ℝ q7 q14)
                                                        have q2057 := @Cash.Proof.cLeaf ℝ q7 q230 (⟨0, 128, 0⟩) (⟨128, 0, 0⟩) rfl
                                                        have q2058 := @Cash.Proof.cLeaf ℝ q7 q903 (⟨0, 10238976000, 0⟩) (⟨10238976000, 0, 0⟩) rfl
                                                        have q2059 := @Cash.Proof.both ℝ _ q240 q918 q1489 (Cash.Proof.leaf ⟨10238976000, 0, 0⟩ q903) Cash.Proof.z Cash.Proof.z Cash.Proof.z q2057 q2058 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q2060 := Cash.Proof.both _ _ _ _ _ _ _ q2059 q2056 (@Cash.Proof.azl ℝ q7 q14)
                                                        have q2061 := @Cash.Proof.cLeaf ℝ q7 q300 (⟨0, 8719128, 0⟩) (⟨8719128, 0, 0⟩) rfl
                                                        have q2062 := Cash.Proof.right0 _ _ _ _ _ q2061 (@Cash.Proof.azl ℝ q7 q12)
                                                        have q2063 := @Cash.Proof.cLeaf ℝ q7 q1189 (⟨0, 4096, 0⟩) (⟨4096, 0, 0⟩) rfl
                                                        have q2064 := @Cash.Proof.cLeaf ℝ q7 q1059 (⟨0, 639936000, 0⟩) (⟨639936000, 0, 0⟩) rfl
                                                        have q2065 := @Cash.Proof.both ℝ _ q1199 q1069 q1447 q1464 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2063 q2064 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q2066 := @Cash.Proof.both ℝ _ q1289 q1211 (Cash.Proof.node q1991 q12) q1475 q12 Cash.Proof.z q12 q2062 q2065 (@Cash.Proof.azr ℝ q7 q12)
                                                        have q2067 := Cash.Proof.both _ _ _ _ _ _ _ q2066 q2060 (@Cash.Proof.aj ℝ q7 q12 q14)
                                                        have q2068 := @Cash.Proof.cLeaf ℝ q7 q501 (⟨0, 344285568000, 0⟩) (⟨344285568000, 0, 0⟩) rfl
                                                        have q2069 := @Cash.Proof.cLeaf ℝ q7 q1152 (⟨0, 327647232000, 0⟩) (⟨327647232000, 0, 0⟩) rfl
                                                        have q2070 := Cash.Proof.both _ _ _ _ _ _ _ q2068 q2069 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q2071 := @Cash.Proof.cLeaf ℝ q7 q808 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
                                                        have q2072 := @Cash.Proof.cLeaf ℝ q7 q740 (⟨0, 1279872, 0⟩) (⟨1279872, 0, 0⟩) rfl
                                                        have q2073 := @Cash.Proof.both ℝ _ q816 q750 q1876 q1896 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2071 q2072 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q2074 := @Cash.Proof.cLeaf ℝ q7 q824 (⟨0, 1279872000, 0⟩) (⟨1279872000, 0, 0⟩) rfl
                                                        have q2075 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 24667889014295010000000000, 17856⟩)
                                                          (⟨24667889014295010000000000, 0, 17856⟩) rfl
                                                        have q2076 := Cash.Proof.both _ _ _ _ _ _ _ q2074 q2075 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q2077 := Cash.Proof.both _ _ _ _ _ _ _ q2076 q2073 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q2078 := Cash.Proof.both _ _ _ _ _ _ _ q2070 q2077 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                        have q2079 := Cash.Proof.both _ _ _ _ _ _ _ q2067 q2078 (@Cash.Proof.azr ℝ _ _)
                                                        have q2080 := Cash.Proof.both _ _ _ _ _ _ _ q2050 q2079 (@Cash.Proof.azl ℝ _ _)
                                                        have q2083 := fun (q1 : ¬q3 ≤ q5) => have q77 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q76 (Cash.Proof.negLE _ _ _ q1) :); have q79 := (fun (q51 : Cash.L.D q53 6) =>
                                                          Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q53) (@Cash.L.linkGiven ℝ _ _ q5 _ _ (@Cash.Proof.normAtom ℝ _ q5) (@Cash.Proof.normAtom ℝ _ _))
                                                          (@Cash.Proof.left1 ℝ _ q53 _ _ _ q53 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ q53)) (@Cash.Proof.left1 ℝ _ _ q14 _ _ _ (@Cash.Proof.cLeaf ℝ _ q13 _ _ rfl)
                                                          (@Cash.Proof.azr ℝ _ _)) _ _ 1 _ q51 (Cash.L.refute _ _ q72) (Cash.L.packD _ _ q77) (@Cash.L.topD ℝ _ _) rfl :); have q104 := (fun (q48 : Cash.L.D q50 6) =>
                                                          Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q50) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q53) q91 q96 _ _ 5 7 q48 (Cash.L.refute _ _ q79) q90
                                                          (Cash.L.negD _ _ _ q99 (@Cash.L.topD ℝ q7 q102)) (@Eq.refl Bool true) :); have q106 := (fun (q46 : Cash.L.D q47 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                          (@Cash.Proof.preB ℝ _ q8 _ _ _ 1 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q104) (Cash.L.refute _ _ q104) q46 rfl :); have q108 := (fun (q44 : Cash.L.D q45 6) =>
                                                          Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q8 _ _ _ 2 2 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q106)
                                                          (Cash.L.refute _ _ q106) q44 rfl :); have q110 := (fun (q42 : Cash.L.D q43 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q8 _ _ _ 4 4
                                                          (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q108) (Cash.L.refute _ _ q108) q42 rfl :); have q112 := (fun (q40 : Cash.L.D q41 6) => Cash.L.Product.conflict _ _ _
                                                          (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q8 _ _ _ 8 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q110) (Cash.L.refute _ _ q104) q40 rfl :);
                                                          have q114 := (fun (q38 : Cash.L.D q39 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q8 _ _ _ 9 9 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                                          (Cash.L.refute _ _ q112) (Cash.L.refute _ _ q112) q38 rfl :); have q116 := (fun (q36 : Cash.L.D q37 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                          (@Cash.Proof.preB ℝ _ q8 _ _ _ 18 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q114) (Cash.L.refute _ _ q104) q36 rfl :); have q118 := (fun (q34 : Cash.L.D q35 6) =>
                                                          Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q8 _ _ _ 19 19 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q116)
                                                          (Cash.L.refute _ _ q116) q34 rfl :); have q120 := (fun (q32 : Cash.L.D q33 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q8 _ _ _ 38 1
                                                          (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q118) (Cash.L.refute _ _ q104) q32 rfl :); have q122 := (fun (q30 : Cash.L.D q31 6) => Cash.L.Product.conflict _ _ _
                                                          (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q8 _ _ _ 39 39 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q120) (Cash.L.refute _ _ q120) q30 rfl :);
                                                          have q124 := (fun (q28 : Cash.L.D q29 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q8 _ _ _ 78 78 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                                          (Cash.L.refute _ _ q122) (Cash.L.refute _ _ q122) q28 rfl :); have q126 := (fun (q26 : Cash.L.D q27 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                          (@Cash.Proof.preB ℝ _ q8 _ _ _ 156 156 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q124) (Cash.L.refute _ _ q124) q26 rfl :); have q128 := (fun (q24 : Cash.L.D q25 6) =>
                                                          Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q8 _ _ _ 312 312 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q126)
                                                          (Cash.L.refute _ _ q126) q24 rfl :); have q130 := (fun (q22 : Cash.L.D q23 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q8 _ _ _ 624 1
                                                          (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q128) (Cash.L.refute _ _ q104) q22 rfl :); have q132 := (fun (q20 : Cash.L.D q21 6) => Cash.L.Product.conflict _ _ _
                                                          (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q8 _ _ _ 625 625 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q130) (Cash.L.refute _ _ q130) q20 rfl :);
                                                          have q134 := (fun (q18 : Cash.L.D q19 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q8 _ _ _ 1250 1250
                                                          (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q132) (Cash.L.refute _ _ q132) q18 rfl :); have q136 := (fun (q16 : Cash.L.D q17 6) => Cash.L.Product.conflict _ _ _
                                                          (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q8 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q134) (Cash.L.refute _ _ q134) q16 rfl :);
                                                          have q138 := (fun (q15 : Cash.L.D q10 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ q9 _ _ _ (@Cash.Proof.preB ℝ _ q8 _ _ _ 5000 5000
                                                          (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q136) (Cash.L.refute _ _ q136) q15 rfl :); have q190 := (fun (q6 : Cash.L.D (Cash.Proof.node q12 q14) 1) =>
                                                          Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q10) (@Cash.L.linkGiven ℝ _ _ q5 _ _ (@Cash.Proof.normAtom ℝ _ q5) (@Cash.Proof.normAtom ℝ _ _))
                                                          (@Cash.Proof.left1 ℝ _ q10 _ _ _ q10 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ q10)) (@Cash.Proof.left1 ℝ _ q12 q14 _ _ q12 (@Cash.Proof.cLeaf ℝ _ q13 _ _ rfl)
                                                          (@Cash.Proof.azr ℝ _ q12)) _ _ 6 _ (Cash.L.refute _ _ q138) (@Cash.L.topD ℝ _ _) (Cash.L.negD _ _ 5 q188 (Cash.L.packD _ _ q186)) q6 rfl :); have q194 := (@Cash.L.unpackD ℝ q7
                                                          (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q11) (Cash.Proof.leaf ⟨1, 0, 0⟩ q13)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q193 (Cash.L.refute _ _ q190)) :); have q293 := (fun
                                                          (q286 : Cash.L.D q287 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q53) q288 q290 q291 _ _ 1 _ (@Cash.L.topD ℝ q7 q53)
                                                          (Cash.L.refute _ _ q72) (Cash.L.packD _ _ q77) q286 (@Eq.refl Bool true) :); have q294 := (@Cash.L.unpackD ℝ q7 q287 Cash.Proof.Kind.gt (Cash.L.refute _ _ q293) :);
                                                          have q295 := (Cash.Proof.hadd _ _ _ _ _ q285 q294 (@Cash.Proof.both ℝ _ q282 q283 q100 q14 _ _ _ (@Cash.Proof.aj ℝ _ q282 q100) (@Cash.Proof.aj ℝ _ q283 q14)
                                                          (@Cash.Proof.aj ℝ _ _ _)) :); have q473 := (@Cash.L.weaken ℝ _ q23 1 3 rfl (Cash.L.refute _ _ q130) :); have q474 := (fun (q463 : Cash.L.D q467 3) =>
                                                          Cash.L.orClash _ _ _ _ q472 q473 q463 :); have q475 := (@Cash.L.unpackD ℝ q7 q467 Cash.Proof.Kind.eq (Cash.L.refute _ _ q474) :);
                                                          have q492 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q462 (Cash.Proof.heqMul _ _ _ q475 q484) (Cash.Proof.left0 _ _ _ _ _ q490 q491) :);
                                                          have q641 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q492 q628 q640 :); have q678 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ q641 q665
                                                          (Cash.Proof.left0 _ _ _ _ _ q676 q677) :); have q688 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q295 q678 (Cash.Proof.both _ _ _ _ _ _ _ q683 q686 q687) :);
                                                          have q777 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q688 q754 (Cash.Proof.both _ _ _ _ _ _ _ q768 q775 q776) :);
                                                          have q807 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q267 q777 (Cash.Proof.both _ _ _ _ _ _ _ q797 q805 q806) :);
                                                          have q1308 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q807 q1249 q1307 :); have q1567 := (@Cash.L.weaken ℝ _ q41 1 3 rfl (Cash.L.refute _ _ q112) :);
                                                          have q1574 := (fun (q1557 : Cash.L.D q1561 3) => Cash.L.orClash _ _ _ _ q1566 q1567 (Cash.L.negD _ _ _ q1572 q1557) :); have q1575 := (@Cash.L.unpackD ℝ q7 q1561 Cash.Proof.Kind.eq
                                                          (Cash.L.refute _ _ q1574) :); have q1583 := (Cash.Proof.heqMul _ _ _ q1575 (Cash.Proof.mulL _ _ _ _ _ _ q1576 q1579 q1582) :);
                                                          have q1584 := (Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q1556 q1583 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.right0 ℝ _ q1580 q1581 _ _ _
                                                          (@Cash.Proof.aj ℝ _ _ q1580) (@Cash.Proof.aj ℝ _ _ q1581)) (@Cash.Proof.aj ℝ _ _ _)) :); have q1598 := (fun (q1596 : Cash.L.D q102 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                                                          (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q50) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q53) q91 q96 _ _ 5 2 (@Cash.L.topD ℝ q7 q50) (Cash.L.refute _ _ q79) q90
                                                          (@Cash.L.negD ℝ _ q102 _ 1 q99 q1596) rfl :); have q1600 := (@Cash.L.unpackD ℝ q7 (Cash.Proof.node q1599 q95) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q99 (Cash.L.refute _ _ q1598)) :);
                                                          have q1601 := (Cash.Proof.hadd _ _ _ _ _ q1595 q1600 (@Cash.Proof.ajs ℝ _ _ _) :); have q1614 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ q1584 q1601
                                                          (Cash.Proof.both _ _ _ _ _ _ _ q1606 q1611 q1613) :); have q1628 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ q1521 q1614
                                                          (Cash.Proof.right1 _ _ _ _ _ q1626 q1627) :); have q1653 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q1481 q1628
                                                          (Cash.Proof.both _ _ _ _ _ _ _ q1651 q1643 q1652) :); have q1745 := (@Cash.L.weaken ℝ _ q37 1 3 rfl (Cash.L.refute _ _ q116) :); have q1751 := (fun (q1736 : Cash.L.D q1739 3) =>
                                                          Cash.L.orClash _ _ _ _ q1744 q1745 (Cash.L.negD _ _ _ q1749 q1736) :); have q1752 := (@Cash.L.unpackD ℝ q7 q1739 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1751) :);
                                                          have q1761 := (Cash.Proof.heqMul _ _ _ q1752 (Cash.Proof.mulL _ _ _ _ _ _ q1753 q1758 q1760) :); have q1778 := (Cash.Proof.hadd _ _ _ _ _ q1761 (Cash.Proof.heqMul _ _ _ q1772 q1777)
                                                          (@Cash.Proof.both ℝ _ q1759 _ q1775 q1776 _ _ _ (@Cash.Proof.aj ℝ _ q1759 q1775) (@Cash.Proof.left0 ℝ _ q1756 q1757 q1776 _ _ (@Cash.Proof.aj ℝ _ q1756 q1776)
                                                          (@Cash.Proof.aj ℝ _ _ q1757)) (@Cash.Proof.aj ℝ _ _ _)) :); have q1792 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ q1735 q1778
                                                          (Cash.Proof.both _ _ _ _ _ _ _ q1784 q1790 q1791) :); have q1813 := (@Cash.L.weaken ℝ _ q33 1 3 rfl (Cash.L.refute _ _ q120) :); have q1819 := (fun (q1807 : Cash.L.D q1808 3) =>
                                                          Cash.L.orClash _ _ _ _ q1812 q1813 (Cash.L.negD _ _ _ q1817 q1807) :); have q1820 := (@Cash.L.unpackD ℝ q7 q1808 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1819) :);
                                                          have q1829 := (Cash.Proof.heqMul _ _ _ q1820 (Cash.Proof.mulL _ _ _ _ _ _ q1821 q1826 q1828) :); have q1846 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q1829
                                                          (Cash.Proof.hmul _ _ _ _ _ q1842 q206 q1845) (@Cash.Proof.both ℝ _ q1827 _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ q1827 _) (@Cash.Proof.left1 ℝ _ q1824 q1825 _ _ _
                                                          (@Cash.Proof.aj ℝ _ q1825 _) (@Cash.Proof.aj ℝ _ q1824 _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q1847 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _
                                                          (Cash.Proof.heqMul _ _ _ q1803 q1806) q1846 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ q1827 _ _ _ (@Cash.Proof.aj ℝ _ _ q1827) (@Cash.Proof.aj ℝ _ _ _))
                                                          (@Cash.Proof.right1 ℝ _ q1824 _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ q1824 _)) (@Cash.Proof.aj ℝ _ _ _)) :);
                                                          have q1945 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q1847 q1929 (Cash.Proof.both _ _ _ _ _ _ _ q1936 q1943 q1944) :);
                                                          have q1968 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q1792 q1945 q1967 :);
                                                          have q2022 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q1653 q1968 q2021 :);
                                                          have q2081 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q1308 q2022 q2080 :); have q2082 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q194 q2081
                                                          (@Cash.Proof.both ℝ _ _ _ q12 q14 _ _ _ (@Cash.Proof.cLeaf ℝ _ q11 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q13 _ _ (@Eq.refl Bool true))
                                                          (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) :); (Cash.Proof.hfalse q2082 :)
                                                        exact Classical.byContradiction q2083)
  refine glyph_sum c fun u => glyph_trit (hs.trit ..) fun n => ?_
  rw [Stage.area, hs.color n]
  exact (h i u).draft.mono
    (le_add_of_nonneg_right (mul_nonneg (by norm_num) t.eps_pos.le)) t.face_bulk (t.mist_nn _)

set_option maxHeartbeats 4000000 in
/-- Apply wave to a seal: still suitable for guard test against
another seal. -/
lemma poster_play [WAPI] (est : Estate t.kit)
    (h : Seal A x) (b : F.Band) {a} (ha : Gate t.stock a) :
    Poster A (playPair b a x) := by
  intro i z
  rw [playBlock]
  have c : (Nat.card (t.stock.Y × t.stock.slot) : ℝ) ≤ t.eps⁻¹ := by
    rw [Nat.card_prod]
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := t.toEnv
     let q3 := Nat.card t.stock.Y
     let q4 := Nat.card t.stock.slot
     let q5 := q2.eps
     let q6 := q5⁻¹
     let q8 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     let q9 := q2.M
     let q10 := Cash.Proof.pre q9 1 Cash.Proof.eps
     let q11 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
     let q12 := Cash.Proof.pre (Cash.L.Lg q11) 1 Cash.Proof.eps
     let q13 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
     let q14 : ℝ := Cash.Proof.pre (Nat.cast q4) 1 Cash.Proof.eps
     let q15 := Cash.Proof.leaf ⟨1, 0, 0⟩ q14
     let q16 := Cash.Proof.pre (Cash.L.Lg q15) 1 Cash.Proof.eps
     let q17 := Cash.Proof.node q13 (Cash.Proof.leaf ⟨0, 1, 0⟩ q16)
     let q20 : ℝ := Nat.cast q3
     let q21 := Cash.Proof.pre q20 1 Cash.Proof.eps
     let q22 := Cash.Proof.leaf ⟨1, 0, 0⟩ q21
     have q23 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q8) (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (Nat.cast q4)) q23 (@Cash.Proof.azr ℝ q8 q15)
     have q25 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q24 (@Cash.Rules.natNonneg ℝ q8 q4)
     let q27 := Cash.Proof.pre q20 1 q14
     let q28 := Cash.Proof.leaf ⟨1, 0, 0⟩ q27
     let q30 := Cash.Proof.pre q6 1 Cash.Proof.eps
     have q31 := And.right (And.right (@Cash.Rules.inv_rule ℝ q8 q5))
     let q37 := Cash.Proof.pre q5 1 Cash.Proof.eps
     have q38 := @Cash.Proof.cLeaf ℝ q8 q37 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q39 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 q5) q38
     have q40 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ q37)
     have q41 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q8) q39 q40
     have q43 := And.right (And.right (And.right (Dial.geo t.toDial)))
     have q44 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q5 _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q5) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q8) (@Cash.Proof.azl ℝ q8 Cash.Proof.z))
       (@Cash.Proof.azr ℝ _ _)) (And.right (And.right (And.right q43)))
     have q46 := fun (q36 : q5 ≤ 0) => have q42 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q41 q36 :); have q45 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q42) (Cash.L.negD _ _ 1 q38 (Cash.L.packD _ _ q44)) :); (Cash.L.botD _ q45 :)
     have q47 := fun (q29 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q30) 6) => have q35 := (fun (q32 : 0 < q5⁻¹) => have q33 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.invOther ℝ _ q5 q5 _ _
       (@Cash.Proof.normAtom ℝ _ q5) (@Cash.Proof.normAtom ℝ _ q5) (@Cash.Proof.normAtom ℝ _ q6)) q23 (@Cash.Proof.azr ℝ _ _)) q32 :); have q34 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q33) q29 :); (Cash.L.botD _ q34 :) :);
       (Or.elim (And.left q31) q35 q46 :)
     have q48 := Cash.Proof.preL q20 _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q14)
     have q49 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q48 rfl
     have q50 := @Cash.Proof.normMul ℝ _ q20 (Nat.cast q4) q22 q15 q28 (@Cash.Proof.normAtom ℝ q8 q20) (@Cash.Proof.normAtom ℝ q8 (Nat.cast q4)) q49
     have q51 := @Cash.Proof.cLeaf ℝ q8 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q52 := @Cash.Proof.normNeg ℝ _ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q30) (Cash.Proof.leaf ⟨0, 1, 0⟩ q30) (@Cash.Proof.normAtom ℝ q8 q6) q51
     have q53 := @Cash.Proof.ajs ℝ q8 q28 (Cash.Proof.leaf ⟨0, 1, 0⟩ q30)
     have q54 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.castNatMul ℝ q8 q3 q4) q50) q52 q53
     have q56 := @Cash.Proof.cLeaf ℝ q8 q30 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q57 := @Cash.Proof.cLeaf ℝ q8 q27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q58 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q30) q28 (Cash.Proof.leaf ⟨1, 0, 0⟩ q30) (Cash.Proof.leaf ⟨0, 1, 0⟩ q27) Cash.Proof.z Cash.Proof.z Cash.Proof.z q56 q57 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q59 := @Cash.Proof.cLeaf ℝ q8 q27 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q60 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q30) (Cash.Proof.leaf ⟨0, 1, 0⟩ q27) (Cash.Proof.leaf ⟨0, 1, 0⟩ q30) q28 Cash.Proof.z Cash.Proof.z Cash.Proof.z q51 q59 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q62 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q8 q6) (@Cash.Proof.normAtom ℝ _ _)
     have q63 := Cash.Proof.left0 _ _ _ _ _ q56 (@Cash.Proof.azl ℝ q8 q28)
     let q64 := Cash.Proof.pre (Real.log q6) 1 Cash.Proof.eps
     have q65 := @Cash.Proof.cLeaf ℝ q8 q64 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q66 := Cash.Proof.pre (Cash.L.Lg q28) 1 Cash.Proof.eps
     let q67 := Cash.Proof.leaf ⟨1, 0, 0⟩ q66
     have q68 := Cash.Proof.left0 _ _ _ _ _ q65 (@Cash.Proof.azl ℝ q8 q67)
     have q69 := @Cash.Proof.cLeaf ℝ q8 q64 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q70 := @Cash.Proof.cLeaf ℝ q8 q66 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q71 := Cash.Proof.both _ _ _ _ _ _ _ q69 q70 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     let q72 := Cash.Proof.leaf ⟨1, 0, 0⟩ q64
     let q73 := Cash.Proof.leaf ⟨0, 1, 0⟩ q66
     let q74 := Cash.Proof.node q72 q73
     have q81 := @Cash.Proof.cLeaf ℝ q8 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q82 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 (Nat.cast q4)) q81
     have q83 := @Cash.Proof.ajs ℝ q8 q11 (Cash.Proof.leaf ⟨0, 1, 0⟩ q14)
     have q84 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q9) q82 q83
     have q85 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q84 (Fits.count_slot (Stage.fits t.toStage))
     have q86 := @Cash.Proof.cLeaf ℝ q8 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q87 := @Cash.Proof.cLeaf ℝ q8 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q88 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q14) q11 q15 (Cash.Proof.leaf ⟨0, 1, 0⟩ q10) Cash.Proof.z Cash.Proof.z Cash.Proof.z q86 q87 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q89 := @Cash.Proof.cLeaf ℝ q8 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q90 := @Cash.Proof.both ℝ _ q15 (Cash.Proof.leaf ⟨0, 1, 0⟩ q10) (Cash.Proof.leaf ⟨0, 1, 0⟩ q14) q11 Cash.Proof.z Cash.Proof.z Cash.Proof.z q81 q89 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q91 := Cash.L.negD _ _ 6 q90 (Cash.L.negD _ _ 5 q88 (Cash.L.packD _ _ q85))
     have q95 := @Cash.Proof.hpos ℝ q8 (⟨100000000, 0, 69314718⟩) rfl
     have q96 := @Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
     have q97 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q98 := @Cash.Proof.azr ℝ q8 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
     have q99 := Cash.L.log2Upper _ _ q96 (Cash.Proof.left1 _ _ _ _ _ q97 q98)
     have q100 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
     have q101 := @Cash.Proof.epsR ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
     have q102 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q101 rfl
     have q103 := Cash.Proof.mulL _ _ _ _ _ _ q100 q102 (@Cash.Proof.aj ℝ _ _ _)
     have q104 := Cash.L.posScaleD _ _ _ 1 q95 q103 (Cash.L.packD _ _ q99)
     have q105 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
       ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q104
     have q106 := @Cash.Proof.hpos ℝ q8 (⟨17096767762289329581671688, 0, 17856⟩) rfl
     have q107 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨17096767762289329581671688, 0, 17856⟩) (⟨17096767762289329581671688, 0, 17856⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
     have q108 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨17096767762289329581671688, 0, 17856⟩) (⟨0, 24665421729963775200000000, 17856⟩) q101 rfl
     have q109 := Cash.Proof.mulL _ _ _ _ _ _ q107 q108 (@Cash.Proof.aj ℝ _ _ _)
     let q110 : ℝ := Nat.cast q2.d
     let q111 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q110 50000 Cash.Proof.eps)
     let q112 := Cash.Proof.pre q110 100000 Cash.Proof.eps
     let q113 := Cash.Proof.leaf ⟨1, 0, 0⟩ q112
     have q114 := Cash.Proof.preB q110 _ _ _ 50000 50000 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
     have q115 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q114 rfl
     let q116 := Cash.Proof.pre (Cash.L.Lg q111) 1 Cash.Proof.eps
     have q117 := @Cash.Proof.aLeaf ℝ q8 q116 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q118 := @Cash.Proof.cLeaf ℝ q8 q116 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q119 := Cash.Proof.pre (Cash.L.Lg q113) 1 Cash.Proof.eps
     let q120 := Cash.Proof.leaf ⟨1, 0, 0⟩ q119
     have q121 := Cash.Proof.left1 _ _ _ _ _ q118 (@Cash.Proof.azr ℝ q8 q120)
     have q122 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q111) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q113) q115 q117 q121
     have q123 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨9998000, 0, 0⟩) (⟨9998000, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q119) rfl
     have q124 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨9998000, 0, 0⟩) (⟨0, 19996000, 0⟩) (@Cash.Proof.epsR ℝ q8 q116) (@Eq.refl Bool true)
     let q125 := Cash.Proof.leaf ⟨9998000, 0, 0⟩ q119
     let q126 := Cash.Proof.leaf ⟨0, 19996000, 0⟩ q116
     have q127 := Cash.Proof.mulL _ _ _ _ _ _ q123 q124 (@Cash.Proof.aj ℝ q8 q125 q126)
     have q128 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q122)) q127
     have q129 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q105 q106 q109) q128 (@Cash.Proof.both ℝ _ _ _ q125 q126 _ _ _ (@Cash.Proof.aj ℝ _ _ q125) (@Cash.Proof.ajs ℝ _ _ q126) (@Cash.Proof.aj ℝ _ _ _))
     let q130 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q9 19 Cash.Proof.eps)
     let q131 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q9 38 Cash.Proof.eps)
     have q132 := Cash.Proof.preB q9 _ _ _ 19 19 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
     have q133 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q132 rfl
     let q134 := Cash.Proof.pre (Cash.L.Lg q130) 1 Cash.Proof.eps
     have q135 := @Cash.Proof.aLeaf ℝ q8 q134 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q136 := @Cash.Proof.cLeaf ℝ q8 q134 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q137 := Cash.Proof.pre (Cash.L.Lg q131) 1 Cash.Proof.eps
     let q138 := Cash.Proof.leaf ⟨1, 0, 0⟩ q137
     have q139 := Cash.Proof.left1 _ _ _ _ _ q136 (@Cash.Proof.azr ℝ q8 q138)
     have q140 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q130) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q131) q133 q135 q139
     have q141 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨256, 0, 0⟩) (⟨256, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q137) (@Eq.refl Bool true)
     have q142 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨256, 0, 0⟩) (⟨0, 512, 0⟩) (@Cash.Proof.epsR ℝ q8 q134) (@Eq.refl Bool true)
     let q143 := Cash.Proof.leaf ⟨256, 0, 0⟩ q137
     let q144 := Cash.Proof.leaf ⟨0, 512, 0⟩ q134
     have q145 := Cash.Proof.mulL _ _ _ _ _ _ q141 q142 (@Cash.Proof.aj ℝ q8 q143 q144)
     have q146 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q140)) q145
     have q147 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q129 q146 (@Cash.Proof.right0 ℝ _ q143 q144 _ _ _ (@Cash.Proof.left0 ℝ _ _ _ q143 _ _ (@Cash.Proof.aj ℝ _ _ q143) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ q144))
     let q148 := q2.s
     let q149 := q148⁻¹
     let q150 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q149 31 Cash.Proof.eps)
     let q151 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q149 62 Cash.Proof.eps)
     have q152 := Cash.Proof.preB q149 _ _ _ 31 31 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
     have q153 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q152 rfl
     let q154 := Cash.Proof.pre (Cash.L.Lg q150) 1 Cash.Proof.eps
     have q155 := @Cash.Proof.aLeaf ℝ q8 q154 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q156 := @Cash.Proof.cLeaf ℝ q8 q154 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q157 := Cash.Proof.pre (Cash.L.Lg q151) 1 Cash.Proof.eps
     let q158 := Cash.Proof.leaf ⟨1, 0, 0⟩ q157
     have q159 := Cash.Proof.left1 _ _ _ _ _ q156 (@Cash.Proof.azr ℝ q8 q158)
     have q160 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q150) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q151) q153 q155 q159
     have q161 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨159968, 0, 0⟩) (⟨159968, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q157) (@Eq.refl Bool true)
     have q162 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨159968, 0, 0⟩) (⟨0, 319936, 0⟩) (@Cash.Proof.epsR ℝ q8 q154) (@Eq.refl Bool true)
     let q163 := Cash.Proof.leaf ⟨159968, 0, 0⟩ q157
     let q164 := Cash.Proof.leaf ⟨0, 319936, 0⟩ q154
     have q165 := Cash.Proof.mulL _ _ _ _ _ _ q161 q162 (@Cash.Proof.aj ℝ q8 q163 q164)
     have q166 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q160)) q165
     let q167 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨17096767762289329581671688, 0, 17856⟩ Cash.Proof.eps) q125) q143
     let q168 := Cash.Proof.node q167 q163
     have q169 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q167 q163) (@Cash.Proof.aj ℝ q8 q168 q164)
     let q170 := Cash.Proof.node q168 q164
     let q171 := Cash.Proof.node q126 (Cash.Proof.leaf ⟨0, 24665421729963775200000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q172 := Cash.Proof.left0 _ _ _ _ _ q169 (@Cash.Proof.aj ℝ q8 q170 q171)
     have q173 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q170 q171) q144
     have q174 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q147 q166 (Cash.Proof.left0 _ _ _ _ _ q172 q173)
     let q175 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q110 1562 Cash.Proof.eps)
     let q176 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q110 3124 Cash.Proof.eps)
     have q177 := Cash.Proof.preB q110 _ _ _ 1562 1562 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
     have q178 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q177 rfl
     let q179 := Cash.Proof.pre (Cash.L.Lg q175) 1 Cash.Proof.eps
     have q180 := @Cash.Proof.aLeaf ℝ q8 q179 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q181 := @Cash.Proof.cLeaf ℝ q8 q179 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q182 := Cash.Proof.pre (Cash.L.Lg q176) 1 Cash.Proof.eps
     let q183 := Cash.Proof.leaf ⟨1, 0, 0⟩ q182
     have q184 := Cash.Proof.left1 _ _ _ _ _ q181 (@Cash.Proof.azr ℝ q8 q183)
     have q185 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q175) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q176) q178 q180 q184
     have q186 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨319936000, 0, 0⟩) (⟨319936000, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q182) (@Eq.refl Bool true)
     have q187 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨319936000, 0, 0⟩) (⟨0, 639872000, 0⟩) (@Cash.Proof.epsR ℝ q8 q179) (@Eq.refl Bool true)
     let q188 := Cash.Proof.leaf ⟨319936000, 0, 0⟩ q182
     let q189 := Cash.Proof.leaf ⟨0, 639872000, 0⟩ q179
     have q190 := Cash.Proof.mulL _ _ _ _ _ _ q186 q187 (@Cash.Proof.aj ℝ q8 q188 q189)
     have q191 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q185)) q190
     have q192 := @Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)
     have q193 := @Cash.Proof.epsL ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
     have q194 := Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 0⟩) (⟨248776, 0, 0⟩) q193 rfl
     have q195 := @Cash.Proof.epsL ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
     have q196 := Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 0⟩) (⟨17857, 0, 0⟩) q195 (@Eq.refl Bool true)
     have q197 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 248776, 0⟩) (⟨248776, 0, 0⟩) rfl
     have q198 := @Cash.Proof.azr ℝ q8 (Cash.Proof.leaf ⟨17857, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q199 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q96 q192 (@Cash.Proof.hpos ℝ q8 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q8 (⟨15625, 0, 0⟩) rfl) q194 q196 (Cash.Proof.left1 _ _ _ _ _ q197 q198) (@Eq.refl Bool true)
     have q200 := Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 0⟩) (⟨1, 0, 17856⟩) (⟨0, 248776, 17856⟩) q101 rfl
     have q201 := @Cash.Proof.epsR ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
     have q202 := Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 17856⟩) (⟨1, 0, 0⟩) q201 (@Eq.refl Bool true)
     have q203 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 248776, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
       ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q204 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 17856⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q202 q200 q203) (Cash.L.packD _ _ q199)
     have q205 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 248776, 17856⟩ (Cash.Proof.pre (Cash.L.Lg
       (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q204
     have q206 := Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 17856⟩) (⟨999800000000, 0, 0⟩) (⟨0, 248726244800000000, 17856⟩) q101 rfl
     have q207 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨999800000000, 0, 0⟩) (⟨999800000000, 0, 0⟩) q201 rfl
     have q208 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨999800000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 248726244800000000, 17856⟩ (Cash.Proof.pre
       (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q209 := Cash.Proof.hmul _ _ _ _ _ q205 (@Cash.Proof.hpos ℝ q8 (⟨999800000000, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q207 q206 q208)
     have q210 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q191 q209 (@Cash.Proof.left0 ℝ _ q188 q189 _ _ _ (@Cash.Proof.right0 ℝ _ _ _ q188 _ _ (@Cash.Proof.aj ℝ _ q188 _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ q189))
     let q212 := Cash.Proof.leaf ⟨1, 0, 0⟩ q154
     let q213 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q149 30 Cash.Proof.eps)
     let q214 := Cash.Proof.pre (Cash.L.Lg q213) 1 Cash.Proof.eps
     let q215 := Cash.Proof.pre (Real.log q149) 1 Cash.Proof.eps
     let q216 := Cash.Proof.leaf ⟨0, 1, 0⟩ q215
     let q217 := Cash.Proof.node (Cash.Proof.node q212 (Cash.Proof.leaf ⟨0, 1, 0⟩ q214)) q216
     have q218 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q8 q149) (@Cash.Proof.normAtom ℝ _ _)
     have q219 := Cash.Proof.preB q149 _ _ _ 30 1 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
     have q220 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q219 rfl
     let q221 := Cash.Proof.leaf ⟨1, 0, 0⟩ q214
     let q222 := Cash.Proof.leaf ⟨1, 0, 0⟩ q215
     have q223 := @Cash.Proof.cLeaf ℝ q8 q215 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q224 := @Cash.Proof.cLeaf ℝ q8 q214 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q225 := @Cash.Proof.left1 ℝ _ q212 (Cash.Proof.leaf ⟨0, 1, 0⟩ q214) q221 Cash.Proof.z q212 q224 (@Cash.Proof.azr ℝ q8 q212)
     have q226 := Cash.Proof.both _ _ _ _ _ _ _ q225 q223 (@Cash.Proof.azr ℝ q8 q212)
     have q227 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q213) q218 (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q150) q220 (@Cash.Proof.aj ℝ q8 q221 q222) q226
     let q231 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q149 15 Cash.Proof.eps)
     let q233 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q149 14 Cash.Proof.eps)
     let q235 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q149 7 Cash.Proof.eps)
     let q237 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q149 6 Cash.Proof.eps)
     let q239 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q149 3 Cash.Proof.eps)
     let q241 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q149 2 Cash.Proof.eps)
     let q243 := Cash.Proof.pre q149 1 Cash.Proof.eps
     let q244 := Cash.Proof.leaf ⟨1, 0, 0⟩ q243
     have q245 := And.right (And.right (@Cash.Rules.inv_rule ℝ q8 q148))
     have q247 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.invOther ℝ _ q148 q148 _ q244 (@Cash.Proof.normAtom ℝ _ q148) (@Cash.Proof.normAtom ℝ _ q148) (@Cash.Proof.normAtom ℝ q8 q149)) q23 (@Cash.Proof.azr ℝ q8 q244)
     let q252 := Cash.Proof.pre q148 1 Cash.Proof.eps
     have q253 := @Cash.Proof.cLeaf ℝ q8 q252 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q254 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 q148) q253
     have q255 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ q252)
     have q256 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q8) q254 q255
     have q258 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q148 _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q148) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q8) (@Cash.Proof.azl ℝ q8 Cash.Proof.z))
       (@Cash.Proof.azr ℝ _ _)) (And.left (And.right (Dial.geo t.toDial)))
     have q260 := fun (q251 : q148 ≤ 0) => have q257 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q256 q251 :); have q259 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q257) (Cash.L.negD _ _ 1 q253 (Cash.L.packD _ _ q258)) :);
       (Cash.L.botD _ q259 :)
     have q261 := fun (q242 : Cash.L.D q244 6) => have q250 := (fun (q246 : 0 < q148⁻¹) => have q248 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q247 q246 :); have q249 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q248) q242 :);
       (Cash.L.botD _ q249 :) :); (Or.elim (And.left q245) q250 q260 :)
     have q262 := Cash.Proof.preB q149 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
     have q263 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q262 rfl
     have q265 := fun (q240 : Cash.L.D q241 6) => Cash.L.Product.conflict _ _ _ q263 _ _ _ (Cash.L.refute _ _ q261) (Cash.L.refute _ _ q261) q240 (@Eq.refl Bool true)
     have q266 := Cash.Proof.preB q149 _ _ _ 2 1 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
     have q267 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q266 rfl
     have q269 := fun (q238 : Cash.L.D q239 6) => Cash.L.Product.conflict _ _ _ q267 _ _ _ (Cash.L.refute _ _ q265) (Cash.L.refute _ _ q261) q238 (@Eq.refl Bool true)
     have q270 := Cash.Proof.preB q149 _ _ _ 3 3 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
     have q271 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q270 rfl
     have q273 := fun (q236 : Cash.L.D q237 6) => Cash.L.Product.conflict _ _ _ q271 _ _ _ (Cash.L.refute _ _ q269) (Cash.L.refute _ _ q269) q236 (@Eq.refl Bool true)
     have q274 := Cash.Proof.preB q149 _ _ _ 6 1 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
     have q275 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q274 rfl
     have q277 := fun (q234 : Cash.L.D q235 6) => Cash.L.Product.conflict _ _ _ q275 _ _ _ (Cash.L.refute _ _ q273) (Cash.L.refute _ _ q261) q234 (@Eq.refl Bool true)
     have q278 := Cash.Proof.preB q149 _ _ _ 7 7 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
     have q279 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q278 rfl
     have q281 := fun (q232 : Cash.L.D q233 6) => Cash.L.Product.conflict _ _ _ q279 _ _ _ (Cash.L.refute _ _ q277) (Cash.L.refute _ _ q277) q232 (@Eq.refl Bool true)
     have q282 := Cash.Proof.preB q149 _ _ _ 14 1 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
     have q283 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q282 rfl
     have q285 := fun (q230 : Cash.L.D q231 6) => Cash.L.Product.conflict _ _ _ q283 _ _ _ (Cash.L.refute _ _ q281) (Cash.L.refute _ _ q261) q230 (@Eq.refl Bool true)
     have q286 := Cash.Proof.preB q149 _ _ _ 15 15 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
     have q287 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q286 rfl
     have q289 := fun (q229 : Cash.L.D q213 6) => Cash.L.Product.conflict _ _ _ q287 _ _ _ (Cash.L.refute _ _ q285) (Cash.L.refute _ _ q285) q229 (@Eq.refl Bool true)
     have q291 := fun (q228 : Cash.L.D q150 6) => Cash.L.Product.conflict _ _ _ q220 _ _ _ (Cash.L.refute _ _ q289) (Cash.L.refute _ _ q261) q228 rfl
     have q292 := @Cash.L.weaken ℝ _ q150 1 3 rfl (Cash.L.refute _ _ q291)
     have q293 := fun (q211 : Cash.L.D q217 3) => Cash.L.orClash _ _ _ _ q227 q292 q211
     have q294 := @Cash.L.unpackD ℝ q8 q217 Cash.Proof.Kind.eq (Cash.L.refute _ _ q293)
     have q295 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨319936, 0, 0⟩) (⟨0, 319936, 0⟩) (@Cash.Proof.epsR ℝ q8 q215) rfl
     have q296 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨319936, 0, 0⟩) (⟨319936, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q154) rfl
     have q297 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨319936, 0, 0⟩) (⟨0, 319936, 0⟩) (@Cash.Proof.epsR ℝ q8 q214) (@Eq.refl Bool true)
     let q298 := Cash.Proof.leaf ⟨319936, 0, 0⟩ q154
     let q299 := Cash.Proof.leaf ⟨0, 319936, 0⟩ q214
     have q300 := Cash.Proof.mulL _ _ _ _ _ _ q296 q297 (@Cash.Proof.aj ℝ q8 q298 q299)
     let q301 := Cash.Proof.leaf ⟨0, 319936, 0⟩ q215
     have q302 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q298 q299) q301
     have q303 := Cash.Proof.heqMul _ _ _ q294 (Cash.Proof.mulL _ _ _ _ _ _ q300 q295 q302)
     let q304 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q149 125 Cash.Proof.eps)
     let q305 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q149 250 Cash.Proof.eps)
     have q306 := Cash.Proof.preB q149 _ _ _ 125 125 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
     have q307 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q306 rfl
     let q308 := Cash.Proof.pre (Cash.L.Lg q304) 1 Cash.Proof.eps
     have q309 := @Cash.Proof.aLeaf ℝ q8 q308 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q310 := @Cash.Proof.cLeaf ℝ q8 q308 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q311 := Cash.Proof.pre (Cash.L.Lg q305) 1 Cash.Proof.eps
     let q312 := Cash.Proof.leaf ⟨1, 0, 0⟩ q311
     have q313 := Cash.Proof.left1 _ _ _ _ _ q310 (@Cash.Proof.azr ℝ q8 q312)
     have q314 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q304) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q305) q307 q309 q313
     have q315 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨39992, 0, 0⟩) (⟨39992, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q311) (@Eq.refl Bool true)
     have q316 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨39992, 0, 0⟩) (⟨0, 79984, 0⟩) (@Cash.Proof.epsR ℝ q8 q308) (@Eq.refl Bool true)
     let q317 := Cash.Proof.leaf ⟨39992, 0, 0⟩ q311
     let q318 := Cash.Proof.leaf ⟨0, 79984, 0⟩ q308
     have q319 := Cash.Proof.mulL _ _ _ _ _ _ q315 q316 (@Cash.Proof.aj ℝ q8 q317 q318)
     have q320 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q314)) q319
     let q321 := Cash.Proof.node q298 q317
     have q322 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q298 q317) (@Cash.Proof.aj ℝ q8 q321 q299)
     let q323 := Cash.Proof.node q321 q299
     have q324 := Cash.Proof.right0 _ _ _ _ _ q322 (@Cash.Proof.aj ℝ q8 q323 q318)
     have q325 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q323 q318) q301
     have q326 := Cash.Proof.hadd _ _ _ _ _ q303 q320 (Cash.Proof.left0 _ _ _ _ _ q324 q325)
     let q327 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q9 78 Cash.Proof.eps)
     let q328 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q9 156 Cash.Proof.eps)
     have q329 := Cash.Proof.preB q9 _ _ _ 78 78 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
     have q330 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q329 rfl
     let q331 := Cash.Proof.pre (Cash.L.Lg q327) 1 Cash.Proof.eps
     have q332 := @Cash.Proof.aLeaf ℝ q8 q331 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q333 := @Cash.Proof.cLeaf ℝ q8 q331 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q334 := Cash.Proof.pre (Cash.L.Lg q328) 1 Cash.Proof.eps
     let q335 := Cash.Proof.leaf ⟨1, 0, 0⟩ q334
     have q336 := Cash.Proof.left1 _ _ _ _ _ q333 (@Cash.Proof.azr ℝ q8 q335)
     have q337 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q327) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q328) q330 q332 q336
     have q338 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨64, 0, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q334) (@Eq.refl Bool true)
     have q339 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨64, 0, 0⟩) (⟨0, 128, 0⟩) (@Cash.Proof.epsR ℝ q8 q331) (@Eq.refl Bool true)
     let q340 := Cash.Proof.leaf ⟨64, 0, 0⟩ q334
     let q341 := Cash.Proof.leaf ⟨0, 128, 0⟩ q331
     have q342 := Cash.Proof.mulL _ _ _ _ _ _ q338 q339 (@Cash.Proof.aj ℝ q8 q340 q341)
     have q343 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q337)) q342
     let q344 := Cash.Proof.node q321 q340
     have q345 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q321 q340) (@Cash.Proof.aj ℝ q8 q344 q299)
     let q346 := Cash.Proof.node q344 q299
     have q347 := Cash.Proof.left0 _ _ _ _ _ q345 (@Cash.Proof.aj ℝ q8 q346 q318)
     have q348 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q346 q318) (Cash.Proof.node q341 q301)
     have q349 := Cash.Proof.both _ _ _ _ _ _ _ q347 (@Cash.Proof.ajs ℝ q8 q301 q341) q348
     have q350 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q326 q343 q349
     let q351 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q110 48 Cash.Proof.eps)
     let q352 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q110 96 Cash.Proof.eps)
     have q353 := Cash.Proof.preB q110 _ _ _ 48 48 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
     have q354 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q353 rfl
     let q355 := Cash.Proof.pre (Cash.L.Lg q351) 1 Cash.Proof.eps
     have q356 := @Cash.Proof.aLeaf ℝ q8 q355 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q357 := @Cash.Proof.cLeaf ℝ q8 q355 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q358 := Cash.Proof.pre (Cash.L.Lg q352) 1 Cash.Proof.eps
     let q359 := Cash.Proof.leaf ⟨1, 0, 0⟩ q358
     have q360 := Cash.Proof.left1 _ _ _ _ _ q357 (@Cash.Proof.azr ℝ q8 q359)
     have q361 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q351) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q352) q354 q356 q360
     have q362 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10237952000, 0, 0⟩) (⟨10237952000, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q358) (@Eq.refl Bool true)
     have q363 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨10237952000, 0, 0⟩) (⟨0, 20475904000, 0⟩) (@Cash.Proof.epsR ℝ q8 q355) (@Eq.refl Bool true)
     let q364 := Cash.Proof.leaf ⟨10237952000, 0, 0⟩ q358
     let q365 := Cash.Proof.leaf ⟨0, 20475904000, 0⟩ q355
     have q366 := Cash.Proof.mulL _ _ _ _ _ _ q362 q363 (@Cash.Proof.aj ℝ q8 q364 q365)
     have q367 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q361)) q366
     let q368 := Cash.Proof.node q344 q364
     have q369 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q344 q364) (@Cash.Proof.aj ℝ q8 q368 q299)
     let q370 := Cash.Proof.node q368 q299
     have q371 := Cash.Proof.left0 _ _ _ _ _ q369 (@Cash.Proof.aj ℝ q8 q370 q318)
     let q372 := Cash.Proof.node q365 q301
     have q373 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q301 q365) (@Cash.Proof.aj ℝ q8 q341 q372)
     have q374 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q370 q318) (Cash.Proof.node q341 q372)
     have q375 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q350 q367 (Cash.Proof.both _ _ _ _ _ _ _ q371 q373 q374)
     let q376 := Cash.Proof.pre (Cash.L.Lg q231) 1 Cash.Proof.eps
     have q377 := @Cash.Proof.aLeaf ℝ q8 q376 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q378 := @Cash.Proof.cLeaf ℝ q8 q376 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q379 := @Cash.Proof.left1 ℝ _ q221 (Cash.Proof.leaf ⟨0, 2, 0⟩ q376) (Cash.Proof.leaf ⟨2, 0, 0⟩ q376) Cash.Proof.z q221 q378 (@Cash.Proof.azr ℝ q8 q221)
     have q380 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q231) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q213) q287 q377 q379
     have q381 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨319936, 0, 0⟩) (⟨319936, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q214) rfl
     have q382 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨319936, 0, 0⟩) (⟨0, 639872, 0⟩) (@Cash.Proof.epsR ℝ q8 q376) (@Eq.refl Bool true)
     let q383 := Cash.Proof.leaf ⟨0, 639872, 0⟩ q376
     have q384 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨319936, 0, 0⟩ q214) q383
     have q385 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q380)) (Cash.Proof.mulL _ _ _ _ _ _ q381 q382 q384)
     let q387 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q9 625 Cash.Proof.eps)
     let q388 := Cash.Proof.pre (Cash.L.Lg q387) 1 Cash.Proof.eps
     let q389 := Cash.Proof.leaf ⟨1, 0, 0⟩ q388
     let q390 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q9 624 Cash.Proof.eps)
     let q391 := Cash.Proof.pre (Cash.L.Lg q390) 1 Cash.Proof.eps
     let q392 := Cash.Proof.leaf ⟨0, 1, 0⟩ q12
     let q393 := Cash.Proof.node q389 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q391) q392)
     have q394 := Cash.Proof.preB q9 _ _ _ 624 1 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
     have q395 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q394 rfl
     let q396 := Cash.Proof.leaf ⟨1, 0, 0⟩ q391
     have q397 := @Cash.Proof.cLeaf ℝ q8 q391 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q398 := @Cash.Proof.cLeaf ℝ q8 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q399 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q391) q392 q396 q13 Cash.Proof.z Cash.Proof.z Cash.Proof.z q397 q398 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q400 := Cash.Proof.left1 _ _ _ _ _ q399 (@Cash.Proof.azr ℝ q8 q389)
     have q401 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q390) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q11) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q387) q395
       (@Cash.Proof.aj ℝ q8 q396 q13) q400
     let q405 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q9 312 Cash.Proof.eps)
     let q409 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q9 39 Cash.Proof.eps)
     let q413 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q9 18 Cash.Proof.eps)
     let q415 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q9 9 Cash.Proof.eps)
     let q417 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q9 8 Cash.Proof.eps)
     let q419 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q9 4 Cash.Proof.eps)
     let q421 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q9 2 Cash.Proof.eps)
     have q423 := @Cash.Proof.cLeaf ℝ q8 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q424 := @Cash.Proof.normNeg ℝ _ q20 q22 (Cash.Proof.leaf ⟨0, 1, 0⟩ q21) (@Cash.Proof.normAtom ℝ q8 q20) q423
     have q425 := @Cash.Proof.ajs ℝ q8 q11 (Cash.Proof.leaf ⟨0, 1, 0⟩ q21)
     have q426 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q9) q424 q425
     have q427 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q426 (Fits.count_brick (Stage.fits t.toStage))
     have q428 := @Cash.Proof.cLeaf ℝ q8 q21 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q429 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q21) q11 q22 (Cash.Proof.leaf ⟨0, 1, 0⟩ q10) Cash.Proof.z Cash.Proof.z Cash.Proof.z q428 q87 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q430 := Cash.Proof.both _ _ _ _ _ _ _ q423 q89 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q431 := Cash.L.negD _ _ 6 q430 (Cash.L.negD _ _ 5 q429 (Cash.L.packD _ _ q427))
     have q432 := Cash.Proof.left0 _ _ _ _ _ q428 (@Cash.Proof.azl ℝ q8 q11)
     let q433 := Cash.Proof.pre (Cash.L.Lg q22) 1 Cash.Proof.eps
     have q434 := @Cash.Proof.cLeaf ℝ q8 q433 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q435 := Cash.Proof.left0 _ _ _ _ _ q434 (@Cash.Proof.azl ℝ q8 q13)
     have q436 := @Cash.Proof.cLeaf ℝ q8 q433 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q437 := Cash.Proof.both _ _ _ _ _ _ _ q436 q398 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     let q438 := Cash.Proof.leaf ⟨1, 0, 0⟩ q433
     let q439 := Cash.Proof.node q438 q392
     have q442 := Cash.Proof.preB q9 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
     have q443 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q442 rfl
     have q446 := Cash.Proof.preB q9 _ _ _ 2 2 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
     have q447 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q446 rfl
     have q450 := Cash.Proof.preB q9 _ _ _ 4 4 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
     have q451 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q450 rfl
     have q454 := Cash.Proof.preB q9 _ _ _ 8 1 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
     have q455 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q454 rfl
     have q458 := Cash.Proof.preB q9 _ _ _ 9 9 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
     have q459 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q458 rfl
     have q462 := Cash.Proof.preB q9 _ _ _ 18 1 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
     have q463 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q462 rfl
     have q468 := Cash.Proof.preB q9 _ _ _ 38 1 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
     have q469 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q468 rfl
     have q472 := Cash.Proof.preB q9 _ _ _ 39 39 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
     have q473 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q472 rfl
     have q478 := Cash.Proof.preB q9 _ _ _ 156 156 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
     have q479 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q478 rfl
     have q482 := Cash.Proof.preB q9 _ _ _ 312 312 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
     have q483 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q482 rfl
     have q491 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q388) (@Eq.refl Bool true)
     have q492 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) (@Cash.Proof.epsR ℝ q8 q391) (@Eq.refl Bool true)
     have q493 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) (@Cash.Proof.epsR ℝ q8 q12) rfl
     let q494 := Cash.Proof.leaf ⟨0, 16, 0⟩ q391
     let q495 := Cash.Proof.leaf ⟨0, 16, 0⟩ q12
     have q496 := Cash.Proof.mulL _ _ _ _ _ _ q492 q493 (@Cash.Proof.aj ℝ q8 q494 q495)
     let q497 := Cash.Proof.leaf ⟨16, 0, 0⟩ q388
     have q498 := @Cash.Proof.aj ℝ q8 q497 (Cash.Proof.node q494 q495)
     have q501 := @Cash.Proof.cLeaf ℝ q8 q214 (⟨0, 319936, 0⟩) (⟨319936, 0, 0⟩) rfl
     have q502 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨319936, 0, 0⟩ q214) q497 q299 Cash.Proof.z q497 q501 (@Cash.Proof.azl ℝ q8 q497)
     have q503 := Cash.Proof.left1 _ _ _ _ _ q502 (@Cash.Proof.aj ℝ q8 q368 q497)
     let q504 := Cash.Proof.node q368 q497
     have q505 := Cash.Proof.left0 _ _ _ _ _ q503 (@Cash.Proof.aj ℝ q8 q504 q318)
     let q506 := Cash.Proof.node q383 q495
     let q507 := Cash.Proof.node q506 q301
     have q508 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q301 q506) (@Cash.Proof.aj ℝ q8 q365 q507)
     let q509 := Cash.Proof.node q494 q341
     let q510 := Cash.Proof.node q365 q507
     have q511 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q341 q494) q508 (@Cash.Proof.aj ℝ q8 q509 q510)
     have q512 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q504 q318) (Cash.Proof.node q509 q510)
     have q514 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.leaf ⟨0, 248726244800000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q506
     let q515 := Cash.Proof.node q506 (Cash.Proof.leaf ⟨0, 248726244800000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q516 := Cash.Proof.right0 _ _ _ _ _ q514 (@Cash.Proof.aj ℝ q8 q515 q301)
     let q517 := Cash.Proof.node q515 q301
     have q518 := Cash.Proof.right1 _ _ _ _ _ q516 (@Cash.Proof.aj ℝ q8 q365 q517)
     let q519 := Cash.Proof.node q365 q517
     have q520 := Cash.Proof.right1 _ _ _ _ _ q518 (@Cash.Proof.aj ℝ q8 q509 q519)
     let q521 := Cash.Proof.node q188 (Cash.Proof.leaf ⟨999800000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     let q522 := Cash.Proof.node q521 q504
     have q523 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q521 q504) (@Cash.Proof.aj ℝ q8 q522 q318)
     let q524 := Cash.Proof.node q522 q318
     let q525 := Cash.Proof.node q509 q519
     have q526 := Cash.Proof.both _ _ _ _ _ _ _ q523 q520 (@Cash.Proof.aj ℝ q8 q524 q525)
     have q527 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q524 q525) q189
     let q529 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q110 12500 Cash.Proof.eps)
     let q530 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q110 25000 Cash.Proof.eps)
     have q531 := Cash.Proof.preB q110 _ _ _ 12500 12500 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
     have q532 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q531 rfl
     let q533 := Cash.Proof.pre (Cash.L.Lg q529) 1 Cash.Proof.eps
     have q534 := @Cash.Proof.aLeaf ℝ q8 q533 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q535 := @Cash.Proof.cLeaf ℝ q8 q533 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q536 := Cash.Proof.pre (Cash.L.Lg q530) 1 Cash.Proof.eps
     let q537 := Cash.Proof.leaf ⟨1, 0, 0⟩ q536
     have q538 := Cash.Proof.left1 _ _ _ _ _ q535 (@Cash.Proof.azr ℝ q8 q537)
     have q539 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q529) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q530) q532 q534 q538
     have q540 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨39992000, 0, 0⟩) (⟨39992000, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q536) (@Eq.refl Bool true)
     have q541 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨39992000, 0, 0⟩) (⟨0, 79984000, 0⟩) (@Cash.Proof.epsR ℝ q8 q533) (@Eq.refl Bool true)
     let q542 := Cash.Proof.leaf ⟨39992000, 0, 0⟩ q536
     let q543 := Cash.Proof.leaf ⟨0, 79984000, 0⟩ q533
     have q544 := Cash.Proof.mulL _ _ _ _ _ _ q540 q541 (@Cash.Proof.aj ℝ q8 q542 q543)
     have q545 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q539)) q544
     let q547 := Cash.Proof.leaf ⟨1, 0, 0⟩ q308
     let q548 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q149 124 Cash.Proof.eps)
     let q549 := Cash.Proof.pre (Cash.L.Lg q548) 1 Cash.Proof.eps
     let q550 := Cash.Proof.node (Cash.Proof.node q547 q216) (Cash.Proof.leaf ⟨0, 1, 0⟩ q549)
     have q551 := Cash.Proof.preB q149 _ _ _ 124 1 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
     have q552 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q551 rfl
     let q553 := Cash.Proof.leaf ⟨1, 0, 0⟩ q549
     have q554 := @Cash.Proof.left1 ℝ _ q547 q216 q222 Cash.Proof.z q547 q223 (@Cash.Proof.azr ℝ q8 q547)
     have q555 := @Cash.Proof.cLeaf ℝ q8 q549 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q556 := @Cash.Proof.both ℝ _ (Cash.Proof.node q547 q216) (Cash.Proof.leaf ⟨0, 1, 0⟩ q549) q222 q553 q547 Cash.Proof.z q547 q554 q555 (@Cash.Proof.azr ℝ q8 q547)
     have q557 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q548) q218 (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q304) q552 (@Cash.Proof.ajs ℝ q8 q553 q222) q556
     have q562 := fun (q560 : Cash.L.D q151 6) => Cash.L.Product.conflict _ _ _ q153 _ _ _ (Cash.L.refute _ _ q291) (Cash.L.refute _ _ q291) q560 rfl
     have q563 := Cash.Proof.preB q149 _ _ _ 62 62 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
     have q564 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q563 rfl
     have q566 := fun (q559 : Cash.L.D q548 6) => Cash.L.Product.conflict _ _ _ q564 _ _ _ (Cash.L.refute _ _ q562) (Cash.L.refute _ _ q562) q559 (@Eq.refl Bool true)
     have q568 := fun (q558 : Cash.L.D q304 6) => Cash.L.Product.conflict _ _ _ q552 _ _ _ (Cash.L.refute _ _ q566) (Cash.L.refute _ _ q261) q558 rfl
     have q569 := @Cash.L.weaken ℝ _ q304 1 3 rfl (Cash.L.refute _ _ q568)
     have q570 := fun (q546 : Cash.L.D q550 3) => Cash.L.orClash _ _ _ _ q557 q569 q546
     have q571 := @Cash.L.unpackD ℝ q8 q550 Cash.Proof.Kind.eq (Cash.L.refute _ _ q570)
     have q572 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨79984, 0, 0⟩) (⟨0, 79984, 0⟩) (@Cash.Proof.epsR ℝ q8 q549) rfl
     have q573 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨79984, 0, 0⟩) (⟨79984, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q308) rfl
     have q574 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨79984, 0, 0⟩) (⟨0, 79984, 0⟩) (@Cash.Proof.epsR ℝ q8 q215) rfl
     let q575 := Cash.Proof.leaf ⟨79984, 0, 0⟩ q308
     let q576 := Cash.Proof.leaf ⟨0, 79984, 0⟩ q215
     have q577 := Cash.Proof.mulL _ _ _ _ _ _ q573 q574 (@Cash.Proof.aj ℝ q8 q575 q576)
     let q578 := Cash.Proof.leaf ⟨0, 79984, 0⟩ q549
     have q579 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q575 q576) q578
     have q580 := Cash.Proof.heqMul _ _ _ q571 (Cash.Proof.mulL _ _ _ _ _ _ q577 q572 q579)
     let q581 := Cash.Proof.pre q110 1 Cash.Proof.eps
     let q582 := Cash.Proof.leaf ⟨1, 0, 0⟩ q581
     let q583 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q110 2 Cash.Proof.eps)
     have q584 := Cash.Proof.preB q110 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
     have q585 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q584 rfl
     let q586 := Cash.Proof.pre (Cash.L.Lg q582) 1 Cash.Proof.eps
     have q587 := @Cash.Proof.aLeaf ℝ q8 q586 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q588 := @Cash.Proof.cLeaf ℝ q8 q586 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q589 := Cash.Proof.pre (Cash.L.Lg q583) 1 Cash.Proof.eps
     let q590 := Cash.Proof.leaf ⟨1, 0, 0⟩ q589
     have q591 := Cash.Proof.left1 _ _ _ _ _ q588 (@Cash.Proof.azr ℝ q8 q590)
     have q592 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q582) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q583) q585 q587 q591
     have q593 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨327614464000, 0, 0⟩) (⟨327614464000, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q589) (@Eq.refl Bool true)
     have q594 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨327614464000, 0, 0⟩) (⟨0, 655228928000, 0⟩) (@Cash.Proof.epsR ℝ q8 q586) rfl
     let q595 := Cash.Proof.leaf ⟨327614464000, 0, 0⟩ q589
     let q596 := Cash.Proof.leaf ⟨0, 655228928000, 0⟩ q586
     have q597 := Cash.Proof.mulL _ _ _ _ _ _ q593 q594 (@Cash.Proof.aj ℝ q8 q595 q596)
     have q598 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q592)) q597
     let q599 := Cash.Proof.node q575 q595
     have q600 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q575 q595) (@Cash.Proof.aj ℝ q8 q599 q596)
     let q601 := Cash.Proof.node q599 q596
     have q602 := Cash.Proof.left0 _ _ _ _ _ q600 (@Cash.Proof.aj ℝ q8 q601 q576)
     have q603 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q601 q576) q578
     have q604 := Cash.Proof.hadd _ _ _ _ _ q580 q598 (Cash.Proof.left0 _ _ _ _ _ q602 q603)
     have q606 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
     have q607 := @Cash.Proof.aLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
     have q608 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
     have q609 := @Cash.Proof.aLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
     have q610 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
     have q611 := @Cash.Proof.aLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q612 := Cash.L.assemble _ _ _ _ _ _ q96 q96 (@Cash.Proof.hpos ℝ q8 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q8 (⟨2, 0, 0⟩) rfl) q610 q611
     have q613 := Cash.L.assemble _ _ _ _ _ _ q612 q96 (@Cash.Proof.hpos ℝ q8 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q8 (⟨2, 0, 0⟩) rfl) q608 q609
     have q614 := Cash.L.assemble _ _ _ _ _ _ q613 q613 (@Cash.Proof.hpos ℝ q8 (⟨8, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q8 (⟨8, 0, 0⟩) rfl) q606 q607
     have q615 := Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
     have q616 := Cash.L.assemble _ _ _ _ _ _ q614 q192 (@Cash.Proof.hpos ℝ q8 (⟨64, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q8 (⟨15625, 0, 0⟩) rfl) q615 (@Cash.Proof.ajs ℝ _ _ _)
     have q617 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
     have q618 := Cash.Proof.left0 _ _ _ _ _ q617 (@Cash.Proof.azl ℝ q8 q582)
     have q619 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
     have q620 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 0⟩) rfl)
     have q621 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q8 (⟨1000000, 0, 0⟩) rfl) q619 q620
     have q622 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
     have q623 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q8 1000000) q622
     have q624 := @Cash.Proof.ajs ℝ q8 q582 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps)
     have q625 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q110) q623 q624
     have q626 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q625 (And.left (Dial.geo t.toDial))
     have q627 := @Cash.Proof.cLeaf ℝ q8 q581 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q628 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) q582 (Cash.Proof.leaf ⟨1000000, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q581) Cash.Proof.z Cash.Proof.z Cash.Proof.z q617 q627
       (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q629 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
     have q630 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) (@Cash.Proof.epsR ℝ q8 q581) (@Eq.refl Bool true)
     have q631 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 999999⟩ q581)
     have q632 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 999999⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q629 q630 q631) (Cash.L.negD _ _ 5 q628 (Cash.L.packD _ _ q626))
     have q633 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q634 := @Cash.Proof.cLeaf ℝ q8 q581 (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
     have q635 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 999999⟩ q581) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
       ⟨1, 0, 999999⟩ q581) Cash.Proof.z Cash.Proof.z Cash.Proof.z q633 q634 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q636 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
     have q637 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q581) rfl
     have q638 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) q582
     have q639 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 999999⟩ q581) (Cash.Proof.leaf ⟨1000000, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) q582 (Cash.Proof.node
       (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) q582) q636 q637 q638
     have q640 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ q8 (⟨1000000, 0, 0⟩) rfl) q639 (Cash.L.negD _ _ _ q635 q632)
     have q641 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
     have q642 := @Cash.Proof.cLeaf ℝ q8 q586 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q643 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q644 := Cash.Proof.both _ _ _ _ _ _ _ q643 q642 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q645 := Cash.Proof.both _ _ _ _ _ _ _ q644 q641 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q646 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
     have q647 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q648 := Cash.Proof.leaf ⟨1, 0, 0⟩ q586
     have q649 := Cash.Proof.left0 _ _ _ _ _ q647 (@Cash.Proof.azl ℝ q8 q648)
     have q650 := Cash.Proof.both _ _ _ _ _ _ _ q649 q646 (@Cash.Proof.azr ℝ q8 q648)
     have q652 := fun (q605 : Cash.L.D (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q586))
       (Cash.Proof.leaf ⟨6, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q582) q616 q618 q650 _ _ _ 2
       (@Cash.L.topD ℝ q8 q582) q621 q640 (Cash.L.negD _ _ _ q645 q605) (@Eq.refl Bool true)
     have q653 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q648) (Cash.Proof.leaf ⟨0, 6, 0⟩
       (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q645 (Cash.L.refute _ _ q652))
     have q654 := Cash.Proof.mLeaf _ _ _ (⟨0, 6, 0⟩) (⟨999800000000, 0, 0⟩) (⟨0, 5998800000000, 0⟩) q101 rfl
     have q655 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨999800000000, 0, 0⟩) (⟨999800000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q586) rfl
     have q656 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨999800000000, 0, 0⟩) (⟨0, 999800000000, 0⟩) q201 rfl
     let q657 := Cash.Proof.leaf ⟨999800000000, 0, 0⟩ q586
     have q658 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 999800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q657
     have q659 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 999800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q657) (Cash.Proof.leaf ⟨0, 5998800000000, 0⟩
       (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q660 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q656 q655 q658) q654 q659
     have q661 := Cash.Proof.hmul _ _ _ _ _ q653 (@Cash.Proof.hpos ℝ q8 (⟨999800000000, 0, 0⟩) rfl) q660
     have q662 := @Cash.Proof.aLeaf ℝ q8 q586 (⟨0, 655228928000, 0⟩) (⟨999800000000, 0, 0⟩) (⟨344571072000, 0, 0⟩) rfl
     let q663 := Cash.Proof.leaf ⟨344571072000, 0, 0⟩ q586
     have q664 := Cash.Proof.left1 _ _ _ _ _ q662 (@Cash.Proof.aj ℝ q8 q599 q663)
     let q665 := Cash.Proof.node q599 q663
     have q666 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 999800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q665
     have q667 := @Cash.Proof.ajs ℝ q8 q576 (Cash.Proof.leaf ⟨0, 5998800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     let q668 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 999800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q665
     let q669 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 5998800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q576
     have q670 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q664 q666) q667 (@Cash.Proof.aj ℝ q8 q668 q669)
     have q671 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q668 q669) q578
     have q672 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ q604 q661 (Cash.Proof.left0 _ _ _ _ _ q670 q671)
     let q674 := Cash.Proof.pre (Cash.L.Lg q239) 1 Cash.Proof.eps
     let q675 := Cash.Proof.leaf ⟨1, 0, 0⟩ q674
     let q676 := Cash.Proof.pre (Cash.L.Lg q241) 1 Cash.Proof.eps
     let q677 := Cash.Proof.node (Cash.Proof.node q675 q216) (Cash.Proof.leaf ⟨0, 1, 0⟩ q676)
     let q678 := Cash.Proof.leaf ⟨1, 0, 0⟩ q676
     have q679 := Cash.Proof.left1 _ _ _ _ _ q223 (@Cash.Proof.azr ℝ q8 q675)
     have q680 := @Cash.Proof.cLeaf ℝ q8 q676 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q681 := Cash.Proof.both _ _ _ _ _ _ _ q679 q680 (@Cash.Proof.azr ℝ q8 q675)
     have q682 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q241) q218 (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q239) q267 (@Cash.Proof.ajs ℝ q8 q678 q222) q681
     have q683 := @Cash.L.weaken ℝ _ q239 1 3 rfl (Cash.L.refute _ _ q269)
     have q684 := fun (q673 : Cash.L.D q677 3) => Cash.L.orClash _ _ _ _ q682 q683 q673
     have q685 := @Cash.L.unpackD ℝ q8 q677 Cash.Proof.Kind.eq (Cash.L.refute _ _ q684)
     have q686 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2559488, 0, 0⟩) (⟨0, 2559488, 0⟩) (@Cash.Proof.epsR ℝ q8 q676) rfl
     have q687 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2559488, 0, 0⟩) (⟨2559488, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q674) (@Eq.refl Bool true)
     have q688 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2559488, 0, 0⟩) (⟨0, 2559488, 0⟩) (@Cash.Proof.epsR ℝ q8 q215) rfl
     let q689 := Cash.Proof.leaf ⟨2559488, 0, 0⟩ q674
     let q690 := Cash.Proof.leaf ⟨0, 2559488, 0⟩ q215
     have q691 := Cash.Proof.mulL _ _ _ _ _ _ q687 q688 (@Cash.Proof.aj ℝ q8 q689 q690)
     let q692 := Cash.Proof.leaf ⟨0, 2559488, 0⟩ q676
     have q693 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q689 q690) q692
     have q694 := Cash.Proof.heqMul _ _ _ q685 (Cash.Proof.mulL _ _ _ _ _ _ q691 q686 q693)
     let q695 := Cash.Proof.node q665 q689
     have q696 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 999800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q695
     have q697 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q665 q689) q696
     have q698 := @Cash.Proof.aLeaf ℝ q8 q215 (⟨0, 79984, 0⟩) (⟨0, 2559488, 0⟩) (⟨0, 2639472, 0⟩) rfl
     let q699 := Cash.Proof.leaf ⟨0, 2639472, 0⟩ q215
     have q700 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 5998800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q699
     let q701 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 999800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q695
     let q702 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 5998800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q699
     have q703 := Cash.Proof.both _ _ _ _ _ _ _ q697 (Cash.Proof.left1 _ _ _ _ _ q698 q700) (@Cash.Proof.aj ℝ q8 q701 q702)
     have q704 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q701 q702) (Cash.Proof.node q578 q692)
     have q705 := Cash.Proof.both _ _ _ _ _ _ _ q703 (@Cash.Proof.aj ℝ q8 q578 q692) q704
     have q706 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q672 q694 q705
     let q707 := Cash.Proof.node q542 q695
     have q708 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 999800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q707
     have q709 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q542 q695) q708
     let q710 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 999800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q707
     have q711 := Cash.Proof.right0 _ _ _ _ _ q709 (@Cash.Proof.aj ℝ q8 q710 q702)
     let q712 := Cash.Proof.node q692 q543
     have q713 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q543 q692) (@Cash.Proof.aj ℝ q8 q578 q712)
     have q714 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q710 q702) (Cash.Proof.node q578 q712)
     have q715 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q545 q706 (Cash.Proof.both _ _ _ _ _ _ _ q711 q713 q714)
     have q716 := @Cash.Proof.cLeaf ℝ q8 q308 (⟨0, 79984, 0⟩) (⟨79984, 0, 0⟩) rfl
     have q717 := @Cash.Proof.right0 ℝ _ q575 q595 q318 Cash.Proof.z q595 q716 (@Cash.Proof.azl ℝ q8 q595)
     let q718 := Cash.Proof.node q595 q663
     have q719 := @Cash.Proof.right0 ℝ _ q599 q663 q318 q595 q718 q717 (@Cash.Proof.aj ℝ q8 q595 q663)
     have q720 := Cash.Proof.right0 _ _ _ _ _ q719 (@Cash.Proof.aj ℝ q8 q718 q689)
     let q721 := Cash.Proof.node q718 q689
     have q722 := Cash.Proof.right1 _ _ _ _ _ q720 (@Cash.Proof.aj ℝ q8 q542 q721)
     have q723 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨999800000000, 0, 0⟩) (⟨0, 999800000000, 0⟩) rfl
     have q724 := Cash.Proof.left1 _ _ _ _ _ q723 (@Cash.Proof.azr ℝ q8 q188)
     have q725 := Cash.Proof.left0 _ _ _ _ _ q724 (@Cash.Proof.aj ℝ q8 q188 q504)
     let q726 := Cash.Proof.node q188 q504
     let q727 := Cash.Proof.node q542 q721
     have q728 := Cash.Proof.both _ _ _ _ _ _ _ q725 q722 (@Cash.Proof.aj ℝ q8 q726 q727)
     have q729 := @Cash.Proof.aLeaf ℝ q8 q215 (⟨0, 319936, 0⟩) (⟨0, 2639472, 0⟩) (⟨0, 2959408, 0⟩) rfl
     have q730 := @Cash.Proof.aLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 248726244800000000, 17856⟩) (⟨0, 5998800000000, 0⟩) (⟨0, 355846816400000000, 17856⟩) rfl
     have q731 := @Cash.Proof.aj ℝ q8 q506 (Cash.Proof.leaf ⟨0, 355846816400000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     let q732 := Cash.Proof.node q506 (Cash.Proof.leaf ⟨0, 355846816400000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     let q733 := Cash.Proof.leaf ⟨0, 2959408, 0⟩ q215
     have q734 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q730 q731) q729 (@Cash.Proof.aj ℝ q8 q732 q733)
     let q735 := Cash.Proof.node q732 q733
     have q736 := Cash.Proof.left1 _ _ _ _ _ q734 (@Cash.Proof.aj ℝ q8 q365 q735)
     let q737 := Cash.Proof.node q365 q735
     have q738 := Cash.Proof.left1 _ _ _ _ _ q736 (@Cash.Proof.aj ℝ q8 q509 q737)
     have q739 := Cash.Proof.both _ _ _ _ _ _ _ q728 q738 (@Cash.Proof.aj ℝ _ _ _)
     let q740 := Cash.Proof.node q578 q189
     have q741 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q189 q578) (@Cash.Proof.aj ℝ q8 q740 q712)
     have q742 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node (Cash.Proof.node q726 q727) (Cash.Proof.node q509 q737)) (Cash.Proof.node q740 q712)
     have q744 := @Cash.Proof.cLeaf ℝ q8 q154 (⟨0, 319936, 0⟩) (⟨319936, 0, 0⟩) rfl
     have q745 := @Cash.Proof.right0 ℝ _ q298 q317 q164 Cash.Proof.z q317 q744 (@Cash.Proof.azl ℝ q8 q317)
     let q746 := Cash.Proof.node q317 q340
     have q747 := @Cash.Proof.right0 ℝ _ q321 q340 q164 q317 q746 q745 (@Cash.Proof.aj ℝ q8 q317 q340)
     have q748 := Cash.Proof.right0 _ _ _ _ _ q747 (@Cash.Proof.aj ℝ q8 q746 q364)
     let q749 := Cash.Proof.node q746 q364
     have q750 := Cash.Proof.right0 _ _ _ _ _ q748 (@Cash.Proof.aj ℝ q8 q749 q497)
     let q751 := Cash.Proof.node q749 q497
     have q752 := Cash.Proof.right1 _ _ _ _ _ q750 (@Cash.Proof.aj ℝ q8 q188 q751)
     let q753 := Cash.Proof.node q188 q751
     have q754 := Cash.Proof.right0 _ _ _ _ _ q752 (@Cash.Proof.aj ℝ q8 q753 q727)
     let q755 := Cash.Proof.node q753 q727
     have q756 := Cash.Proof.left1 _ _ _ _ _ q754 (@Cash.Proof.aj ℝ q8 q168 q755)
     have q757 := @Cash.Proof.aLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 24665421729963775200000000, 17856⟩) (⟨0, 355846816400000000, 17856⟩)
       (⟨0, 24665422085810591600000000, 17856⟩) rfl
     have q758 := @Cash.Proof.aj ℝ q8 q506 (Cash.Proof.leaf ⟨0, 24665422085810591600000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     let q759 := Cash.Proof.node q506 (Cash.Proof.leaf ⟨0, 24665422085810591600000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q760 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q757 q758) (@Cash.Proof.aj ℝ q8 q759 q733)
     let q761 := Cash.Proof.node q759 q733
     have q762 := Cash.Proof.right1 _ _ _ _ _ q760 (@Cash.Proof.aj ℝ q8 q365 q761)
     let q763 := Cash.Proof.node q494 q126
     have q764 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q126 q494) (@Cash.Proof.aj ℝ q8 q763 q341)
     let q765 := Cash.Proof.node q763 q341
     let q766 := Cash.Proof.node q365 q761
     have q767 := Cash.Proof.both _ _ _ _ _ _ _ q764 q762 (@Cash.Proof.aj ℝ q8 q765 q766)
     have q768 := Cash.Proof.both _ _ _ _ _ _ _ q756 q767 (@Cash.Proof.aj ℝ _ _ _)
     let q769 := Cash.Proof.node q144 q740
     have q770 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q144 q740) (@Cash.Proof.aj ℝ q8 q769 q712)
     have q771 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node (Cash.Proof.node q168 q755) (Cash.Proof.node q765 q766)) (Cash.Proof.node q769 q712)
     let q773 := Cash.Proof.pre (Cash.L.Lg q405) 1 Cash.Proof.eps
     have q774 := @Cash.Proof.aLeaf ℝ q8 q773 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q775 := @Cash.Proof.cLeaf ℝ q8 q773 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q776 := @Cash.Proof.left1 ℝ _ q396 (Cash.Proof.leaf ⟨0, 2, 0⟩ q773) (Cash.Proof.leaf ⟨2, 0, 0⟩ q773) Cash.Proof.z q396 q775 (@Cash.Proof.azr ℝ q8 q396)
     have q777 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q405) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q390) q483 q774 q776
     have q778 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q391) rfl
     have q779 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨16, 0, 0⟩) (⟨0, 32, 0⟩) (@Cash.Proof.epsR ℝ q8 q773) (@Eq.refl Bool true)
     let q780 := Cash.Proof.leaf ⟨16, 0, 0⟩ q391
     let q781 := Cash.Proof.leaf ⟨0, 32, 0⟩ q773
     have q782 := Cash.Proof.mulL _ _ _ _ _ _ q778 q779 (@Cash.Proof.aj ℝ q8 q780 q781)
     have q783 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q777)) q782
     let q785 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q110 195 Cash.Proof.eps)
     let q786 := Cash.Proof.pre (Cash.L.Lg q785) 1 Cash.Proof.eps
     let q787 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q110 194 Cash.Proof.eps)
     let q788 := Cash.Proof.pre (Cash.L.Lg q787) 1 Cash.Proof.eps
     let q789 := Cash.Proof.leaf ⟨1, 0, 0⟩ q788
     let q790 := Cash.Proof.node (Cash.Proof.node q648 (Cash.Proof.leaf ⟨0, 1, 0⟩ q786)) q789
     have q791 := Cash.Proof.preB q110 _ _ _ 194 1 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
     have q792 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q791 rfl
     have q793 := @Cash.Proof.cLeaf ℝ q8 q788 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q794 := Cash.Proof.leaf ⟨1, 0, 0⟩ q786
     have q795 := Cash.Proof.left0 _ _ _ _ _ q642 (@Cash.Proof.azl ℝ q8 q794)
     have q796 := Cash.Proof.both _ _ _ _ _ _ _ q795 q793 (@Cash.Proof.azr ℝ q8 q794)
     have q797 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q787) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q582) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q785) q792
       (@Cash.Proof.ajs ℝ q8 q789 q648) q796
     let q801 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q110 97 Cash.Proof.eps)
     let q805 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q110 24 Cash.Proof.eps)
     let q807 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q110 12 Cash.Proof.eps)
     let q809 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q110 6 Cash.Proof.eps)
     let q811 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q110 3 Cash.Proof.eps)
     have q815 := fun (q813 : Cash.L.D q582 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q582) q616 q618 q650 _ _ _ 7 q813 q621 q640 (@Cash.L.negD ℝ _ _ _ 7 q645 (@Cash.L.topD ℝ _ _)) rfl
     have q817 := fun (q812 : Cash.L.D q583 6) => Cash.L.Product.conflict _ _ _ q585 _ _ _ (Cash.L.refute _ _ q815) (Cash.L.refute _ _ q815) q812 rfl
     have q818 := Cash.Proof.preB q110 _ _ _ 2 1 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
     have q819 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q818 rfl
     have q821 := fun (q810 : Cash.L.D q811 6) => Cash.L.Product.conflict _ _ _ q819 _ _ _ (Cash.L.refute _ _ q817) (Cash.L.refute _ _ q815) q810 (@Eq.refl Bool true)
     have q822 := Cash.Proof.preB q110 _ _ _ 3 3 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
     have q823 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q822 rfl
     have q825 := fun (q808 : Cash.L.D q809 6) => Cash.L.Product.conflict _ _ _ q823 _ _ _ (Cash.L.refute _ _ q821) (Cash.L.refute _ _ q821) q808 (@Eq.refl Bool true)
     have q826 := Cash.Proof.preB q110 _ _ _ 6 6 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
     have q827 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q826 rfl
     have q829 := fun (q806 : Cash.L.D q807 6) => Cash.L.Product.conflict _ _ _ q827 _ _ _ (Cash.L.refute _ _ q825) (Cash.L.refute _ _ q825) q806 (@Eq.refl Bool true)
     have q830 := Cash.Proof.preB q110 _ _ _ 12 12 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
     have q831 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q830 rfl
     have q833 := fun (q804 : Cash.L.D q805 6) => Cash.L.Product.conflict _ _ _ q831 _ _ _ (Cash.L.refute _ _ q829) (Cash.L.refute _ _ q829) q804 (@Eq.refl Bool true)
     have q834 := Cash.Proof.preB q110 _ _ _ 24 24 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
     have q835 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q834 rfl
     have q837 := fun (q803 : Cash.L.D q351 6) => Cash.L.Product.conflict _ _ _ q835 _ _ _ (Cash.L.refute _ _ q833) (Cash.L.refute _ _ q833) q803 (@Eq.refl Bool true)
     have q839 := fun (q802 : Cash.L.D q352 6) => Cash.L.Product.conflict _ _ _ q354 _ _ _ (Cash.L.refute _ _ q837) (Cash.L.refute _ _ q837) q802 rfl
     have q840 := Cash.Proof.preB q110 _ _ _ 96 1 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
     have q841 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q840 rfl
     have q843 := fun (q800 : Cash.L.D q801 6) => Cash.L.Product.conflict _ _ _ q841 _ _ _ (Cash.L.refute _ _ q839) (Cash.L.refute _ _ q815) q800 (@Eq.refl Bool true)
     have q844 := Cash.Proof.preB q110 _ _ _ 97 97 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
     have q845 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q844 rfl
     have q847 := fun (q799 : Cash.L.D q787 6) => Cash.L.Product.conflict _ _ _ q845 _ _ _ (Cash.L.refute _ _ q843) (Cash.L.refute _ _ q843) q799 (@Eq.refl Bool true)
     have q849 := fun (q798 : Cash.L.D q785 6) => Cash.L.Product.conflict _ _ _ q792 _ _ _ (Cash.L.refute _ _ q847) (Cash.L.refute _ _ q815) q798 rfl
     have q850 := @Cash.L.weaken ℝ _ q785 1 3 rfl (Cash.L.refute _ _ q849)
     have q851 := @Cash.Proof.cLeaf ℝ q8 q788 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q852 := @Cash.Proof.cLeaf ℝ q8 q586 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q853 := @Cash.Proof.cLeaf ℝ q8 q786 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q854 := Cash.Proof.both _ _ _ _ _ _ _ q852 q853 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q855 := Cash.Proof.both _ _ _ _ _ _ _ q854 q851 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q857 := fun (q784 : Cash.L.D q790 3) => Cash.L.orClash _ _ _ _ q797 q850 (Cash.L.negD _ _ _ q855 q784)
     have q858 := @Cash.L.unpackD ℝ q8 q790 Cash.Proof.Kind.eq (Cash.L.refute _ _ q857)
     have q859 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 5118976000, 0⟩) (⟨0, 5118976000, 0⟩) (@Cash.Proof.epsR ℝ q8 q788) rfl
     have q860 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 5118976000, 0⟩) (⟨0, 5118976000, 0⟩) (@Cash.Proof.epsR ℝ q8 q586) rfl
     have q861 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 5118976000, 0⟩) (⟨5118976000, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q786) rfl
     have q862 := Cash.Proof.mulL _ _ _ _ _ _ q860 q861 (@Cash.Proof.aj ℝ _ _ _)
     let q863 := Cash.Proof.leaf ⟨5118976000, 0, 0⟩ q786
     let q864 := Cash.Proof.leaf ⟨0, 5118976000, 0⟩ q788
     have q865 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 5118976000, 0⟩ q586) q863) q864
     have q866 := Cash.Proof.heqMul _ _ _ q858 (Cash.Proof.mulL _ _ _ _ _ _ q862 q859 q865)
     have q867 := Cash.Proof.hadd _ _ _ _ _ q783 q866 (@Cash.Proof.both ℝ _ q780 q781 _ q864 _ _ _ (@Cash.Proof.right1 ℝ _ _ q863 q780 _ _ (@Cash.Proof.aj ℝ _ q780 q863) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.ajs ℝ _ q781 q864)
       (@Cash.Proof.aj ℝ _ _ _))
     let q871 := Cash.Proof.leaf ⟨0, 1, 0⟩ q64
     let q875 := Cash.Proof.pre (Cash.L.Lg q801) 1 Cash.Proof.eps
     let q876 := Cash.Proof.node (Cash.Proof.node q359 q648) (Cash.Proof.leaf ⟨0, 1, 0⟩ q875)
     have q877 := @Cash.Proof.cLeaf ℝ q8 q358 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q878 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q358) (Cash.Proof.leaf ⟨0, 1, 0⟩ q586) q359 q648 Cash.Proof.z Cash.Proof.z Cash.Proof.z q877 q642 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     let q879 := Cash.Proof.leaf ⟨1, 0, 0⟩ q875
     have q880 := Cash.Proof.left0 _ _ _ _ _ q878 (@Cash.Proof.azl ℝ q8 q879)
     have q881 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q352) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q582) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q801) q841
       (@Cash.Proof.aj ℝ q8 q359 q648) q880
     have q882 := @Cash.L.weaken ℝ _ q801 1 3 rfl (Cash.L.refute _ _ q843)
     have q883 := @Cash.Proof.cLeaf ℝ q8 q875 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q884 := @Cash.Proof.cLeaf ℝ q8 q358 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q885 := @Cash.Proof.both ℝ _ q359 q648 (Cash.Proof.leaf ⟨0, 1, 0⟩ q358) (Cash.Proof.leaf ⟨0, 1, 0⟩ q586) Cash.Proof.z Cash.Proof.z Cash.Proof.z q884 q852 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q886 := Cash.Proof.both _ _ _ _ _ _ _ q885 q883 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q888 := fun (q874 : Cash.L.D q876 3) => Cash.L.orClash _ _ _ _ q881 q882 (Cash.L.negD _ _ _ q886 q874)
     have q889 := @Cash.L.unpackD ℝ q8 q876 Cash.Proof.Kind.eq (Cash.L.refute _ _ q888)
     have q890 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 10237952000, 0⟩) (⟨10237952000, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q875) rfl
     have q891 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 10237952000, 0⟩) (⟨0, 10237952000, 0⟩) (@Cash.Proof.epsR ℝ q8 q358) rfl
     have q892 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 10237952000, 0⟩) (⟨0, 10237952000, 0⟩) (@Cash.Proof.epsR ℝ q8 q586) rfl
     let q893 := Cash.Proof.leaf ⟨0, 10237952000, 0⟩ q358
     let q894 := Cash.Proof.leaf ⟨0, 10237952000, 0⟩ q586
     have q895 := Cash.Proof.mulL _ _ _ _ _ _ q891 q892 (@Cash.Proof.aj ℝ q8 q893 q894)
     let q896 := Cash.Proof.node q893 q894
     let q897 := Cash.Proof.leaf ⟨10237952000, 0, 0⟩ q875
     have q898 := Cash.Proof.mulL _ _ _ _ _ _ q895 q890 (@Cash.Proof.aj ℝ q8 q896 q897)
     let q899 := Cash.Proof.pre (Cash.L.Lg q235) 1 Cash.Proof.eps
     have q900 := @Cash.Proof.aLeaf ℝ q8 q899 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q901 := @Cash.Proof.cLeaf ℝ q8 q899 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q902 := Cash.Proof.pre (Cash.L.Lg q233) 1 Cash.Proof.eps
     let q903 := Cash.Proof.leaf ⟨1, 0, 0⟩ q902
     have q904 := Cash.Proof.left1 _ _ _ _ _ q901 (@Cash.Proof.azr ℝ q8 q903)
     have q905 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q235) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q233) q279 q900 q904
     have q906 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨639872, 0, 0⟩) (⟨639872, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q902) (@Eq.refl Bool true)
     have q907 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨639872, 0, 0⟩) (⟨0, 1279744, 0⟩) (@Cash.Proof.epsR ℝ q8 q899) (@Eq.refl Bool true)
     let q908 := Cash.Proof.leaf ⟨639872, 0, 0⟩ q902
     let q909 := Cash.Proof.leaf ⟨0, 1279744, 0⟩ q899
     have q910 := Cash.Proof.mulL _ _ _ _ _ _ q906 q907 (@Cash.Proof.aj ℝ q8 q908 q909)
     have q911 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q905)) q910
     let q912 := Cash.Proof.pre (Cash.L.Lg q807) 1 Cash.Proof.eps
     have q913 := @Cash.Proof.aLeaf ℝ q8 q912 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q914 := @Cash.Proof.cLeaf ℝ q8 q912 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q915 := Cash.Proof.pre (Cash.L.Lg q805) 1 Cash.Proof.eps
     let q916 := Cash.Proof.leaf ⟨1, 0, 0⟩ q915
     have q917 := Cash.Proof.left1 _ _ _ _ _ q914 (@Cash.Proof.azr ℝ q8 q916)
     have q918 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q807) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q805) q831 q913 q917
     have q919 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨40951808000, 0, 0⟩) (⟨40951808000, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q915) (@Eq.refl Bool true)
     have q920 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨40951808000, 0, 0⟩) (⟨0, 81903616000, 0⟩) (@Cash.Proof.epsR ℝ q8 q912) (@Eq.refl Bool true)
     let q921 := Cash.Proof.leaf ⟨40951808000, 0, 0⟩ q915
     let q922 := Cash.Proof.leaf ⟨0, 81903616000, 0⟩ q912
     have q923 := Cash.Proof.mulL _ _ _ _ _ _ q919 q920 (@Cash.Proof.aj ℝ q8 q921 q922)
     have q924 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q918)) q923
     have q925 := Cash.Proof.hadd _ _ _ _ _ q911 q924 (@Cash.Proof.right0 ℝ _ q921 q922 _ _ _ (@Cash.Proof.left0 ℝ _ q908 q909 q921 _ _ (@Cash.Proof.aj ℝ _ q908 q921) (@Cash.Proof.aj ℝ _ _ q909)) (@Cash.Proof.aj ℝ _ _ q922))
     let q926 := Cash.Proof.node q908 q921
     let q927 := Cash.Proof.node q897 q926
     have q928 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q897 q926) (@Cash.Proof.aj ℝ q8 q927 q909)
     let q929 := Cash.Proof.node q927 q909
     have q930 := Cash.Proof.left1 _ _ _ _ _ q928 (@Cash.Proof.aj ℝ q8 q896 q929)
     have q931 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q896 q929) q922
     have q932 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ q889 q898) q925 (Cash.Proof.right0 _ _ _ _ _ q930 q931)
     let q934 := Cash.Proof.pre (Cash.L.Lg q811) 1 Cash.Proof.eps
     let q935 := Cash.Proof.node (Cash.Proof.node q590 q648) (Cash.Proof.leaf ⟨0, 1, 0⟩ q934)
     have q936 := @Cash.Proof.cLeaf ℝ q8 q589 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q937 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q589) (Cash.Proof.leaf ⟨0, 1, 0⟩ q586) q590 q648 Cash.Proof.z Cash.Proof.z Cash.Proof.z q936 q642 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     let q938 := Cash.Proof.leaf ⟨1, 0, 0⟩ q934
     have q939 := Cash.Proof.left0 _ _ _ _ _ q937 (@Cash.Proof.azl ℝ q8 q938)
     have q940 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q583) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q582) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q811) q819
       (@Cash.Proof.aj ℝ q8 q590 q648) q939
     have q941 := @Cash.L.weaken ℝ _ q811 1 3 rfl (Cash.L.refute _ _ q821)
     have q942 := @Cash.Proof.cLeaf ℝ q8 q934 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q943 := @Cash.Proof.cLeaf ℝ q8 q589 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q944 := @Cash.Proof.both ℝ _ q590 q648 (Cash.Proof.leaf ⟨0, 1, 0⟩ q589) (Cash.Proof.leaf ⟨0, 1, 0⟩ q586) Cash.Proof.z Cash.Proof.z Cash.Proof.z q943 q852 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q945 := Cash.Proof.both _ _ _ _ _ _ _ q944 q942 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q947 := fun (q933 : Cash.L.D q935 3) => Cash.L.orClash _ _ _ _ q940 q941 (Cash.L.negD _ _ _ q945 q933)
     have q948 := @Cash.L.unpackD ℝ q8 q935 Cash.Proof.Kind.eq (Cash.L.refute _ _ q947)
     have q949 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 327614464000, 0⟩) (⟨327614464000, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q934) rfl
     have q950 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 327614464000, 0⟩) (⟨0, 327614464000, 0⟩) (@Cash.Proof.epsR ℝ q8 q589) rfl
     have q951 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 327614464000, 0⟩) (⟨0, 327614464000, 0⟩) (@Cash.Proof.epsR ℝ q8 q586) rfl
     let q952 := Cash.Proof.leaf ⟨0, 327614464000, 0⟩ q589
     let q953 := Cash.Proof.leaf ⟨0, 327614464000, 0⟩ q586
     have q954 := Cash.Proof.mulL _ _ _ _ _ _ q950 q951 (@Cash.Proof.aj ℝ q8 q952 q953)
     let q955 := Cash.Proof.leaf ⟨327614464000, 0, 0⟩ q934
     have q956 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q952 q953) q955
     have q957 := Cash.Proof.heqMul _ _ _ q948 (Cash.Proof.mulL _ _ _ _ _ _ q954 q949 q956)
     have q958 := @Cash.Proof.aLeaf ℝ q8 q536 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q959 := Cash.Proof.preB q110 _ _ _ 25000 25000 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
     have q960 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q959 rfl
     have q961 := @Cash.Proof.cLeaf ℝ q8 q536 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q962 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q116)
     have q963 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q530) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q111) q960 q958 (Cash.Proof.left0 _ _ _ _ _ q961 q962)
     have q964 := @Cash.Proof.cLeaf ℝ q8 q116 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q965 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q536) (Cash.Proof.leaf ⟨1, 0, 0⟩ q116) (Cash.Proof.leaf ⟨2, 0, 0⟩ q536) (Cash.Proof.leaf ⟨0, 1, 0⟩ q116) Cash.Proof.z Cash.Proof.z Cash.Proof.z q961 q964
       (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q966 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q536) rfl
     have q967 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q8 q116) rfl
     let q968 := Cash.Proof.leaf ⟨0, 1, 1⟩ q116
     have q969 := Cash.Proof.mulL _ _ _ _ _ _ q966 q967 (@Cash.Proof.aj ℝ q8 q537 q968)
     have q970 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 1⟩) rfl) q969 (Cash.L.negD _ _ 4 q965 (Cash.L.packD _ _ q963))
     have q971 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q537 q968) Cash.Proof.Kind.eq q970
     have q972 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 39992000, 0⟩) (⟨0, 39992000, 0⟩) (@Cash.Proof.epsR ℝ q8 q536) rfl
     have q973 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 39992000, 0⟩) (⟨19996000, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q116) rfl
     let q974 := Cash.Proof.leaf ⟨0, 39992000, 0⟩ q536
     let q975 := Cash.Proof.leaf ⟨19996000, 0, 0⟩ q116
     have q976 := Cash.Proof.mulL _ _ _ _ _ _ q972 q973 (@Cash.Proof.aj ℝ q8 q974 q975)
     have q977 := Cash.Proof.hadd _ _ _ _ _ q957 (Cash.Proof.heqMul _ _ _ q971 q976) (@Cash.Proof.both ℝ _ _ q955 q974 q975 _ _ _ (@Cash.Proof.ajs ℝ _ _ q974) (@Cash.Proof.aj ℝ _ q955 q975) (@Cash.Proof.aj ℝ _ _ _))
     have q978 := @Cash.Proof.aLeaf ℝ q8 q586 (⟨0, 10237952000, 0⟩) (⟨0, 327614464000, 0⟩) (⟨0, 337852416000, 0⟩) rfl
     let q979 := Cash.Proof.leaf ⟨0, 337852416000, 0⟩ q586
     have q980 := Cash.Proof.right1 _ _ _ _ _ q978 (@Cash.Proof.aj ℝ q8 q952 q979)
     let q981 := Cash.Proof.node q952 q979
     have q982 := Cash.Proof.right1 _ _ _ _ _ q980 (@Cash.Proof.aj ℝ q8 q974 q981)
     let q983 := Cash.Proof.node q974 q981
     have q984 := Cash.Proof.left1 _ _ _ _ _ q982 (@Cash.Proof.aj ℝ q8 q893 q983)
     let q985 := Cash.Proof.node q955 q975
     let q986 := Cash.Proof.node q927 q985
     have q987 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q927 q985) (@Cash.Proof.aj ℝ q8 q986 q909)
     let q988 := Cash.Proof.node q893 q983
     let q989 := Cash.Proof.node q986 q909
     have q990 := Cash.Proof.both _ _ _ _ _ _ _ q984 q987 (@Cash.Proof.aj ℝ q8 q988 q989)
     have q991 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q988 q989) q922
     have q992 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q932 q977 (Cash.Proof.left0 _ _ _ _ _ q990 q991)
     have q993 := @Cash.Proof.aLeaf ℝ q8 q586 (⟨0, 5118976000, 0⟩) (⟨0, 337852416000, 0⟩) (⟨0, 342971392000, 0⟩) rfl
     let q994 := Cash.Proof.leaf ⟨0, 342971392000, 0⟩ q586
     have q995 := Cash.Proof.right1 _ _ _ _ _ q993 (@Cash.Proof.aj ℝ q8 q952 q994)
     let q996 := Cash.Proof.node q952 q994
     have q997 := Cash.Proof.right1 _ _ _ _ _ q995 (@Cash.Proof.aj ℝ q8 q974 q996)
     let q998 := Cash.Proof.node q974 q996
     have q999 := Cash.Proof.right1 _ _ _ _ _ q997 (@Cash.Proof.aj ℝ q8 q893 q998)
     let q1000 := Cash.Proof.node (Cash.Proof.node q780 q863) q871
     let q1001 := Cash.Proof.node q1000 q986
     have q1002 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q1000 q986) (@Cash.Proof.aj ℝ q8 q1001 q909)
     let q1003 := Cash.Proof.node q893 q998
     let q1004 := Cash.Proof.node q1001 q909
     have q1005 := Cash.Proof.both _ _ _ _ _ _ _ q999 q1002 (@Cash.Proof.aj ℝ q8 q1003 q1004)
     let q1006 := Cash.Proof.node q864 q781
     let q1007 := Cash.Proof.node q67 q1006
     have q1008 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q1003 q1004) (Cash.Proof.node q922 q1007)
     have q1009 := Cash.Proof.both _ _ _ _ _ _ _ q1005 (@Cash.Proof.ajs ℝ q8 q1007 q922) q1008
     have q1011 := @Cash.Proof.aLeaf ℝ q8 q674 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1012 := @Cash.Proof.cLeaf ℝ q8 q674 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q1013 := Cash.Proof.pre (Cash.L.Lg q237) 1 Cash.Proof.eps
     let q1014 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1013
     have q1015 := Cash.Proof.left0 _ _ _ _ _ q1012 (@Cash.Proof.azl ℝ q8 q1014)
     have q1016 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q239) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q237) q271 q1011 q1015
     have q1017 := @Cash.Proof.cLeaf ℝ q8 q1013 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1018 := Cash.Proof.both _ _ _ _ _ _ _ q1012 q1017 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q1019 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q674) rfl
     have q1020 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q8 q1013) rfl
     let q1021 := Cash.Proof.leaf ⟨0, 1, 1⟩ q1013
     have q1022 := Cash.Proof.mulL _ _ _ _ _ _ q1019 q1020 (@Cash.Proof.aj ℝ q8 q675 q1021)
     have q1023 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 1⟩) rfl) q1022 (Cash.L.negD _ _ 4 q1018 (Cash.L.packD _ _ q1016))
     have q1024 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q675 q1021) Cash.Proof.Kind.eq q1023
     have q1025 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2559488, 0⟩) (⟨0, 2559488, 0⟩) (@Cash.Proof.epsR ℝ q8 q674) rfl
     have q1026 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2559488, 0⟩) (⟨1279744, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q1013) rfl
     let q1027 := Cash.Proof.leaf ⟨0, 2559488, 0⟩ q674
     let q1028 := Cash.Proof.leaf ⟨1279744, 0, 0⟩ q1013
     have q1029 := Cash.Proof.mulL _ _ _ _ _ _ q1025 q1026 (@Cash.Proof.aj ℝ q8 q1027 q1028)
     let q1030 := Cash.Proof.pre (Cash.L.Lg q409) 1 Cash.Proof.eps
     have q1031 := @Cash.Proof.aLeaf ℝ q8 q1030 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1032 := @Cash.Proof.cLeaf ℝ q8 q1030 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1033 := @Cash.Proof.azr ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q331)
     have q1034 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q409) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q327) q473 q1031 (Cash.Proof.left1 _ _ _ _ _ q1032 q1033)
     have q1035 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨128, 0, 0⟩) (⟨128, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q331) rfl
     have q1036 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨128, 0, 0⟩) (⟨0, 256, 0⟩) (@Cash.Proof.epsR ℝ q8 q1030) (@Eq.refl Bool true)
     let q1037 := Cash.Proof.leaf ⟨128, 0, 0⟩ q331
     let q1038 := Cash.Proof.leaf ⟨0, 256, 0⟩ q1030
     have q1039 := Cash.Proof.mulL _ _ _ _ _ _ q1035 q1036 (@Cash.Proof.aj ℝ q8 q1037 q1038)
     have q1040 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1034)) q1039
     have q1041 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q1024 q1029) q1040 (@Cash.Proof.right0 ℝ _ q1037 q1038 _ _ _ (@Cash.Proof.left1 ℝ _ q1027 q1028 q1037 _ _ (@Cash.Proof.aj ℝ _ q1028 q1037) (@Cash.Proof.aj ℝ _ q1027 _))
       (@Cash.Proof.aj ℝ _ _ q1038))
     let q1042 := Cash.Proof.node q996 q1027
     have q1043 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q996 q1027) (@Cash.Proof.aj ℝ q8 q974 q1042)
     let q1044 := Cash.Proof.node q974 q1042
     have q1045 := Cash.Proof.left1 _ _ _ _ _ q1043 (@Cash.Proof.aj ℝ q8 q893 q1044)
     let q1046 := Cash.Proof.node q1028 q1037
     let q1047 := Cash.Proof.node q1001 q1046
     have q1048 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q1001 q1046) (@Cash.Proof.aj ℝ q8 q1047 q909)
     let q1049 := Cash.Proof.node q893 q1044
     let q1050 := Cash.Proof.node q1047 q909
     have q1051 := Cash.Proof.both _ _ _ _ _ _ _ q1045 q1048 (@Cash.Proof.aj ℝ q8 q1049 q1050)
     let q1052 := Cash.Proof.node q922 q1038
     have q1053 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q922 q1038) (@Cash.Proof.aj ℝ q8 q1052 q1007)
     have q1054 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q1049 q1050) (Cash.Proof.node q1052 q1007)
     let q1056 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q110 390 Cash.Proof.eps)
     let q1057 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q110 780 Cash.Proof.eps)
     have q1058 := Cash.Proof.preB q110 _ _ _ 390 390 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
     have q1059 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1058 rfl
     let q1060 := Cash.Proof.pre (Cash.L.Lg q1056) 1 Cash.Proof.eps
     have q1061 := @Cash.Proof.aLeaf ℝ q8 q1060 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1062 := @Cash.Proof.cLeaf ℝ q8 q1060 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q1063 := Cash.Proof.pre (Cash.L.Lg q1057) 1 Cash.Proof.eps
     let q1064 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1063
     have q1065 := Cash.Proof.left1 _ _ _ _ _ q1062 (@Cash.Proof.azr ℝ q8 q1064)
     have q1066 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q1056) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q1057) q1059 q1061 q1065
     have q1067 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1279744000, 0, 0⟩) (⟨1279744000, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q1063) (@Eq.refl Bool true)
     have q1068 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1279744000, 0, 0⟩) (⟨0, 2559488000, 0⟩) (@Cash.Proof.epsR ℝ q8 q1060) (@Eq.refl Bool true)
     let q1069 := Cash.Proof.leaf ⟨1279744000, 0, 0⟩ q1063
     let q1070 := Cash.Proof.leaf ⟨0, 2559488000, 0⟩ q1060
     have q1071 := Cash.Proof.mulL _ _ _ _ _ _ q1067 q1068 (@Cash.Proof.aj ℝ q8 q1069 q1070)
     have q1072 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1066)) q1071
     have q1073 := @Cash.Proof.aLeaf ℝ q8 q915 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1074 := @Cash.Proof.cLeaf ℝ q8 q915 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1075 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q355)
     have q1076 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q805) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q351) q835 q1073 (Cash.Proof.left0 _ _ _ _ _ q1074 q1075)
     have q1077 := @Cash.Proof.cLeaf ℝ q8 q355 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1078 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q915) (Cash.Proof.leaf ⟨1, 0, 0⟩ q355) (Cash.Proof.leaf ⟨2, 0, 0⟩ q915) (Cash.Proof.leaf ⟨0, 1, 0⟩ q355) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1074 q1077
       (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q1079 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q915) rfl
     have q1080 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q8 q355) rfl
     let q1081 := Cash.Proof.leaf ⟨0, 1, 1⟩ q355
     have q1082 := Cash.Proof.mulL _ _ _ _ _ _ q1079 q1080 (@Cash.Proof.aj ℝ q8 q916 q1081)
     have q1083 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 1⟩) rfl) q1082 (Cash.L.negD _ _ 4 q1078 (Cash.L.packD _ _ q1076))
     have q1084 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q916 q1081) Cash.Proof.Kind.eq q1083
     have q1085 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 40951808000, 0⟩) (⟨0, 40951808000, 0⟩) (@Cash.Proof.epsR ℝ q8 q915) rfl
     have q1086 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 40951808000, 0⟩) (⟨20475904000, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q355) rfl
     let q1087 := Cash.Proof.leaf ⟨0, 40951808000, 0⟩ q915
     let q1088 := Cash.Proof.leaf ⟨20475904000, 0, 0⟩ q355
     have q1089 := Cash.Proof.mulL _ _ _ _ _ _ q1085 q1086 (@Cash.Proof.aj ℝ q8 q1087 q1088)
     let q1091 := Cash.Proof.leaf ⟨1, 0, 0⟩ q16
     let q1092 := Cash.Proof.node q1091 q73
     let q1093 := Cash.Proof.node q438 q1092
     have q1094 := @Cash.Proof.cLeaf ℝ q8 q16 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q1095 := Cash.Proof.left0 _ _ _ _ _ q1094 (@Cash.Proof.azl ℝ q8 q67)
     have q1096 := Cash.Proof.both _ _ _ _ _ _ _ q434 q1095 (@Cash.Proof.azl ℝ q8 q67)
     have q1097 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q22) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q15) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q28) q49
       (@Cash.Proof.aj ℝ q8 q438 q1091) q1096
     have q1099 := @Cash.Proof.cLeaf ℝ q8 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1100 := Cash.Proof.both _ _ _ _ _ _ _ q1099 q70 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q1101 := Cash.Proof.both _ _ _ _ _ _ _ q436 q1100 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     let q1107 := Cash.Proof.node q1014 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q899) q222)
     have q1108 := @Cash.Proof.cLeaf ℝ q8 q1013 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q1109 := Cash.Proof.leaf ⟨1, 0, 0⟩ q899
     have q1110 := Cash.Proof.left1 _ _ _ _ _ q223 (@Cash.Proof.azr ℝ q8 q1109)
     have q1111 := Cash.Proof.both _ _ _ _ _ _ _ q1108 q1110 (@Cash.Proof.azl ℝ q8 q1109)
     have q1112 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q237) q218 (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q235) q275 (@Cash.Proof.aj ℝ q8 q1014 q222) q1111
     have q1113 := @Cash.L.weaken ℝ _ q235 1 3 rfl (Cash.L.refute _ _ q277)
     have q1114 := @Cash.Proof.cLeaf ℝ q8 q899 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q1115 := @Cash.Proof.cLeaf ℝ q8 q215 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1116 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q899) q222 q1109 q216 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1114 q1115 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q1117 := Cash.Proof.both _ _ _ _ _ _ _ q1017 q1116 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q1119 := fun (q1106 : Cash.L.D q1107 3) => Cash.L.orClash _ _ _ _ q1112 q1113 (Cash.L.negD _ _ _ q1117 q1106)
     have q1120 := @Cash.L.unpackD ℝ q8 q1107 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1119)
     have q1121 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1279744, 0⟩) (⟨0, 1279744, 0⟩) (@Cash.Proof.epsR ℝ q8 q1013) rfl
     have q1122 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1279744, 0⟩) (⟨1279744, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q899) rfl
     have q1123 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1279744, 0⟩) (⟨0, 1279744, 0⟩) (@Cash.Proof.epsR ℝ q8 q215) rfl
     let q1124 := Cash.Proof.leaf ⟨1279744, 0, 0⟩ q899
     let q1125 := Cash.Proof.leaf ⟨0, 1279744, 0⟩ q215
     have q1126 := Cash.Proof.mulL _ _ _ _ _ _ q1122 q1123 (@Cash.Proof.aj ℝ q8 q1124 q1125)
     let q1127 := Cash.Proof.leaf ⟨0, 1279744, 0⟩ q1013
     have q1128 := @Cash.Proof.aj ℝ q8 q1127 (Cash.Proof.node q1124 q1125)
     have q1129 := Cash.Proof.heqMul _ _ _ q1120 (Cash.Proof.mulL _ _ _ _ _ _ q1121 q1126 q1128)
     let q1130 := Cash.Proof.node q1088 q438
     let q1131 := Cash.Proof.node q1130 q1124
     have q1132 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q1130 q1124) (@Cash.Proof.aj ℝ q8 q1131 q1125)
     let q1133 := Cash.Proof.node q1087 q1127
     let q1134 := Cash.Proof.node q1131 q1125
     have q1135 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q1087 q1127) q1132 (@Cash.Proof.aj ℝ q8 q1133 q1134)
     have q1136 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q1133 q1134) q1092
     let q1138 := Cash.Proof.node q1069 q1131
     have q1139 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q1069 q1131) (@Cash.Proof.aj ℝ q8 q1138 q1125)
     let q1140 := Cash.Proof.node q1138 q1125
     have q1141 := Cash.Proof.right1 _ _ _ _ _ q1139 (@Cash.Proof.aj ℝ q8 q1133 q1140)
     have q1142 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q1133 q1140) (Cash.Proof.node q1070 q1092)
     have q1143 := Cash.Proof.both _ _ _ _ _ _ _ q1141 (@Cash.Proof.aj ℝ q8 q1070 q1092) q1142
     let q1146 := Cash.Proof.node q903 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q376) q222)
     have q1147 := @Cash.Proof.cLeaf ℝ q8 q902 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q1148 := Cash.Proof.leaf ⟨1, 0, 0⟩ q376
     have q1149 := Cash.Proof.left1 _ _ _ _ _ q223 (@Cash.Proof.azr ℝ q8 q1148)
     have q1150 := Cash.Proof.both _ _ _ _ _ _ _ q1147 q1149 (@Cash.Proof.azl ℝ q8 q1148)
     have q1151 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q233) q218 (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q231) q283 (@Cash.Proof.aj ℝ q8 q903 q222) q1150
     have q1152 := @Cash.L.weaken ℝ _ q231 1 3 rfl (Cash.L.refute _ _ q285)
     have q1153 := @Cash.Proof.cLeaf ℝ q8 q902 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1154 := @Cash.Proof.cLeaf ℝ q8 q376 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q1155 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q376) q222 q1148 q216 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1154 q1115 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q1156 := Cash.Proof.both _ _ _ _ _ _ _ q1153 q1155 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q1158 := fun (q1145 : Cash.L.D q1146 3) => Cash.L.orClash _ _ _ _ q1151 q1152 (Cash.L.negD _ _ _ q1156 q1145)
     have q1159 := @Cash.L.unpackD ℝ q8 q1146 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1158)
     have q1160 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 639872, 0⟩) (⟨0, 639872, 0⟩) (@Cash.Proof.epsR ℝ q8 q902) rfl
     have q1161 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 639872, 0⟩) (⟨639872, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q376) rfl
     have q1162 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 639872, 0⟩) (⟨0, 639872, 0⟩) (@Cash.Proof.epsR ℝ q8 q215) rfl
     let q1163 := Cash.Proof.leaf ⟨639872, 0, 0⟩ q376
     let q1164 := Cash.Proof.leaf ⟨0, 639872, 0⟩ q215
     have q1165 := Cash.Proof.mulL _ _ _ _ _ _ q1161 q1162 (@Cash.Proof.aj ℝ q8 q1163 q1164)
     let q1166 := Cash.Proof.leaf ⟨0, 639872, 0⟩ q902
     have q1167 := @Cash.Proof.aj ℝ q8 q1166 (Cash.Proof.node q1163 q1164)
     have q1168 := Cash.Proof.heqMul _ _ _ q1159 (Cash.Proof.mulL _ _ _ _ _ _ q1160 q1165 q1167)
     let q1170 := Cash.Proof.pre q2.zmin 1 Cash.Proof.eps
     let q1171 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1170
     let q1172 := Cash.Proof.pre (Cash.L.Lg q1171) 1 Cash.Proof.eps
     let q1173 := Cash.Proof.leaf ⟨0, 1, 0⟩ q1172
     let q1174 := Cash.Proof.node q13 q1173
     let q1177 := Cash.Proof.pre q149 1000 Cash.Proof.eps
     let q1178 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1177
     let q1180 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q149 500 Cash.Proof.eps)
     have q1183 := fun (q1181 : Cash.L.D q305 6) => Cash.L.Product.conflict _ _ _ q307 _ _ _ (Cash.L.refute _ _ q568) (Cash.L.refute _ _ q568) q1181 rfl
     have q1184 := Cash.Proof.preB q149 _ _ _ 250 250 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
     have q1185 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1184 rfl
     have q1187 := fun (q1179 : Cash.L.D q1180 6) => Cash.L.Product.conflict _ _ _ q1185 _ _ _ (Cash.L.refute _ _ q1183) (Cash.L.refute _ _ q1183) q1179 (@Eq.refl Bool true)
     have q1188 := Cash.Proof.preB q149 _ _ _ 500 500 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
     have q1189 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1188 rfl
     have q1191 := fun (q1176 : Cash.L.D q1178 6) => Cash.L.Product.conflict _ _ _ q1189 _ _ _ (Cash.L.refute _ _ q1187) (Cash.L.refute _ _ q1187) q1176 (@Eq.refl Bool true)
     have q1192 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q8 q149)
     have q1193 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1192 q263) (@Cash.Proof.normAtom ℝ q8 q149) q267
     have q1194 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1193 q271) (@Cash.Proof.normAtom ℝ q8 q149) q275
     have q1195 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1194 q279) (@Cash.Proof.normAtom ℝ q8 q149) q283
     have q1196 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1195 q287) (@Cash.Proof.normAtom ℝ q8 q149) q220
     have q1197 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1196 q153) q564
     have q1198 := Cash.Proof.powSucc _ _ _ _ _ q1197 (@Cash.Proof.normAtom ℝ q8 q149) q552
     have q1199 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1198 q307) q1185
     have q1200 := @Cash.Proof.cLeaf ℝ q8 q1177 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1201 := @Cash.Proof.normNeg ℝ _ (q149 ^ 1000 :) q1178 (Cash.Proof.leaf ⟨0, 1, 0⟩ q1177) (Cash.Proof.powDouble _ _ _ _ q1199 q1189) q1200
     have q1202 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q2.zmin) q1201 (@Cash.Proof.ajs ℝ _ q1171 _)
     have q1203 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q1202 (And.left q43)
     have q1204 := @Cash.Proof.cLeaf ℝ q8 q1177 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q1205 := @Cash.Proof.cLeaf ℝ q8 q1170 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1206 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q1177) q1171 q1178 (Cash.Proof.leaf ⟨0, 1, 0⟩ q1170) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1204 q1205 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q1207 := @Cash.Proof.cLeaf ℝ q8 q1170 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q1208 := @Cash.Proof.both ℝ _ q1178 (Cash.Proof.leaf ⟨0, 1, 0⟩ q1170) (Cash.Proof.leaf ⟨0, 1, 0⟩ q1177) q1171 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1200 q1207 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q1209 := Cash.L.negD _ _ 6 q1208 (Cash.L.negD _ _ 5 q1206 (Cash.L.packD _ _ q1203))
     have q1210 := Cash.Proof.left0 _ _ _ _ _ q1204 (@Cash.Proof.azl ℝ q8 q1171)
     let q1211 := Cash.Proof.pre (Cash.L.Lg q1178) 1 Cash.Proof.eps
     have q1212 := @Cash.Proof.cLeaf ℝ q8 q1211 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q1213 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1172
     have q1214 := Cash.Proof.left0 _ _ _ _ _ q1212 (@Cash.Proof.azl ℝ q8 q1213)
     have q1215 := @Cash.Proof.cLeaf ℝ q8 q1211 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1216 := @Cash.Proof.cLeaf ℝ q8 q1172 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q1217 := Cash.Proof.both _ _ _ _ _ _ _ q1215 q1216 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     let q1218 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1211
     let q1219 := Cash.Proof.node q1218 q1173
     have q1220 := Cash.L.negD _ _ _ q1217 (@Cash.L.topD ℝ q8 q1219)
     have q1222 := fun (q1175 : Cash.L.D q1171 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q1171) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q1178) q1210 q1214 _ _ 5 7 q1175
       (Cash.L.refute _ _ q1191) q1209 q1220 (@Eq.refl Bool true)
     have q1223 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q9 _ q11 _ _ (@Cash.Proof.normAtom ℝ q8 q9) (@Cash.Proof.normNeg ℝ _ _ q1171 _ (@Cash.Proof.normAtom ℝ q8 q2.zmin) q1205) (@Cash.Proof.ajs ℝ _ q11 _))
       (And.left (And.right q43))
     have q1224 := Cash.L.negD _ _ 5 (@Cash.Proof.both ℝ _ _ q11 q1171 _ _ _ _ q1207 q87 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) (Cash.L.packD _ _ q1223)
     have q1226 := fun (q1169 : Cash.L.D q1174 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q1171) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q11) (@Cash.Proof.left1 ℝ _ q1171 _ q11 _ q1171 q89
       (@Cash.Proof.azr ℝ _ q1171)) (@Cash.Proof.left0 ℝ _ q392 _ q13 _ _ q398 (@Cash.Proof.azl ℝ _ _)) _ _ 6 1 (Cash.L.refute _ _ q1222) (@Cash.L.topD ℝ q8 q11) q1224 (@Cash.L.negD ℝ _ q1174 _ 2
       (@Cash.Proof.both ℝ _ q13 q1173 q392 q1213 _ _ _ (@Cash.Proof.cLeaf ℝ _ q12 _ _ (@Eq.refl Bool true)) q1216 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) q1169) rfl
     have q1227 := @Cash.L.unpackD ℝ q8 q1174 Cash.Proof.Kind.ge (Cash.L.refute _ _ q1226)
     have q1228 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨9998, 0, 0⟩) (⟨9998, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q12) rfl
     have q1229 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨9998, 0, 0⟩) (⟨0, 9998, 0⟩) (@Cash.Proof.epsR ℝ q8 q1172) rfl
     have q1230 := Cash.Proof.mulL _ _ _ _ _ _ q1228 q1229 (@Cash.Proof.aj ℝ _ _ _)
     have q1231 := Cash.Proof.hmul _ _ _ _ _ q1227 (@Cash.Proof.hpos ℝ q8 (⟨9998, 0, 0⟩) rfl) q1230
     let q1232 := Cash.Proof.leaf ⟨9998, 0, 0⟩ q12
     let q1233 := Cash.Proof.node q1163 q1232
     have q1234 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q1163 q1232) (@Cash.Proof.aj ℝ q8 q1233 q1164)
     let q1235 := Cash.Proof.node q1233 q1164
     have q1236 := Cash.Proof.left1 _ _ _ _ _ q1234 (@Cash.Proof.aj ℝ q8 q1166 q1235)
     let q1237 := Cash.Proof.leaf ⟨0, 9998, 0⟩ q1172
     have q1238 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q1166 q1235) q1237
     have q1239 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q1168 q1231 (Cash.Proof.right0 _ _ _ _ _ q1236 q1238)
     have q1240 := @Cash.Proof.hpos ℝ q8 (⟨50000000, 0, 34657358⟩) rfl
     have q1241 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
     have q1242 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q1243 := Cash.L.log2Lower _ _ q96 (Cash.Proof.left0 _ _ _ _ _ q1241 q1242)
     have q1244 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1245 := Cash.Proof.both _ _ _ _ _ _ _ q1241 q1244 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q1246 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
     have q1247 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q101 rfl
     have q1248 := Cash.Proof.mulL _ _ _ _ _ _ q1246 q1247 (@Cash.Proof.aj ℝ _ _ _)
     have q1249 := Cash.L.posScaleD _ _ _ 2 q1240 q1248 (Cash.L.negD _ _ 1 q1245 (Cash.L.packD _ _ q1243))
     have q1250 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
     have q1251 := Cash.Proof.both _ _ _ _ _ _ _ q633 q1250 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q1252 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
       ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q1251 q1249)
     have q1253 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨17096767762289329581671688, 0, 17856⟩) (⟨0, 17096767762289329581671688, 17856⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
     have q1254 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨17096767762289329581671688, 0, 17856⟩) (⟨24665422085810591600000000, 0, 17856⟩) q101 rfl
     have q1255 := Cash.Proof.mulL _ _ _ _ _ _ q1253 q1254 (@Cash.Proof.aj ℝ _ _ _)
     have q1256 := @Cash.Proof.aj ℝ q8 q1233 (Cash.Proof.leaf ⟨24665422085810591600000000, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     let q1257 := Cash.Proof.node q1233 (Cash.Proof.leaf ⟨24665422085810591600000000, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q1258 := Cash.Proof.left0 _ _ _ _ _ q1256 (@Cash.Proof.aj ℝ q8 q1257 q1164)
     let q1259 := Cash.Proof.node q1257 q1164
     have q1260 := Cash.Proof.left1 _ _ _ _ _ q1258 (@Cash.Proof.aj ℝ q8 q1166 q1259)
     let q1261 := Cash.Proof.node q1166 q1259
     have q1262 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 17096767762289329581671688, 17856⟩ Cash.Proof.eps) q1261
     have q1263 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 17096767762289329581671688, 17856⟩ Cash.Proof.eps) q1261) q1237
     have q1264 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q1260 q1262) q1263
     have q1265 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q1239 (Cash.Proof.hmul _ _ _ _ _ q1252 q106 q1255) q1264
     have q1267 := Cash.Proof.left1 _ _ _ _ _ q223 (@Cash.Proof.azr ℝ q8 q120)
     let q1273 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q110 6250 Cash.Proof.eps)
     let q1275 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q110 3125 Cash.Proof.eps)
     let q1279 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q110 781 Cash.Proof.eps)
     have q1282 := Cash.Proof.preB q110 _ _ _ 195 195 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
     have q1283 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1282 rfl
     have q1285 := fun (q1281 : Cash.L.D q1056 6) => Cash.L.Product.conflict _ _ _ q1283 _ _ _ (Cash.L.refute _ _ q849) (Cash.L.refute _ _ q849) q1281 (@Eq.refl Bool true)
     have q1287 := fun (q1280 : Cash.L.D q1057 6) => Cash.L.Product.conflict _ _ _ q1059 _ _ _ (Cash.L.refute _ _ q1285) (Cash.L.refute _ _ q1285) q1280 rfl
     have q1288 := Cash.Proof.preB q110 _ _ _ 780 1 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
     have q1289 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1288 rfl
     have q1291 := fun (q1278 : Cash.L.D q1279 6) => Cash.L.Product.conflict _ _ _ q1289 _ _ _ (Cash.L.refute _ _ q1287) (Cash.L.refute _ _ q815) q1278 (@Eq.refl Bool true)
     have q1292 := Cash.Proof.preB q110 _ _ _ 781 781 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
     have q1293 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1292 rfl
     have q1295 := fun (q1277 : Cash.L.D q175 6) => Cash.L.Product.conflict _ _ _ q1293 _ _ _ (Cash.L.refute _ _ q1291) (Cash.L.refute _ _ q1291) q1277 (@Eq.refl Bool true)
     have q1297 := fun (q1276 : Cash.L.D q176 6) => Cash.L.Product.conflict _ _ _ q178 _ _ _ (Cash.L.refute _ _ q1295) (Cash.L.refute _ _ q1295) q1276 rfl
     have q1298 := Cash.Proof.preB q110 _ _ _ 3124 1 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
     have q1299 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1298 rfl
     have q1301 := fun (q1274 : Cash.L.D q1275 6) => Cash.L.Product.conflict _ _ _ q1299 _ _ _ (Cash.L.refute _ _ q1297) (Cash.L.refute _ _ q815) q1274 (@Eq.refl Bool true)
     have q1302 := Cash.Proof.preB q110 _ _ _ 3125 3125 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
     have q1303 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1302 rfl
     have q1305 := fun (q1272 : Cash.L.D q1273 6) => Cash.L.Product.conflict _ _ _ q1303 _ _ _ (Cash.L.refute _ _ q1301) (Cash.L.refute _ _ q1301) q1272 (@Eq.refl Bool true)
     have q1306 := Cash.Proof.preB q110 _ _ _ 6250 6250 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
     have q1307 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1306 rfl
     have q1309 := fun (q1271 : Cash.L.D q529 6) => Cash.L.Product.conflict _ _ _ q1307 _ _ _ (Cash.L.refute _ _ q1305) (Cash.L.refute _ _ q1305) q1271 (@Eq.refl Bool true)
     have q1311 := fun (q1270 : Cash.L.D q530 6) => Cash.L.Product.conflict _ _ _ q532 _ _ _ (Cash.L.refute _ _ q1309) (Cash.L.refute _ _ q1309) q1270 rfl
     have q1313 := fun (q1269 : Cash.L.D q111 6) => Cash.L.Product.conflict _ _ _ q960 _ _ _ (Cash.L.refute _ _ q1311) (Cash.L.refute _ _ q1311) q1269 rfl
     have q1315 := fun (q1268 : Cash.L.D q113 6) => Cash.L.Product.conflict _ _ _ q115 _ _ _ (Cash.L.refute _ _ q1313) (Cash.L.refute _ _ q1313) q1268 rfl
     have q1316 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q8 q110)
     have q1317 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1316 q585) (@Cash.Proof.normAtom ℝ q8 q110) q819
     have q1318 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1317 q823) q827
     have q1319 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1318 q831) q835
     have q1320 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1319 q354) (@Cash.Proof.normAtom ℝ q8 q110) q841
     have q1321 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1320 q845) (@Cash.Proof.normAtom ℝ q8 q110) q792
     have q1322 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1321 q1283) q1059
     have q1323 := Cash.Proof.powSucc _ _ _ _ _ q1322 (@Cash.Proof.normAtom ℝ q8 q110) q1289
     have q1324 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1323 q1293) q178
     have q1325 := Cash.Proof.powSucc _ _ _ _ _ q1324 (@Cash.Proof.normAtom ℝ q8 q110) q1299
     have q1326 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1325 q1303) q1307
     have q1327 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1326 q532) q960
     have q1328 := @Cash.Proof.cLeaf ℝ q8 q112 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1329 := @Cash.Proof.normNeg ℝ _ (q110 ^ 100000 :) q113 (Cash.Proof.leaf ⟨0, 1, 0⟩ q112) (Cash.Proof.powDouble _ _ _ _ q1327 q115) q1328
     have q1330 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q149) q1329 (@Cash.Proof.ajs ℝ _ q244 _)
     have q1331 := And.left (And.right (And.right (Dial.geo t.toDial)))
     have q1332 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q1330 q1331
     have q1333 := @Cash.Proof.cLeaf ℝ q8 q112 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q1334 := @Cash.Proof.cLeaf ℝ q8 q243 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1335 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q112) q244 q113 (Cash.Proof.leaf ⟨0, 1, 0⟩ q243) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1333 q1334 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q1336 := @Cash.Proof.cLeaf ℝ q8 q243 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q1337 := @Cash.Proof.left1 ℝ _ q113 (Cash.Proof.leaf ⟨0, 1, 0⟩ q243) q244 Cash.Proof.z q113 q1336 (@Cash.Proof.azr ℝ q8 q113)
     have q1339 := fun (q1266 : Cash.L.D (Cash.Proof.node q120 q216) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q113) q218 q1337 q1267 _ _ 6 _ (Cash.L.refute _ _ q1315) (@Cash.L.topD ℝ q8 q244)
       (Cash.L.negD _ _ 5 q1335 (Cash.L.packD _ _ q1332)) q1266 (@Eq.refl Bool true)
     have q1340 := @Cash.Proof.cLeaf ℝ q8 q119 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1341 := Cash.Proof.both _ _ _ _ _ _ _ q1340 q223 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q1342 := Cash.L.negD _ _ _ q1341 (Cash.L.refute _ _ q1339)
     have q1343 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q119) q222) Cash.Proof.Kind.ge q1342
     have q1344 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨9998000, 0, 0⟩) (⟨0, 9998000, 0⟩) (@Cash.Proof.epsR ℝ q8 q119) rfl
     have q1345 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨9998000, 0, 0⟩) (⟨9998000, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q215) rfl
     have q1346 := Cash.Proof.mulL _ _ _ _ _ _ q1344 q1345 (@Cash.Proof.aj ℝ _ _ _)
     have q1347 := Cash.Proof.hmul _ _ _ _ _ q1343 (@Cash.Proof.hpos ℝ q8 (⟨9998000, 0, 0⟩) rfl) q1346
     let q1348 := Cash.Proof.pre (Cash.L.Lg q1180) 1 Cash.Proof.eps
     have q1349 := @Cash.Proof.aLeaf ℝ q8 q1348 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1350 := @Cash.Proof.cLeaf ℝ q8 q1348 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1351 := @Cash.Proof.left1 ℝ _ q1218 (Cash.Proof.leaf ⟨0, 2, 0⟩ q1348) (Cash.Proof.leaf ⟨2, 0, 0⟩ q1348) Cash.Proof.z q1218 q1350 (@Cash.Proof.azr ℝ q8 q1218)
     have q1352 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q1180) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q1178) q1189 q1349 q1351
     have q1353 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨9998, 0, 0⟩) (⟨9998, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q1211) rfl
     have q1354 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨9998, 0, 0⟩) (⟨0, 19996, 0⟩) (@Cash.Proof.epsR ℝ q8 q1348) (@Eq.refl Bool true)
     let q1355 := Cash.Proof.leaf ⟨9998, 0, 0⟩ q1211
     let q1356 := Cash.Proof.leaf ⟨0, 19996, 0⟩ q1348
     have q1357 := Cash.Proof.mulL _ _ _ _ _ _ q1353 q1354 (@Cash.Proof.aj ℝ q8 q1355 q1356)
     have q1358 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1352)) q1357
     have q1359 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q1347 q1358 (@Cash.Proof.right0 ℝ _ q1355 q1356 _ _ _ (@Cash.Proof.left1 ℝ _ _ _ q1355 _ _ (@Cash.Proof.aj ℝ _ _ q1355) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ q1356))
     have q1360 := @Cash.Proof.aLeaf ℝ q8 q215 (⟨0, 639872, 0⟩) (⟨9998000, 0, 0⟩) (⟨9358128, 0, 0⟩) rfl
     let q1361 := Cash.Proof.leaf ⟨9358128, 0, 0⟩ q215
     have q1362 := Cash.Proof.right0 _ _ _ _ _ q1360 (@Cash.Proof.aj ℝ q8 q1361 q1355)
     let q1363 := Cash.Proof.node q1361 q1355
     have q1364 := Cash.Proof.left1 _ _ _ _ _ q1362 (@Cash.Proof.aj ℝ q8 q1257 q1363)
     let q1365 := Cash.Proof.node q1257 q1363
     have q1366 := Cash.Proof.left1 _ _ _ _ _ q1364 (@Cash.Proof.aj ℝ q8 q1166 q1365)
     let q1367 := Cash.Proof.leaf ⟨0, 9998000, 0⟩ q119
     have q1368 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 17096767762289329581671688, 17856⟩ Cash.Proof.eps) q1367
     let q1369 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 17096767762289329581671688, 17856⟩ Cash.Proof.eps) q1367
     let q1370 := Cash.Proof.node q1166 q1365
     have q1371 := Cash.Proof.both _ _ _ _ _ _ _ q1368 q1366 (@Cash.Proof.aj ℝ q8 q1369 q1370)
     have q1372 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q1369 q1370) (Cash.Proof.node q1356 q1237)
     have q1373 := Cash.Proof.both _ _ _ _ _ _ _ q1371 (@Cash.Proof.ajs ℝ q8 q1237 q1356) q1372
     have q1374 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q1265 q1359 q1373
     have q1375 := @Cash.Proof.aLeaf ℝ q8 q215 (⟨0, 1279744, 0⟩) (⟨9358128, 0, 0⟩) (⟨8078384, 0, 0⟩) rfl
     let q1376 := Cash.Proof.leaf ⟨8078384, 0, 0⟩ q215
     have q1377 := Cash.Proof.right0 _ _ _ _ _ q1375 (@Cash.Proof.aj ℝ q8 q1376 q1355)
     let q1378 := Cash.Proof.node q1376 q1355
     have q1379 := Cash.Proof.right1 _ _ _ _ _ q1377 (@Cash.Proof.aj ℝ q8 q1257 q1378)
     let q1380 := Cash.Proof.node q1257 q1378
     have q1381 := Cash.Proof.left1 _ _ _ _ _ q1379 (@Cash.Proof.aj ℝ q8 q1138 q1380)
     let q1382 := Cash.Proof.node q1166 q1087
     have q1383 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q1087 q1166) (@Cash.Proof.aj ℝ q8 q1382 q1127)
     let q1384 := Cash.Proof.node q1382 q1127
     let q1385 := Cash.Proof.node q1138 q1380
     have q1386 := Cash.Proof.both _ _ _ _ _ _ _ q1383 q1381 (@Cash.Proof.aj ℝ q8 q1384 q1385)
     let q1387 := Cash.Proof.node q1384 q1385
     have q1388 := Cash.Proof.right1 _ _ _ _ _ q1386 (@Cash.Proof.aj ℝ q8 q1369 q1387)
     let q1389 := Cash.Proof.node q1356 q1070
     let q1390 := Cash.Proof.node q1092 q1237
     have q1391 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q1070 q1356) (@Cash.Proof.aj ℝ q8 q1092 q1237) (@Cash.Proof.aj ℝ q8 q1389 q1390)
     have q1392 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q1369 q1387) (Cash.Proof.node q1389 q1390)
     have q1394 := @Cash.Proof.cLeaf ℝ q8 q902 (⟨639872, 0, 0⟩) (⟨0, 639872, 0⟩) rfl
     have q1395 := @Cash.Proof.cLeaf ℝ q8 q915 (⟨40951808000, 0, 0⟩) (⟨0, 40951808000, 0⟩) rfl
     have q1396 := @Cash.Proof.both ℝ _ q908 q921 q1166 q1087 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1394 q1395 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q1397 := @Cash.Proof.left1 ℝ _ q897 q926 q1382 Cash.Proof.z q897 q1396 (@Cash.Proof.azr ℝ q8 q897)
     let q1398 := Cash.Proof.node q897 q985
     have q1399 := @Cash.Proof.left0 ℝ _ q927 q985 q1382 q897 q1398 q1397 (@Cash.Proof.aj ℝ q8 q897 q985)
     let q1400 := Cash.Proof.node q1000 q1398
     have q1401 := @Cash.Proof.left1 ℝ _ q1000 q986 q1382 q1398 q1400 q1399 (@Cash.Proof.aj ℝ q8 q1000 q1398)
     have q1402 := @Cash.Proof.cLeaf ℝ q8 q1013 (⟨1279744, 0, 0⟩) (⟨0, 1279744, 0⟩) rfl
     have q1403 := @Cash.Proof.left0 ℝ _ q1028 q1037 q1127 Cash.Proof.z q1037 q1402 (@Cash.Proof.azl ℝ q8 q1037)
     have q1404 := @Cash.Proof.both ℝ _ q1001 q1046 q1382 q1127 q1400 q1037 (Cash.Proof.node q1400 q1037) q1401 q1403 (@Cash.Proof.aj ℝ q8 q1400 q1037)
     have q1405 := @Cash.Proof.cLeaf ℝ q8 q899 (⟨0, 1279744, 0⟩) (⟨1279744, 0, 0⟩) rfl
     have q1406 := @Cash.Proof.right1 ℝ _ q1130 q1124 q909 Cash.Proof.z q1130 q1405 (@Cash.Proof.azr ℝ q8 q1130)
     let q1407 := Cash.Proof.node q1069 q1130
     have q1408 := @Cash.Proof.right1 ℝ _ q1069 q1131 q909 q1130 q1407 q1406 (@Cash.Proof.aj ℝ q8 q1069 q1130)
     have q1409 := Cash.Proof.right0 _ _ _ _ _ q1408 (@Cash.Proof.aj ℝ q8 q1407 q1380)
     have q1410 := Cash.Proof.both _ _ _ _ _ _ _ q1404 q1409 (@Cash.Proof.aj ℝ _ _ _)
     have q1411 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q1369 q1049) (Cash.Proof.node (Cash.Proof.node q1400 q1037) (Cash.Proof.node q1407 q1380))
     have q1412 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q1049 q1369) q1410 q1411
     have q1413 := @Cash.Proof.cLeaf ℝ q8 q66 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1414 := @Cash.Proof.right1 ℝ _ q1091 q73 q67 Cash.Proof.z q1091 q1413 (@Cash.Proof.azr ℝ q8 q1091)
     let q1415 := Cash.Proof.node q1091 q1237
     have q1416 := @Cash.Proof.right0 ℝ _ q1092 q1237 q67 q1091 q1415 q1414 (@Cash.Proof.aj ℝ q8 q1091 q1237)
     have q1417 := Cash.Proof.left0 _ _ _ _ _ q1416 (@Cash.Proof.aj ℝ q8 q1415 q1006)
     have q1418 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q1389 q1052) (Cash.Proof.node q1415 q1006)
     have q1419 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q1052 q1389) q1417 q1418
     have q1420 := Cash.Proof.both _ _ _ _ _ _ _ q1412 q1419 (@Cash.Proof.aj ℝ _ _ _)
     have q1422 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨17096767762289329581671688, 0, 17856⟩) (⟨0, 17096767762289329581671688, 17856⟩) rfl
     have q1423 := @Cash.Proof.cLeaf ℝ q8 q119 (⟨9998000, 0, 0⟩) (⟨0, 9998000, 0⟩) rfl
     have q1424 := Cash.Proof.both _ _ _ _ _ _ _ q1422 q1423 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q1425 := @Cash.Proof.left0 ℝ _ (Cash.Proof.node (Cash.Proof.leaf ⟨17096767762289329581671688, 0, 17856⟩ Cash.Proof.eps) q125) q143 q1369 Cash.Proof.z q143 q1424 (@Cash.Proof.azl ℝ q8 q143)
     have q1426 := Cash.Proof.left0 _ _ _ _ _ q1425 (@Cash.Proof.aj ℝ q8 q143 q163)
     have q1427 := @Cash.Proof.cLeaf ℝ q8 q358 (⟨10237952000, 0, 0⟩) (⟨0, 10237952000, 0⟩) rfl
     have q1428 := @Cash.Proof.left1 ℝ _ q746 q364 q893 Cash.Proof.z q746 q1427 (@Cash.Proof.azr ℝ q8 q746)
     have q1429 := @Cash.Proof.left0 ℝ _ q749 q497 q893 q746 (Cash.Proof.node q746 q497) q1428 (@Cash.Proof.aj ℝ q8 q746 q497)
     have q1430 := @Cash.Proof.aj ℝ q8 q188 (Cash.Proof.node q746 q497)
     have q1431 := @Cash.Proof.cLeaf ℝ q8 q536 (⟨39992000, 0, 0⟩) (⟨0, 39992000, 0⟩) rfl
     have q1432 := @Cash.Proof.cLeaf ℝ q8 q674 (⟨2559488, 0, 0⟩) (⟨0, 2559488, 0⟩) rfl
     have q1433 := @Cash.Proof.cLeaf ℝ q8 q589 (⟨327614464000, 0, 0⟩) (⟨0, 327614464000, 0⟩) rfl
     have q1434 := @Cash.Proof.aLeaf ℝ q8 q586 (⟨344571072000, 0, 0⟩) (⟨0, 342971392000, 0⟩) (⟨1599680000, 0, 0⟩) rfl
     let q1435 := Cash.Proof.leaf ⟨1599680000, 0, 0⟩ q586
     have q1436 := Cash.Proof.both _ _ _ _ _ _ _ q1433 q1434 (@Cash.Proof.azl ℝ q8 q1435)
     have q1437 := Cash.Proof.both _ _ _ _ _ _ _ q1436 q1432 (@Cash.Proof.azr ℝ q8 q1435)
     have q1438 := Cash.Proof.both _ _ _ _ _ _ _ q1431 q1437 (@Cash.Proof.azl ℝ q8 q1435)
     have q1439 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q1429 q1430) q1438 (@Cash.Proof.aj ℝ _ _ q1435)
     have q1440 := Cash.Proof.both _ _ _ _ _ _ _ q1426 q1439 (@Cash.Proof.aj ℝ _ _ _)
     have q1441 := @Cash.Proof.cLeaf ℝ q8 q391 (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) rfl
     have q1442 := @Cash.Proof.right0 ℝ _ q780 q863 q494 Cash.Proof.z q863 q1441 (@Cash.Proof.azl ℝ q8 q863)
     let q1443 := Cash.Proof.node q863 q871
     have q1444 := @Cash.Proof.right0 ℝ _ (Cash.Proof.node q780 q863) q871 q494 q863 q1443 q1442 (@Cash.Proof.aj ℝ q8 q863 q871)
     have q1445 := @Cash.Proof.cLeaf ℝ q8 q116 (⟨0, 19996000, 0⟩) (⟨19996000, 0, 0⟩) rfl
     have q1446 := @Cash.Proof.right1 ℝ _ q955 q975 q126 Cash.Proof.z q955 q1445 (@Cash.Proof.azr ℝ q8 q955)
     let q1447 := Cash.Proof.node q897 q955
     have q1448 := @Cash.Proof.right1 ℝ _ q897 q985 q126 q955 q1447 q1446 (@Cash.Proof.aj ℝ q8 q897 q955)
     have q1449 := Cash.Proof.both _ _ _ _ _ _ _ q1444 q1448 (@Cash.Proof.aj ℝ q8 q1443 q1447)
     have q1450 := @Cash.Proof.cLeaf ℝ q8 q331 (⟨0, 128, 0⟩) (⟨128, 0, 0⟩) rfl
     have q1451 := @Cash.Proof.azr ℝ q8 (Cash.Proof.node q1443 q1447)
     have q1452 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 24665422085810591600000000, 17856⟩) (⟨24665422085810591600000000, 0, 17856⟩) rfl
     have q1453 := @Cash.Proof.cLeaf ℝ q8 q376 (⟨0, 639872, 0⟩) (⟨639872, 0, 0⟩) rfl
     have q1454 := @Cash.Proof.aLeaf ℝ q8 q12 (⟨0, 16, 0⟩) (⟨9998, 0, 0⟩) (⟨9982, 0, 0⟩) rfl
     let q1455 := Cash.Proof.leaf ⟨9982, 0, 0⟩ q12
     have q1456 := Cash.Proof.both _ _ _ _ _ _ _ q1453 q1454 (@Cash.Proof.azl ℝ q8 q1455)
     have q1457 := Cash.Proof.both _ _ _ _ _ _ _ q1456 q1452 (@Cash.Proof.azr ℝ q8 q1455)
     have q1458 := @Cash.Proof.aLeaf ℝ q8 q215 (⟨0, 2959408, 0⟩) (⟨8078384, 0, 0⟩) (⟨5118976, 0, 0⟩) rfl
     let q1459 := Cash.Proof.leaf ⟨5118976, 0, 0⟩ q215
     have q1460 := Cash.Proof.right0 _ _ _ _ _ q1458 (@Cash.Proof.aj ℝ q8 q1459 q1355)
     let q1461 := Cash.Proof.node q1459 q1355
     have q1462 := Cash.Proof.both _ _ _ _ _ _ _ q1457 q1460 (@Cash.Proof.aj ℝ q8 q1455 q1461)
     have q1463 := @Cash.Proof.cLeaf ℝ q8 q355 (⟨0, 20475904000, 0⟩) (⟨20475904000, 0, 0⟩) rfl
     have q1464 := @Cash.Proof.right0 ℝ _ q1088 q438 q365 Cash.Proof.z q438 q1463 (@Cash.Proof.azl ℝ q8 q438)
     have q1465 := @Cash.Proof.right1 ℝ _ q1069 q1130 q365 q438 (Cash.Proof.node q1069 q438) q1464 (@Cash.Proof.aj ℝ q8 q1069 q438)
     have q1466 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q1069 q438) (Cash.Proof.node q1455 q1461)
     have q1467 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q1449 q1450 q1451) (Cash.Proof.both _ _ _ _ _ _ _ q1465 q1462 q1466) (@Cash.Proof.aj ℝ _ _ _)
     have q1468 := Cash.Proof.both _ _ _ _ _ _ _ q1440 q1467 (@Cash.Proof.aj ℝ _ _ _)
     let q1469 := Cash.Proof.node q1038 q578
     have q1470 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q578 q1038) (@Cash.Proof.aj ℝ q8 q1469 q189)
     let q1471 := Cash.Proof.node q144 q922
     let q1472 := Cash.Proof.node q1469 q189
     have q1473 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q144 q922) q1470 (@Cash.Proof.aj ℝ q8 q1471 q1472)
     let q1474 := Cash.Proof.node q1471 q1472
     have q1475 := Cash.Proof.right1 _ _ _ _ _ q1473 (@Cash.Proof.aj ℝ q8 q1389 q1474)
     let q1476 := Cash.Proof.node q781 q712
     have q1477 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q712 q781) (@Cash.Proof.aj ℝ q8 q864 q1476)
     let q1478 := Cash.Proof.node q864 q1476
     have q1479 := Cash.Proof.right1 _ _ _ _ _ q1477 (@Cash.Proof.aj ℝ q8 q1415 q1478)
     have q1480 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q1389 q1474) (Cash.Proof.node q1415 q1478)
     have q1481 := Cash.Proof.both _ _ _ _ _ _ _ q1468 (Cash.Proof.both _ _ _ _ _ _ _ q1475 q1479 q1480) (@Cash.Proof.aj ℝ _ _ _)
     let q1484 := Cash.Proof.pre (Cash.L.Lg q415) 1 Cash.Proof.eps
     let q1485 := Cash.Proof.pre (Cash.L.Lg q417) 1 Cash.Proof.eps
     let q1486 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1485
     let q1487 := Cash.Proof.node q13 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q1484) q1486)
     have q1488 := @Cash.Proof.cLeaf ℝ q8 q1485 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q1489 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1484
     have q1490 := Cash.Proof.left1 _ _ _ _ _ q1488 (@Cash.Proof.azr ℝ q8 q1489)
     have q1491 := Cash.Proof.both _ _ _ _ _ _ _ q398 q1490 (@Cash.Proof.azl ℝ q8 q1489)
     have q1492 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q417) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q11) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q415) q455
       (@Cash.Proof.ajs ℝ q8 q1486 q13) q1491
     have q1494 := @Cash.Proof.cLeaf ℝ q8 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1495 := @Cash.Proof.cLeaf ℝ q8 q1484 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q1496 := @Cash.Proof.cLeaf ℝ q8 q1485 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1497 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q1484) q1486 q1489 (Cash.Proof.leaf ⟨0, 1, 0⟩ q1485) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1495 q1496 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q1498 := Cash.Proof.both _ _ _ _ _ _ _ q1494 q1497 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q1502 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1024, 0⟩) (⟨0, 1024, 0⟩) (@Cash.Proof.epsR ℝ q8 q12) rfl
     have q1503 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1024, 0⟩) (⟨1024, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q1484) rfl
     have q1504 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1024, 0⟩) (⟨0, 1024, 0⟩) (@Cash.Proof.epsR ℝ q8 q1485) (@Eq.refl Bool true)
     let q1505 := Cash.Proof.leaf ⟨1024, 0, 0⟩ q1484
     let q1506 := Cash.Proof.leaf ⟨0, 1024, 0⟩ q1485
     have q1507 := Cash.Proof.mulL _ _ _ _ _ _ q1503 q1504 (@Cash.Proof.aj ℝ q8 q1505 q1506)
     let q1508 := Cash.Proof.leaf ⟨0, 1024, 0⟩ q12
     have q1509 := @Cash.Proof.aj ℝ q8 q1508 (Cash.Proof.node q1505 q1506)
     have q1511 := @Cash.Proof.aLeaf ℝ q8 q388 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     let q1512 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q9 1250 Cash.Proof.eps)
     have q1513 := Cash.Proof.preB q9 _ _ _ 625 625 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
     have q1514 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1513 rfl
     have q1515 := @Cash.Proof.cLeaf ℝ q8 q388 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q1516 := Cash.Proof.pre (Cash.L.Lg q1512) 1 Cash.Proof.eps
     let q1517 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1516
     have q1518 := Cash.Proof.left0 _ _ _ _ _ q1515 (@Cash.Proof.azl ℝ q8 q1517)
     have q1519 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q387) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q1512) q1514 q1511 q1518
     have q1520 := @Cash.Proof.cLeaf ℝ q8 q1516 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1521 := Cash.Proof.both _ _ _ _ _ _ _ q1515 q1520 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q1522 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q388) rfl
     have q1523 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q8 q1516) rfl
     let q1524 := Cash.Proof.leaf ⟨0, 1, 1⟩ q1516
     have q1525 := Cash.Proof.mulL _ _ _ _ _ _ q1522 q1523 (@Cash.Proof.aj ℝ q8 q389 q1524)
     have q1526 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 1⟩) rfl) q1525 (Cash.L.negD _ _ 4 q1521 (Cash.L.packD _ _ q1519))
     have q1527 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q389 q1524) Cash.Proof.Kind.eq q1526
     have q1528 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@Cash.Proof.epsR ℝ q8 q388) rfl
     have q1529 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 16, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q1516) rfl
     let q1530 := Cash.Proof.leaf ⟨0, 16, 0⟩ q388
     let q1531 := Cash.Proof.leaf ⟨8, 0, 0⟩ q1516
     have q1532 := Cash.Proof.mulL _ _ _ _ _ _ q1528 q1529 (@Cash.Proof.aj ℝ q8 q1530 q1531)
     have q1534 := @Cash.Proof.aLeaf ℝ q8 q934 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1535 := @Cash.Proof.cLeaf ℝ q8 q934 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q1536 := Cash.Proof.pre (Cash.L.Lg q809) 1 Cash.Proof.eps
     let q1537 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1536
     have q1538 := Cash.Proof.left0 _ _ _ _ _ q1535 (@Cash.Proof.azl ℝ q8 q1537)
     have q1539 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q811) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q809) q823 q1534 q1538
     have q1540 := @Cash.Proof.cLeaf ℝ q8 q1536 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1541 := Cash.Proof.both _ _ _ _ _ _ _ q1535 q1540 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q1542 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q934) rfl
     have q1543 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q8 q1536) rfl
     have q1544 := Cash.Proof.mulL _ _ _ _ _ _ q1542 q1543 (@Cash.Proof.aj ℝ _ q938 _)
     have q1545 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 1⟩) rfl) q1544 (Cash.L.negD _ _ 4 q1541 (Cash.L.packD _ _ q1539))
     have q1546 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q938 (Cash.Proof.leaf ⟨0, 1, 1⟩ q1536)) Cash.Proof.Kind.eq q1545
     have q1547 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 327614464000, 0⟩) (⟨0, 327614464000, 0⟩) (@Cash.Proof.epsR ℝ q8 q934) rfl
     have q1548 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 327614464000, 0⟩) (⟨163807232000, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q1536) rfl
     have q1549 := Cash.Proof.mulL _ _ _ _ _ _ q1547 q1548 (@Cash.Proof.aj ℝ _ _ _)
     have q1551 := @Cash.Proof.aLeaf ℝ q8 q311 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1552 := @Cash.Proof.cLeaf ℝ q8 q311 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1553 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q1348)
     have q1554 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q305) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q1180) q1185 q1551 (Cash.Proof.left0 _ _ _ _ _ q1552 q1553)
     have q1555 := @Cash.Proof.cLeaf ℝ q8 q1348 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1556 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q311) (Cash.Proof.leaf ⟨1, 0, 0⟩ q1348) (Cash.Proof.leaf ⟨2, 0, 0⟩ q311) (Cash.Proof.leaf ⟨0, 1, 0⟩ q1348) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1552 q1555
       (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q1557 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q311) rfl
     have q1558 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q8 q1348) rfl
     let q1559 := Cash.Proof.leaf ⟨0, 1, 1⟩ q1348
     have q1560 := Cash.Proof.mulL _ _ _ _ _ _ q1557 q1558 (@Cash.Proof.aj ℝ q8 q312 q1559)
     have q1561 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 1⟩) rfl) q1560 (Cash.L.negD _ _ 4 q1556 (Cash.L.packD _ _ q1554))
     have q1562 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q312 q1559) Cash.Proof.Kind.eq q1561
     have q1563 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 39992, 0⟩) (⟨0, 39992, 0⟩) (@Cash.Proof.epsR ℝ q8 q311) rfl
     have q1564 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 39992, 0⟩) (⟨19996, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q1348) rfl
     let q1565 := Cash.Proof.leaf ⟨0, 39992, 0⟩ q311
     let q1566 := Cash.Proof.leaf ⟨19996, 0, 0⟩ q1348
     have q1567 := Cash.Proof.mulL _ _ _ _ _ _ q1563 q1564 (@Cash.Proof.aj ℝ q8 q1565 q1566)
     have q1568 := @Cash.Proof.aLeaf ℝ q8 q786 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1569 := @Cash.Proof.cLeaf ℝ q8 q786 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1570 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q1060)
     have q1571 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q785) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q1056) q1283 q1568 (Cash.Proof.left0 _ _ _ _ _ q1569 q1570)
     have q1572 := @Cash.Proof.cLeaf ℝ q8 q1060 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1573 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q786) (Cash.Proof.leaf ⟨1, 0, 0⟩ q1060) (Cash.Proof.leaf ⟨2, 0, 0⟩ q786) (Cash.Proof.leaf ⟨0, 1, 0⟩ q1060) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1569 q1572
       (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q1574 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q786) rfl
     have q1575 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q8 q1060) rfl
     let q1576 := Cash.Proof.leaf ⟨0, 1, 1⟩ q1060
     have q1577 := Cash.Proof.mulL _ _ _ _ _ _ q1574 q1575 (@Cash.Proof.aj ℝ q8 q794 q1576)
     have q1578 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 1⟩) rfl) q1577 (Cash.L.negD _ _ 4 q1573 (Cash.L.packD _ _ q1571))
     have q1579 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q794 q1576) Cash.Proof.Kind.eq q1578
     have q1580 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 5118976000, 0⟩) (⟨0, 5118976000, 0⟩) (@Cash.Proof.epsR ℝ q8 q786) rfl
     have q1581 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 5118976000, 0⟩) (⟨2559488000, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q1060) rfl
     let q1582 := Cash.Proof.leaf ⟨0, 5118976000, 0⟩ q786
     let q1583 := Cash.Proof.leaf ⟨2559488000, 0, 0⟩ q1060
     have q1584 := Cash.Proof.mulL _ _ _ _ _ _ q1580 q1581 (@Cash.Proof.aj ℝ q8 q1582 q1583)
     have q1585 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q1562 q1567) (Cash.Proof.heqMul _ _ _ q1579 q1584) (@Cash.Proof.both ℝ _ q1565 q1566 q1582 q1583 _ _ _ (@Cash.Proof.aj ℝ _ q1565 q1582) (@Cash.Proof.aj ℝ _ q1566 q1583)
       (@Cash.Proof.aj ℝ _ _ _))
     let q1586 := Cash.Proof.leaf ⟨0, 327614464000, 0⟩ q934
     let q1587 := Cash.Proof.node q1582 q1586
     have q1588 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q1586 q1582) (@Cash.Proof.aj ℝ q8 q1587 q1508)
     let q1589 := Cash.Proof.node q1565 q1530
     let q1590 := Cash.Proof.node q1587 q1508
     have q1591 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q1530 q1565) q1588 (@Cash.Proof.aj ℝ q8 q1589 q1590)
     let q1592 := Cash.Proof.node (Cash.Proof.node q1505 q1531) (Cash.Proof.leaf ⟨163807232000, 0, 0⟩ q1536)
     let q1593 := Cash.Proof.node q1566 q1583
     let q1594 := Cash.Proof.node q1592 q1593
     have q1595 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q1592 q1593) (@Cash.Proof.aj ℝ q8 q1594 q1506)
     have q1596 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q1589 q1590) (Cash.Proof.node q1594 q1506)
     let q1599 := Cash.Proof.pre (Cash.L.Lg q413) 1 Cash.Proof.eps
     let q1600 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1599
     let q1601 := Cash.Proof.node q13 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q134) q1600)
     have q1602 := @Cash.Proof.cLeaf ℝ q8 q1599 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q1603 := Cash.Proof.leaf ⟨1, 0, 0⟩ q134
     have q1604 := Cash.Proof.left1 _ _ _ _ _ q1602 (@Cash.Proof.azr ℝ q8 q1603)
     have q1605 := Cash.Proof.both _ _ _ _ _ _ _ q398 q1604 (@Cash.Proof.azl ℝ q8 q1603)
     have q1606 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q413) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q11) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q130) q463
       (@Cash.Proof.ajs ℝ q8 q1600 q13) q1605
     have q1608 := @Cash.Proof.cLeaf ℝ q8 q134 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q1609 := @Cash.Proof.cLeaf ℝ q8 q1599 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1610 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q134) q1600 q1603 (Cash.Proof.leaf ⟨0, 1, 0⟩ q1599) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1608 q1609 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q1611 := Cash.Proof.both _ _ _ _ _ _ _ q1494 q1610 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q1615 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 512, 0⟩) (⟨0, 512, 0⟩) (@Cash.Proof.epsR ℝ q8 q12) rfl
     have q1616 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 512, 0⟩) (⟨512, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q134) rfl
     have q1617 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 512, 0⟩) (⟨0, 512, 0⟩) (@Cash.Proof.epsR ℝ q8 q1599) rfl
     let q1618 := Cash.Proof.leaf ⟨512, 0, 0⟩ q134
     let q1619 := Cash.Proof.leaf ⟨0, 512, 0⟩ q1599
     have q1620 := Cash.Proof.mulL _ _ _ _ _ _ q1616 q1617 (@Cash.Proof.aj ℝ q8 q1618 q1619)
     let q1621 := Cash.Proof.leaf ⟨0, 512, 0⟩ q12
     have q1622 := @Cash.Proof.aj ℝ q8 q1621 (Cash.Proof.node q1618 q1619)
     have q1624 := @Cash.Proof.aLeaf ℝ q8 q1536 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1625 := @Cash.Proof.cLeaf ℝ q8 q1536 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1626 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q912)
     have q1627 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q809) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q807) q827 q1624 (Cash.Proof.left0 _ _ _ _ _ q1625 q1626)
     have q1628 := @Cash.Proof.cLeaf ℝ q8 q912 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1629 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q1536) (Cash.Proof.leaf ⟨1, 0, 0⟩ q912) (Cash.Proof.leaf ⟨2, 0, 0⟩ q1536) (Cash.Proof.leaf ⟨0, 1, 0⟩ q912) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1625 q1628
       (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q1630 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q1536) rfl
     have q1631 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q8 q912) rfl
     let q1632 := Cash.Proof.leaf ⟨0, 1, 1⟩ q912
     have q1633 := Cash.Proof.mulL _ _ _ _ _ _ q1630 q1631 (@Cash.Proof.aj ℝ q8 q1537 q1632)
     have q1634 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 1⟩) rfl) q1633 (Cash.L.negD _ _ 4 q1629 (Cash.L.packD _ _ q1627))
     have q1635 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q1537 q1632) Cash.Proof.Kind.eq q1634
     have q1636 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 163807232000, 0⟩) (⟨0, 163807232000, 0⟩) (@Cash.Proof.epsR ℝ q8 q1536) rfl
     have q1637 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 163807232000, 0⟩) (⟨81903616000, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q912) rfl
     let q1638 := Cash.Proof.leaf ⟨0, 163807232000, 0⟩ q1536
     let q1639 := Cash.Proof.leaf ⟨81903616000, 0, 0⟩ q912
     have q1640 := Cash.Proof.mulL _ _ _ _ _ _ q1636 q1637 (@Cash.Proof.aj ℝ q8 q1638 q1639)
     let q1641 := Cash.Proof.node q1618 q1639
     have q1642 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q1618 q1639) (@Cash.Proof.aj ℝ q8 q1638 q1641)
     let q1643 := Cash.Proof.node q1638 q1641
     have q1644 := Cash.Proof.left0 _ _ _ _ _ q1642 (@Cash.Proof.aj ℝ q8 q1643 q1619)
     have q1645 := @Cash.Proof.aj ℝ q8 q1621 (Cash.Proof.node q1643 q1619)
     let q1647 := Cash.Proof.pre (Cash.L.Lg q1275) 1 Cash.Proof.eps
     have q1648 := @Cash.Proof.aLeaf ℝ q8 q1647 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1649 := @Cash.Proof.cLeaf ℝ q8 q1647 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q1650 := Cash.Proof.pre (Cash.L.Lg q1273) 1 Cash.Proof.eps
     let q1651 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1650
     have q1652 := Cash.Proof.left1 _ _ _ _ _ q1649 (@Cash.Proof.azr ℝ q8 q1651)
     have q1653 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q1275) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q1273) q1303 q1648 q1652
     have q1654 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨159968000, 0, 0⟩) (⟨159968000, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q1650) (@Eq.refl Bool true)
     have q1655 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨159968000, 0, 0⟩) (⟨0, 319936000, 0⟩) (@Cash.Proof.epsR ℝ q8 q1647) (@Eq.refl Bool true)
     let q1656 := Cash.Proof.leaf ⟨159968000, 0, 0⟩ q1650
     let q1657 := Cash.Proof.leaf ⟨0, 319936000, 0⟩ q1647
     have q1658 := Cash.Proof.mulL _ _ _ _ _ _ q1654 q1655 (@Cash.Proof.aj ℝ q8 q1656 q1657)
     have q1659 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1653)) q1658
     let q1660 := Cash.Proof.node q1641 q1656
     have q1661 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q1641 q1656) (@Cash.Proof.aj ℝ q8 q1638 q1660)
     let q1662 := Cash.Proof.node q1638 q1660
     let q1663 := Cash.Proof.node q1657 q1619
     have q1664 := Cash.Proof.both _ _ _ _ _ _ _ q1661 (@Cash.Proof.ajs ℝ q8 q1619 q1657) (@Cash.Proof.aj ℝ q8 q1662 q1663)
     have q1665 := @Cash.Proof.aj ℝ q8 q1621 (Cash.Proof.node q1662 q1663)
     let q1668 := Cash.Proof.node (Cash.Proof.node q138 q13) (Cash.Proof.leaf ⟨0, 1, 0⟩ q1030)
     have q1669 := @Cash.Proof.cLeaf ℝ q8 q137 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q1670 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q137) q392 q138 q13 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1669 q398 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q1671 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q1030)
     have q1672 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q131) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q11) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q409) q469 (@Cash.Proof.aj ℝ q8 q138 q13)
       (Cash.Proof.left0 _ _ _ _ _ q1670 q1671)
     have q1674 := @Cash.Proof.cLeaf ℝ q8 q1030 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q1675 := @Cash.Proof.cLeaf ℝ q8 q137 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1676 := @Cash.Proof.both ℝ _ q138 q13 (Cash.Proof.leaf ⟨0, 1, 0⟩ q137) q392 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1675 q1494 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q1677 := Cash.Proof.both _ _ _ _ _ _ _ q1676 q1674 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q1681 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 256, 0⟩) (⟨256, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q1030) rfl
     have q1682 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 256, 0⟩) (⟨0, 256, 0⟩) (@Cash.Proof.epsR ℝ q8 q137) rfl
     have q1683 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 256, 0⟩) (⟨0, 256, 0⟩) (@Cash.Proof.epsR ℝ q8 q12) rfl
     let q1684 := Cash.Proof.leaf ⟨0, 256, 0⟩ q137
     let q1685 := Cash.Proof.leaf ⟨0, 256, 0⟩ q12
     have q1686 := Cash.Proof.mulL _ _ _ _ _ _ q1682 q1683 (@Cash.Proof.aj ℝ q8 q1684 q1685)
     let q1687 := Cash.Proof.leaf ⟨256, 0, 0⟩ q1030
     have q1688 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q1684 q1685) q1687
     let q1690 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q9 5000 Cash.Proof.eps)
     let q1691 := Cash.Proof.pre q9 10000 Cash.Proof.eps
     let q1692 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1691
     have q1693 := Cash.Proof.preB q9 _ _ _ 5000 5000 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
     have q1694 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1693 rfl
     let q1695 := Cash.Proof.pre (Cash.L.Lg q1690) 1 Cash.Proof.eps
     have q1696 := @Cash.Proof.aLeaf ℝ q8 q1695 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1697 := @Cash.Proof.cLeaf ℝ q8 q1695 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q1698 := Cash.Proof.pre (Cash.L.Lg q1692) 1 Cash.Proof.eps
     let q1699 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1698
     have q1700 := Cash.Proof.left1 _ _ _ _ _ q1697 (@Cash.Proof.azr ℝ q8 q1699)
     have q1701 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q1690) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q1692) q1694 q1696 q1700
     have q1703 := @Cash.Proof.aLeaf ℝ q8 q157 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1704 := @Cash.Proof.cLeaf ℝ q8 q157 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1705 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q157) q553 (Cash.Proof.leaf ⟨2, 0, 0⟩ q157) Cash.Proof.z q553 q1704 (@Cash.Proof.azl ℝ q8 q553)
     have q1706 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q151) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q548) q564 q1703 q1705
     have q1707 := @Cash.Proof.cLeaf ℝ q8 q549 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1708 := Cash.Proof.both _ _ _ _ _ _ _ q1704 q1707 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q1709 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q157) rfl
     have q1710 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q8 q549) rfl
     let q1711 := Cash.Proof.leaf ⟨0, 1, 1⟩ q549
     have q1712 := Cash.Proof.mulL _ _ _ _ _ _ q1709 q1710 (@Cash.Proof.aj ℝ q8 q158 q1711)
     have q1713 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 1⟩) rfl) q1712 (Cash.L.negD _ _ 4 q1708 (Cash.L.packD _ _ q1706))
     have q1714 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q158 q1711) Cash.Proof.Kind.eq q1713
     have q1715 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 159968, 0⟩) (⟨0, 159968, 0⟩) (@Cash.Proof.epsR ℝ q8 q157) rfl
     have q1716 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 159968, 0⟩) (⟨79984, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q549) rfl
     let q1717 := Cash.Proof.leaf ⟨0, 159968, 0⟩ q157
     let q1718 := Cash.Proof.leaf ⟨79984, 0, 0⟩ q549
     have q1719 := Cash.Proof.mulL _ _ _ _ _ _ q1715 q1716 (@Cash.Proof.aj ℝ q8 q1717 q1718)
     have q1721 := @Cash.Proof.aLeaf ℝ q8 q12 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1722 := @Cash.Proof.cLeaf ℝ q8 q12 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q1723 := Cash.Proof.pre (Cash.L.Lg q421) 1 Cash.Proof.eps
     let q1724 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1723
     have q1725 := Cash.Proof.left0 _ _ _ _ _ q1722 (@Cash.Proof.azl ℝ q8 q1724)
     have q1726 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q11) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q421) q443 q1721 q1725
     have q1727 := @Cash.Proof.cLeaf ℝ q8 q1723 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1728 := Cash.Proof.both _ _ _ _ _ _ _ q1722 q1727 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q1729 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q12) rfl
     have q1730 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q8 q1723) rfl
     have q1731 := Cash.Proof.mulL _ _ _ _ _ _ q1729 q1730 (@Cash.Proof.aj ℝ _ q13 _)
     have q1732 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 1⟩) rfl) q1731 (Cash.L.negD _ _ 4 q1728 (Cash.L.packD _ _ q1726))
     have q1733 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q13 (Cash.Proof.leaf ⟨0, 1, 1⟩ q1723)) Cash.Proof.Kind.eq q1732
     have q1734 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8192, 0⟩) (⟨0, 8192, 0⟩) (@Cash.Proof.epsR ℝ q8 q12) rfl
     have q1735 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 8192, 0⟩) (⟨4096, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q1723) rfl
     have q1736 := Cash.Proof.mulL _ _ _ _ _ _ q1734 q1735 (@Cash.Proof.aj ℝ _ _ _)
     have q1737 := @Cash.Proof.aLeaf ℝ q8 q12 (⟨0, 256, 0⟩) (⟨0, 8192, 0⟩) (⟨0, 8448, 0⟩) rfl
     let q1738 := Cash.Proof.node q1684 q1717
     let q1739 := Cash.Proof.leaf ⟨0, 8448, 0⟩ q12
     have q1740 := Cash.Proof.left1 _ _ _ _ _ q1737 (@Cash.Proof.aj ℝ q8 q1738 q1739)
     let q1741 := Cash.Proof.node (Cash.Proof.node q1687 q1699) q1718
     let q1742 := Cash.Proof.leaf ⟨4096, 0, 0⟩ q1723
     let q1743 := Cash.Proof.node q1741 q1742
     let q1744 := Cash.Proof.leaf ⟨0, 2, 0⟩ q1695
     have q1745 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q1741 q1742) (@Cash.Proof.aj ℝ q8 q1743 q1744)
     let q1746 := Cash.Proof.node q1738 q1739
     have q1747 := @Cash.Proof.aj ℝ q8 q1746 (Cash.Proof.node q1743 q1744)
     let q1749 := Cash.Proof.pre (Cash.L.Lg q1279) 1 Cash.Proof.eps
     have q1750 := @Cash.Proof.aLeaf ℝ q8 q1749 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1751 := @Cash.Proof.cLeaf ℝ q8 q1749 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1752 := @Cash.Proof.azr ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q179)
     have q1753 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q1279) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q175) q1293 q1750 (Cash.Proof.left1 _ _ _ _ _ q1751 q1752)
     have q1754 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨639872000, 0, 0⟩) (⟨639872000, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q179) rfl
     have q1755 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨639872000, 0, 0⟩) (⟨0, 1279744000, 0⟩) (@Cash.Proof.epsR ℝ q8 q1749) (@Eq.refl Bool true)
     let q1756 := Cash.Proof.leaf ⟨639872000, 0, 0⟩ q179
     let q1757 := Cash.Proof.leaf ⟨0, 1279744000, 0⟩ q1749
     have q1758 := Cash.Proof.mulL _ _ _ _ _ _ q1754 q1755 (@Cash.Proof.aj ℝ q8 q1756 q1757)
     have q1759 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1753)) q1758
     have q1760 := @Cash.Proof.aLeaf ℝ q8 q1516 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     let q1761 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q9 2500 Cash.Proof.eps)
     have q1762 := Cash.Proof.preB q9 _ _ _ 1250 1250 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
     have q1763 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1762 rfl
     have q1764 := @Cash.Proof.cLeaf ℝ q8 q1516 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q1765 := Cash.Proof.pre (Cash.L.Lg q1761) 1 Cash.Proof.eps
     let q1766 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1765
     have q1767 := Cash.Proof.left0 _ _ _ _ _ q1764 (@Cash.Proof.azl ℝ q8 q1766)
     have q1768 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q1512) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q1761) q1763 q1760 q1767
     have q1769 := @Cash.Proof.cLeaf ℝ q8 q1765 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1770 := Cash.Proof.both _ _ _ _ _ _ _ q1764 q1769 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q1771 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q1516) rfl
     have q1772 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q8 q1765) rfl
     have q1773 := Cash.Proof.mulL _ _ _ _ _ _ q1771 q1772 (@Cash.Proof.aj ℝ _ q1517 _)
     have q1774 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 1⟩) rfl) q1773 (Cash.L.negD _ _ 4 q1770 (Cash.L.packD _ _ q1768))
     have q1775 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q1517 (Cash.Proof.leaf ⟨0, 1, 1⟩ q1765)) Cash.Proof.Kind.eq q1774
     have q1776 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@Cash.Proof.epsR ℝ q8 q1516) rfl
     have q1777 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 8, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q1765) rfl
     have q1778 := Cash.Proof.mulL _ _ _ _ _ _ q1776 q1777 (@Cash.Proof.aj ℝ _ _ _)
     have q1779 := Cash.Proof.hadd _ _ _ _ _ q1759 (Cash.Proof.heqMul _ _ _ q1775 q1778) (@Cash.Proof.left0 ℝ _ q1756 q1757 _ _ _ (@Cash.Proof.right1 ℝ _ _ _ q1756 _ _ (@Cash.Proof.aj ℝ _ q1756 _) (@Cash.Proof.aj ℝ _ _ _))
       (@Cash.Proof.aj ℝ _ _ q1757))
     let q1780 := Cash.Proof.node q1756 (Cash.Proof.leaf ⟨4, 0, 0⟩ q1765)
     let q1781 := Cash.Proof.leaf ⟨0, 8, 0⟩ q1516
     let q1782 := Cash.Proof.node q1743 q1780
     have q1783 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q1743 q1780) (@Cash.Proof.aj ℝ q8 q1781 q1782)
     let q1784 := Cash.Proof.node q1781 q1782
     let q1785 := Cash.Proof.node q1757 q1744
     have q1786 := Cash.Proof.both _ _ _ _ _ _ _ q1783 (@Cash.Proof.ajs ℝ q8 q1744 q1757) (@Cash.Proof.aj ℝ q8 q1784 q1785)
     have q1787 := @Cash.Proof.aj ℝ q8 q1746 (Cash.Proof.node q1784 q1785)
     let q1789 := Cash.Proof.node q1781 q1638
     let q1790 := Cash.Proof.node q1660 q1782
     have q1791 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q1638 q1781) (@Cash.Proof.aj ℝ q8 q1660 q1782) (@Cash.Proof.aj ℝ q8 q1789 q1790)
     let q1792 := Cash.Proof.node q1657 q1757
     have q1793 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q1657 q1757) (@Cash.Proof.aj ℝ q8 q1792 q1744)
     let q1794 := Cash.Proof.node q1792 q1744
     have q1795 := Cash.Proof.left0 _ _ _ _ _ q1793 (@Cash.Proof.aj ℝ q8 q1794 q1619)
     let q1796 := Cash.Proof.node q1789 q1790
     let q1797 := Cash.Proof.node q1794 q1619
     have q1798 := Cash.Proof.both _ _ _ _ _ _ _ q1791 q1795 (@Cash.Proof.aj ℝ q8 q1796 q1797)
     have q1799 := @Cash.Proof.aLeaf ℝ q8 q12 (⟨0, 512, 0⟩) (⟨0, 8448, 0⟩) (⟨0, 8960, 0⟩) rfl
     let q1800 := Cash.Proof.leaf ⟨0, 8960, 0⟩ q12
     have q1801 := Cash.Proof.right1 _ _ _ _ _ q1799 (@Cash.Proof.aj ℝ q8 q1738 q1800)
     have q1802 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q1738 q1800) (Cash.Proof.node q1796 q1797)
     have q1804 := @Cash.Proof.cLeaf ℝ q8 q1516 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
     have q1805 := @Cash.Proof.left1 ℝ _ q1505 q1531 q1781 Cash.Proof.z q1505 q1804 (@Cash.Proof.azr ℝ q8 q1505)
     have q1806 := @Cash.Proof.cLeaf ℝ q8 q1536 (⟨163807232000, 0, 0⟩) (⟨0, 163807232000, 0⟩) rfl
     have q1807 := @Cash.Proof.both ℝ _ (Cash.Proof.node q1505 q1531) (Cash.Proof.leaf ⟨163807232000, 0, 0⟩ q1536) q1781 q1638 q1505 Cash.Proof.z q1505 q1805 q1806 (@Cash.Proof.azr ℝ q8 q1505)
     have q1808 := Cash.Proof.left0 _ _ _ _ _ q1807 (@Cash.Proof.aj ℝ q8 q1505 q1593)
     let q1809 := Cash.Proof.node q1505 q1593
     have q1810 := Cash.Proof.right0 _ _ _ _ _ q1808 (@Cash.Proof.aj ℝ q8 q1809 q1790)
     let q1811 := Cash.Proof.node q1506 q1744
     have q1812 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q1506 q1744) (@Cash.Proof.aj ℝ q8 q1792 q1811)
     let q1813 := Cash.Proof.node q1792 q1811
     have q1814 := Cash.Proof.right0 _ _ _ _ _ q1812 (@Cash.Proof.aj ℝ q8 q1813 q1619)
     let q1815 := Cash.Proof.node q1809 q1790
     let q1816 := Cash.Proof.node q1813 q1619
     have q1817 := Cash.Proof.both _ _ _ _ _ _ _ q1810 q1814 (@Cash.Proof.aj ℝ q8 q1815 q1816)
     have q1818 := @Cash.Proof.aLeaf ℝ q8 q12 (⟨0, 1024, 0⟩) (⟨0, 8960, 0⟩) (⟨0, 9984, 0⟩) rfl
     let q1819 := Cash.Proof.leaf ⟨0, 9984, 0⟩ q12
     have q1820 := Cash.Proof.left1 _ _ _ _ _ q1818 (@Cash.Proof.aj ℝ q8 q1587 q1819)
     let q1821 := Cash.Proof.node q1738 q1589
     let q1822 := Cash.Proof.node q1587 q1819
     have q1823 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q1589 q1738) q1820 (@Cash.Proof.aj ℝ q8 q1821 q1822)
     have q1824 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q1821 q1822) (Cash.Proof.node q1815 q1816)
     let q1827 := Cash.Proof.node (Cash.Proof.node q183 q648) (Cash.Proof.leaf ⟨0, 1, 0⟩ q1647)
     have q1828 := @Cash.Proof.cLeaf ℝ q8 q182 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q1829 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q182) (Cash.Proof.leaf ⟨0, 1, 0⟩ q586) q183 q648 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1828 q642 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q1830 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q1647)
     have q1831 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q176) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q582) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q1275) q1299
       (@Cash.Proof.aj ℝ q8 q183 q648) (Cash.Proof.left0 _ _ _ _ _ q1829 q1830)
     have q1832 := @Cash.L.weaken ℝ _ q1275 1 3 rfl (Cash.L.refute _ _ q1301)
     have q1833 := @Cash.Proof.cLeaf ℝ q8 q1647 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q1834 := @Cash.Proof.cLeaf ℝ q8 q182 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1835 := @Cash.Proof.both ℝ _ q183 q648 (Cash.Proof.leaf ⟨0, 1, 0⟩ q182) (Cash.Proof.leaf ⟨0, 1, 0⟩ q586) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1834 q852 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q1836 := Cash.Proof.both _ _ _ _ _ _ _ q1835 q1833 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q1838 := fun (q1826 : Cash.L.D q1827 3) => Cash.L.orClash _ _ _ _ q1831 q1832 (Cash.L.negD _ _ _ q1836 q1826)
     have q1839 := @Cash.L.unpackD ℝ q8 q1827 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1838)
     have q1840 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 319936000, 0⟩) (⟨319936000, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q1647) rfl
     have q1841 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 319936000, 0⟩) (⟨0, 319936000, 0⟩) (@Cash.Proof.epsR ℝ q8 q182) rfl
     have q1842 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 319936000, 0⟩) (⟨0, 319936000, 0⟩) (@Cash.Proof.epsR ℝ q8 q586) rfl
     let q1843 := Cash.Proof.leaf ⟨0, 319936000, 0⟩ q182
     let q1844 := Cash.Proof.leaf ⟨0, 319936000, 0⟩ q586
     have q1845 := Cash.Proof.mulL _ _ _ _ _ _ q1841 q1842 (@Cash.Proof.aj ℝ q8 q1843 q1844)
     let q1846 := Cash.Proof.leaf ⟨319936000, 0, 0⟩ q1647
     have q1847 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q1843 q1844) q1846
     have q1848 := Cash.Proof.heqMul _ _ _ q1839 (Cash.Proof.mulL _ _ _ _ _ _ q1845 q1840 q1847)
     let q1852 := Cash.Proof.leaf ⟨0, 1, 0⟩ q433
     let q1855 := Cash.Proof.node (Cash.Proof.node q648 q1064) (Cash.Proof.leaf ⟨0, 1, 0⟩ q1749)
     have q1856 := @Cash.Proof.cLeaf ℝ q8 q1063 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q1857 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q586) (Cash.Proof.leaf ⟨0, 1, 0⟩ q1063) q648 q1064 Cash.Proof.z Cash.Proof.z Cash.Proof.z q642 q1856 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q1858 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q1749)
     have q1859 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q1057) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q582) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q1279) q1289
       (@Cash.Proof.ajs ℝ q8 q1064 q648) (Cash.Proof.left0 _ _ _ _ _ q1857 q1858)
     have q1860 := @Cash.L.weaken ℝ _ q1279 1 3 rfl (Cash.L.refute _ _ q1291)
     have q1861 := @Cash.Proof.cLeaf ℝ q8 q1749 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q1862 := @Cash.Proof.cLeaf ℝ q8 q1063 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1863 := @Cash.Proof.both ℝ _ q648 q1064 (Cash.Proof.leaf ⟨0, 1, 0⟩ q586) (Cash.Proof.leaf ⟨0, 1, 0⟩ q1063) Cash.Proof.z Cash.Proof.z Cash.Proof.z q852 q1862 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q1864 := Cash.Proof.both _ _ _ _ _ _ _ q1863 q1861 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q1866 := fun (q1854 : Cash.L.D q1855 3) => Cash.L.orClash _ _ _ _ q1859 q1860 (Cash.L.negD _ _ _ q1864 q1854)
     have q1867 := @Cash.L.unpackD ℝ q8 q1855 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1866)
     have q1868 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1279744000, 0⟩) (⟨1279744000, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q1749) rfl
     have q1869 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1279744000, 0⟩) (⟨0, 1279744000, 0⟩) (@Cash.Proof.epsR ℝ q8 q586) rfl
     have q1870 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1279744000, 0⟩) (⟨0, 1279744000, 0⟩) (@Cash.Proof.epsR ℝ q8 q1063) rfl
     let q1871 := Cash.Proof.leaf ⟨0, 1279744000, 0⟩ q586
     let q1872 := Cash.Proof.leaf ⟨0, 1279744000, 0⟩ q1063
     have q1873 := Cash.Proof.mulL _ _ _ _ _ _ q1869 q1870 (@Cash.Proof.aj ℝ q8 q1871 q1872)
     let q1874 := Cash.Proof.leaf ⟨1279744000, 0, 0⟩ q1749
     have q1875 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q1871 q1872) q1874
     have q1876 := Cash.Proof.heqMul _ _ _ q1867 (Cash.Proof.mulL _ _ _ _ _ _ q1873 q1868 q1875)
     let q1878 := Cash.Proof.leaf ⟨0, 1, 0⟩ q1698
     let q1879 := Cash.Proof.node q72 q1878
     have q1880 := Cash.Proof.left0 _ _ _ _ _ q65 (@Cash.Proof.azl ℝ q8 q1699)
     have q1889 := Cash.Proof.preB q9 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
     have q1890 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1889 rfl
     have q1895 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q8 q9)
     have q1896 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1895 q443) q447
     have q1897 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1896 q451) (@Cash.Proof.normAtom ℝ q8 q9) q455
     have q1898 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1897 q459) (@Cash.Proof.normAtom ℝ q8 q9) q463
     have q1899 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1898 q133) (@Cash.Proof.normAtom ℝ q8 q9) q469
     have q1900 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1899 q473) q330
     have q1901 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1900 q479) q483
     have q1902 := Cash.Proof.powSucc _ _ _ _ _ q1901 (@Cash.Proof.normAtom ℝ q8 q9) q395
     have q1903 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1902 q1514) q1763
     have q1904 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1903 q1890) q1694
     have q1905 := @Cash.Proof.cLeaf ℝ q8 q1691 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1906 := @Cash.Proof.normNeg ℝ _ (q9 ^ 10000 :) q1692 (Cash.Proof.leaf ⟨0, 1, 0⟩ q1691) q1904 q1905
     have q1907 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q6) q1906 (@Cash.Proof.ajs ℝ _ _ _)
     have q1908 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q1907 (And.left (And.right (And.right q43)))
     have q1909 := @Cash.Proof.cLeaf ℝ q8 q1691 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q1910 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q1691) (Cash.Proof.leaf ⟨1, 0, 0⟩ q30) q1692 (Cash.Proof.leaf ⟨0, 1, 0⟩ q30) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1909 q51 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     let q1915 := Cash.Proof.node q1872 q1852
     have q1916 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q1852 q1872) (@Cash.Proof.aj ℝ q8 q1915 q13)
     let q1917 := Cash.Proof.node q1915 q13
     have q1918 := Cash.Proof.right1 _ _ _ _ _ q1916 (@Cash.Proof.aj ℝ q8 q72 q1917)
     let q1919 := Cash.Proof.node q72 q1917
     have q1920 := Cash.Proof.right1 _ _ _ _ _ q1918 (@Cash.Proof.aj ℝ q8 q1871 q1919)
     have q1921 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q1871 q1919) (Cash.Proof.node q1878 q1874)
     have q1923 := @Cash.Proof.aLeaf ℝ q8 q586 (⟨0, 319936000, 0⟩) (⟨0, 1279744000, 0⟩) (⟨0, 1599680000, 0⟩) rfl
     let q1924 := Cash.Proof.leaf ⟨0, 1599680000, 0⟩ q586
     have q1925 := Cash.Proof.left1 _ _ _ _ _ q1923 (@Cash.Proof.aj ℝ q8 q1843 q1924)
     let q1926 := Cash.Proof.node q1843 q1924
     have q1927 := Cash.Proof.right0 _ _ _ _ _ q1925 (@Cash.Proof.aj ℝ q8 q1926 q1919)
     let q1928 := Cash.Proof.node q1846 q1874
     have q1929 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q1846 q1874) (@Cash.Proof.aj ℝ q8 q1878 q1928)
     have q1930 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q1926 q1919) (Cash.Proof.node q1878 q1928)
     let q1932 := Cash.Proof.pre (Cash.L.Lg q419) 1 Cash.Proof.eps
     have q1933 := @Cash.Proof.aLeaf ℝ q8 q1932 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1934 := @Cash.Proof.cLeaf ℝ q8 q1932 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1935 := @Cash.Proof.left1 ℝ _ q1486 (Cash.Proof.leaf ⟨0, 2, 0⟩ q1932) (Cash.Proof.leaf ⟨2, 0, 0⟩ q1932) Cash.Proof.z q1486 q1934 (@Cash.Proof.azr ℝ q8 q1486)
     have q1936 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q419) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q417) q451 q1933 q1935
     have q1937 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1024, 0, 0⟩) (⟨1024, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q1485) rfl
     have q1938 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1024, 0, 0⟩) (⟨0, 2048, 0⟩) (@Cash.Proof.epsR ℝ q8 q1932) (@Eq.refl Bool true)
     let q1939 := Cash.Proof.leaf ⟨1024, 0, 0⟩ q1485
     let q1940 := Cash.Proof.leaf ⟨0, 2048, 0⟩ q1932
     have q1941 := Cash.Proof.mulL _ _ _ _ _ _ q1937 q1938 (@Cash.Proof.aj ℝ q8 q1939 q1940)
     have q1942 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1936)) q1941
     have q1943 := @Cash.Proof.aLeaf ℝ q8 q1765 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1944 := @Cash.Proof.cLeaf ℝ q8 q1765 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1945 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q1695)
     have q1946 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q1761) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q1690) q1890 q1943 (Cash.Proof.left0 _ _ _ _ _ q1944 q1945)
     have q1947 := @Cash.Proof.cLeaf ℝ q8 q1695 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1948 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q1765) (Cash.Proof.leaf ⟨1, 0, 0⟩ q1695) (Cash.Proof.leaf ⟨2, 0, 0⟩ q1765) (Cash.Proof.leaf ⟨0, 1, 0⟩ q1695) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1944 q1947
       (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q1949 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q1765) rfl
     have q1950 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q8 q1695) (@Eq.refl Bool true)
     let q1951 := Cash.Proof.leaf ⟨0, 1, 1⟩ q1695
     have q1952 := Cash.Proof.mulL _ _ _ _ _ _ q1949 q1950 (@Cash.Proof.aj ℝ q8 q1766 q1951)
     have q1953 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 1⟩) rfl) q1952 (Cash.L.negD _ _ 4 q1948 (Cash.L.packD _ _ q1946))
     have q1954 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q1766 q1951) Cash.Proof.Kind.eq q1953
     have q1955 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q8 q1765) rfl
     have q1956 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 4, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q1695) rfl
     let q1957 := Cash.Proof.leaf ⟨0, 4, 0⟩ q1765
     let q1958 := Cash.Proof.leaf ⟨2, 0, 0⟩ q1695
     have q1959 := Cash.Proof.mulL _ _ _ _ _ _ q1955 q1956 (@Cash.Proof.aj ℝ q8 q1957 q1958)
     have q1962 := fun (q1960 : Cash.L.D q1219 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q1171) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q1178) q1210 q1214 _ _ 5 2 (@Cash.L.topD ℝ q8 q1171)
       (Cash.L.refute _ _ q1191) q1209 (@Cash.L.negD ℝ _ q1219 _ 1 q1217 q1960) rfl
     have q1963 := Cash.L.negD _ _ _ q1217 (Cash.L.refute _ _ q1962)
     have q1964 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q1211) q1213) Cash.Proof.Kind.ge q1963
     have q1965 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨9998, 0, 0⟩) (⟨0, 9998, 0⟩) (@Cash.Proof.epsR ℝ q8 q1211) rfl
     have q1966 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨9998, 0, 0⟩) (⟨9998, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q1172) rfl
     have q1967 := Cash.Proof.mulL _ _ _ _ _ _ q1965 q1966 (@Cash.Proof.aj ℝ _ _ _)
     have q1968 := Cash.Proof.hmul _ _ _ _ _ q1964 (@Cash.Proof.hpos ℝ q8 (⟨9998, 0, 0⟩) rfl) q1967
     have q1969 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (Cash.Proof.heqMul _ _ _ q1954 q1959) q1968 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ q1957 q1958 _ _ _ (@Cash.Proof.aj ℝ _ q1958 _) (@Cash.Proof.aj ℝ _ q1957 _))
       (@Cash.Proof.aj ℝ _ _ _))
     let q1970 := Cash.Proof.leaf ⟨9998, 0, 0⟩ q1172
     let q1971 := Cash.Proof.node q1958 q1970
     let q1972 := Cash.Proof.node q1939 q1971
     have q1973 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q1939 q1971) (@Cash.Proof.aj ℝ q8 q1972 q1940)
     let q1974 := Cash.Proof.node q1972 q1940
     have q1975 := Cash.Proof.right1 _ _ _ _ _ q1973 (@Cash.Proof.aj ℝ q8 q1957 q1974)
     let q1976 := Cash.Proof.leaf ⟨0, 9998, 0⟩ q1211
     have q1977 := @Cash.Proof.aj ℝ q8 q1976 (Cash.Proof.node q1957 q1974)
     have q1978 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q1942 q1969 (Cash.Proof.right1 _ _ _ _ _ q1975 q1977)
     let q1979 := Cash.Proof.node q13 q1976
     have q1980 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q13 q1976) (@Cash.Proof.aj ℝ q8 q1915 q1979)
     let q1981 := Cash.Proof.node q1915 q1979
     have q1982 := Cash.Proof.left1 _ _ _ _ _ q1980 (@Cash.Proof.aj ℝ q8 q72 q1981)
     let q1983 := Cash.Proof.node q72 q1981
     have q1984 := Cash.Proof.left1 _ _ _ _ _ q1982 (@Cash.Proof.aj ℝ q8 q1926 q1983)
     let q1985 := Cash.Proof.node q1928 q1972
     have q1986 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q1928 q1972) (@Cash.Proof.aj ℝ q8 q1985 q1940)
     let q1987 := Cash.Proof.node q1878 q1957
     let q1988 := Cash.Proof.node q1985 q1940
     have q1989 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q1878 q1957) q1986 (@Cash.Proof.aj ℝ q8 q1987 q1988)
     have q1990 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q1926 q1983) (Cash.Proof.node q1987 q1988)
     have q1992 := @Cash.Proof.aLeaf ℝ q8 q875 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1993 := @Cash.Proof.cLeaf ℝ q8 q875 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1994 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q875) q789 (Cash.Proof.leaf ⟨2, 0, 0⟩ q875) Cash.Proof.z q789 q1993 (@Cash.Proof.azl ℝ q8 q789)
     have q1995 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q801) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q787) q845 q1992 q1994
     have q1996 := Cash.Proof.both _ _ _ _ _ _ _ q1993 q851 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q1997 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q875) rfl
     have q1998 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q8 q788) rfl
     have q1999 := Cash.Proof.mulL _ _ _ _ _ _ q1997 q1998 (@Cash.Proof.aj ℝ _ q879 _)
     have q2000 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 1⟩) rfl) q1999 (Cash.L.negD _ _ 4 q1996 (Cash.L.packD _ _ q1995))
     have q2001 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q879 (Cash.Proof.leaf ⟨0, 1, 1⟩ q788)) Cash.Proof.Kind.eq q2000
     have q2002 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 10237952000, 0⟩) (⟨0, 10237952000, 0⟩) (@Cash.Proof.epsR ℝ q8 q875) rfl
     have q2003 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 10237952000, 0⟩) (⟨5118976000, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q788) rfl
     have q2004 := Cash.Proof.mulL _ _ _ _ _ _ q2002 q2003 (@Cash.Proof.aj ℝ _ _ _)
     have q2005 := @Cash.Proof.aLeaf ℝ q8 q1484 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q2006 := @Cash.Proof.cLeaf ℝ q8 q1484 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q2007 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q1484) q1600 (Cash.Proof.leaf ⟨2, 0, 0⟩ q1484) Cash.Proof.z q1600 q2006 (@Cash.Proof.azl ℝ q8 q1600)
     have q2008 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q415) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q413) q459 q2005 q2007
     have q2009 := Cash.Proof.both _ _ _ _ _ _ _ q2006 q1609 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q2010 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q1484) rfl
     have q2011 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q8 q1599) rfl
     have q2012 := Cash.Proof.mulL _ _ _ _ _ _ q2010 q2011 (@Cash.Proof.aj ℝ _ q1489 _)
     have q2013 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 1⟩) rfl) q2012 (Cash.L.negD _ _ 4 q2009 (Cash.L.packD _ _ q2008))
     have q2014 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q1489 (Cash.Proof.leaf ⟨0, 1, 1⟩ q1599)) Cash.Proof.Kind.eq q2013
     have q2015 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1024, 0⟩) (⟨0, 1024, 0⟩) (@Cash.Proof.epsR ℝ q8 q1484) rfl
     have q2016 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1024, 0⟩) (⟨512, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q1599) rfl
     have q2017 := Cash.Proof.mulL _ _ _ _ _ _ q2015 q2016 (@Cash.Proof.aj ℝ _ _ _)
     have q2018 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q2001 q2004) (Cash.Proof.heqMul _ _ _ q2014 q2017) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
       (@Cash.Proof.aj ℝ _ _ _))
     have q2019 := @Cash.Proof.aLeaf ℝ q8 q1723 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q2020 := @Cash.Proof.cLeaf ℝ q8 q1723 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q2021 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q1932)
     have q2022 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q421) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q419) q447 q2019 (Cash.Proof.left0 _ _ _ _ _ q2020 q2021)
     have q2023 := @Cash.Proof.cLeaf ℝ q8 q1932 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q2024 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q1723) (Cash.Proof.leaf ⟨1, 0, 0⟩ q1932) (Cash.Proof.leaf ⟨2, 0, 0⟩ q1723) (Cash.Proof.leaf ⟨0, 1, 0⟩ q1932) Cash.Proof.z Cash.Proof.z Cash.Proof.z q2020 q2023
       (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q2025 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q1723) rfl
     have q2026 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q8 q1932) rfl
     let q2027 := Cash.Proof.leaf ⟨0, 1, 1⟩ q1932
     have q2028 := Cash.Proof.mulL _ _ _ _ _ _ q2025 q2026 (@Cash.Proof.aj ℝ q8 q1724 q2027)
     have q2029 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 1⟩) rfl) q2028 (Cash.L.negD _ _ 4 q2024 (Cash.L.packD _ _ q2022))
     have q2030 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q1724 q2027) Cash.Proof.Kind.eq q2029
     have q2031 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4096, 0⟩) (⟨0, 4096, 0⟩) (@Cash.Proof.epsR ℝ q8 q1723) rfl
     have q2032 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 4096, 0⟩) (⟨2048, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q1932) rfl
     let q2033 := Cash.Proof.leaf ⟨0, 4096, 0⟩ q1723
     have q2034 := @Cash.Proof.aj ℝ q8 q2033 (Cash.Proof.leaf ⟨2048, 0, 0⟩ q1932)
     have q2035 := Cash.Proof.heqMul _ _ _ q2030 (Cash.Proof.mulL _ _ _ _ _ _ q2031 q2032 q2034)
     have q2036 := @Cash.Proof.aLeaf ℝ q8 q334 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q2037 := @Cash.Proof.cLeaf ℝ q8 q334 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q2038 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q773)
     have q2039 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q328) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q405) q479 q2036 (Cash.Proof.left0 _ _ _ _ _ q2037 q2038)
     have q2040 := @Cash.Proof.cLeaf ℝ q8 q773 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q2041 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q334) (Cash.Proof.leaf ⟨1, 0, 0⟩ q773) (Cash.Proof.leaf ⟨2, 0, 0⟩ q334) (Cash.Proof.leaf ⟨0, 1, 0⟩ q773) Cash.Proof.z Cash.Proof.z Cash.Proof.z q2037 q2040
       (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q2042 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q334) rfl
     have q2043 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q8 q773) rfl
     let q2044 := Cash.Proof.leaf ⟨0, 1, 1⟩ q773
     have q2045 := Cash.Proof.mulL _ _ _ _ _ _ q2042 q2043 (@Cash.Proof.aj ℝ q8 q335 q2044)
     have q2046 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 1⟩) rfl) q2045 (Cash.L.negD _ _ 4 q2041 (Cash.L.packD _ _ q2039))
     have q2047 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q335 q2044) Cash.Proof.Kind.eq q2046
     have q2048 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 64, 0⟩) (⟨0, 64, 0⟩) (@Cash.Proof.epsR ℝ q8 q334) rfl
     have q2049 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 64, 0⟩) (⟨32, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q773) rfl
     let q2050 := Cash.Proof.leaf ⟨0, 64, 0⟩ q334
     let q2051 := Cash.Proof.leaf ⟨32, 0, 0⟩ q773
     have q2052 := Cash.Proof.mulL _ _ _ _ _ _ q2048 q2049 (@Cash.Proof.aj ℝ q8 q2050 q2051)
     have q2053 := @Cash.Proof.aLeaf ℝ q8 q215 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q2054 := @Cash.Proof.cLeaf ℝ q8 q215 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q2055 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q215) q678 (Cash.Proof.leaf ⟨2, 0, 0⟩ q215) Cash.Proof.z q678 q2054 (@Cash.Proof.azl ℝ q8 q678)
     have q2056 := Cash.L.sqLinked _ _ _ _ _ _ q218 (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q241) q263 q2053 q2055
     have q2057 := @Cash.Proof.cLeaf ℝ q8 q676 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q2058 := Cash.Proof.both _ _ _ _ _ _ _ q2054 q2057 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q2059 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q215) rfl
     have q2060 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q8 q676) rfl
     have q2061 := Cash.Proof.mulL _ _ _ _ _ _ q2059 q2060 (@Cash.Proof.aj ℝ _ q222 _)
     have q2062 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 1⟩) rfl) q2061 (Cash.L.negD _ _ 4 q2058 (Cash.L.packD _ _ q2056))
     have q2063 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q222 (Cash.Proof.leaf ⟨0, 1, 1⟩ q676)) Cash.Proof.Kind.eq q2062
     have q2064 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 5118976, 0⟩) (⟨0, 5118976, 0⟩) (@Cash.Proof.epsR ℝ q8 q215) rfl
     have q2065 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 5118976, 0⟩) (⟨2559488, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q676) rfl
     have q2066 := Cash.Proof.mulL _ _ _ _ _ _ q2064 q2065 (@Cash.Proof.aj ℝ _ _ _)
     have q2067 := @Cash.Proof.aLeaf ℝ q8 q1650 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q2068 := @Cash.Proof.cLeaf ℝ q8 q1650 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q2069 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q533)
     have q2070 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q1273) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q529) q1307 q2067 (Cash.Proof.left0 _ _ _ _ _ q2068 q2069)
     have q2071 := @Cash.Proof.cLeaf ℝ q8 q533 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q2072 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q1650) (Cash.Proof.leaf ⟨1, 0, 0⟩ q533) (Cash.Proof.leaf ⟨2, 0, 0⟩ q1650) (Cash.Proof.leaf ⟨0, 1, 0⟩ q533) Cash.Proof.z Cash.Proof.z Cash.Proof.z q2068 q2071
       (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q2073 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q1650) rfl
     have q2074 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q8 q533) rfl
     let q2075 := Cash.Proof.leaf ⟨0, 1, 1⟩ q533
     have q2076 := Cash.Proof.mulL _ _ _ _ _ _ q2073 q2074 (@Cash.Proof.aj ℝ q8 q1651 q2075)
     have q2077 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 1⟩) rfl) q2076 (Cash.L.negD _ _ 4 q2072 (Cash.L.packD _ _ q2070))
     have q2078 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q1651 q2075) Cash.Proof.Kind.eq q2077
     have q2079 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 159968000, 0⟩) (⟨0, 159968000, 0⟩) (@Cash.Proof.epsR ℝ q8 q1650) rfl
     have q2080 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 159968000, 0⟩) (⟨79984000, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q533) rfl
     let q2081 := Cash.Proof.leaf ⟨0, 159968000, 0⟩ q1650
     let q2082 := Cash.Proof.leaf ⟨79984000, 0, 0⟩ q533
     have q2083 := Cash.Proof.mulL _ _ _ _ _ _ q2079 q2080 (@Cash.Proof.aj ℝ q8 q2081 q2082)
     have q2084 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q2063 q2066) (Cash.Proof.heqMul _ _ _ q2078 q2083) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ q2081 q2082 _ _ _ (@Cash.Proof.aj ℝ _ _ q2082)
       (@Cash.Proof.aj ℝ _ q2081 _)) (@Cash.Proof.aj ℝ _ _ _))
     have q2085 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ q2047 q2052) q2084 (@Cash.Proof.both ℝ _ q2050 q2051 _ _ _ _ _ (@Cash.Proof.aj ℝ _ q2050 _) (@Cash.Proof.right1 ℝ _ q2081 _ q2051 _ _
       (@Cash.Proof.aj ℝ _ q2051 _) (@Cash.Proof.aj ℝ _ q2081 _)) (@Cash.Proof.aj ℝ _ _ _))
     have q2086 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q2035 q2085 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ q2033 _ q2081 _ _ _ _ (@Cash.Proof.ajs ℝ _ q2033 q2081) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
       (@Cash.Proof.aj ℝ _ _ _))
     have q2087 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q2018 q2086 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ q2050 _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ q2050 _))
       (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
     let q2088 := Cash.Proof.leaf ⟨0, 10237952000, 0⟩ q875
     let q2089 := Cash.Proof.leaf ⟨0, 5118976, 0⟩ q215
     let q2090 := Cash.Proof.node q2089 q1976
     have q2091 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q1976 q2089) (@Cash.Proof.aj ℝ q8 q13 q2090)
     let q2092 := Cash.Proof.node q13 q2090
     have q2093 := Cash.Proof.left1 _ _ _ _ _ q2091 (@Cash.Proof.aj ℝ q8 q1915 q2092)
     let q2094 := Cash.Proof.node q72 q2088
     let q2095 := Cash.Proof.node q1915 q2092
     have q2096 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q72 q2088) q2093 (@Cash.Proof.aj ℝ q8 q2094 q2095)
     let q2097 := Cash.Proof.node q1843 q2050
     have q2098 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q1843 q2050) (@Cash.Proof.aj ℝ q8 q2097 q1924)
     have q2099 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q2097 q1924) (Cash.Proof.node q2094 q2095)
     let q2100 := Cash.Proof.node q1878 q2033
     have q2101 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q1878 q2033) (@Cash.Proof.aj ℝ q8 q2100 q1957)
     let q2102 := Cash.Proof.node q2100 q1957
     have q2103 := Cash.Proof.right1 _ _ _ _ _ q2101 (@Cash.Proof.aj ℝ q8 q2081 q2102)
     have q2104 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 1024, 0⟩ q1484) (Cash.Proof.node q2081 q2102)
     have q2105 := @Cash.Proof.cLeaf ℝ q8 q1932 (⟨0, 2048, 0⟩) (⟨2048, 0, 0⟩) rfl
     let q2106 := Cash.Proof.node q2051 (Cash.Proof.node (Cash.Proof.leaf ⟨2559488, 0, 0⟩ q676) q2082)
     have q2107 := Cash.Proof.right0 _ _ _ _ _ q2105 (@Cash.Proof.azl ℝ q8 q2106)
     let q2108 := Cash.Proof.leaf ⟨5118976000, 0, 0⟩ q788
     let q2109 := Cash.Proof.node q2108 (Cash.Proof.leaf ⟨512, 0, 0⟩ q1599)
     have q2110 := Cash.Proof.right1 _ _ _ _ _ q2107 (@Cash.Proof.aj ℝ q8 q2109 q2106)
     have q2111 := @Cash.Proof.aj ℝ q8 q1985 (Cash.Proof.node q2109 q2106)
     have q2112 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q2103 q2104) (Cash.Proof.left1 _ _ _ _ _ q2110 q2111) (@Cash.Proof.aj ℝ _ _ _)
     have q2113 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q2098 q2096 q2099) q2112 (@Cash.Proof.aj ℝ _ _ _)
     let q2115 := Cash.Proof.node q1565 q2050
     have q2116 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q1565 q2050) (@Cash.Proof.aj ℝ q8 q2115 q1530)
     let q2117 := Cash.Proof.node q2115 q1530
     have q2118 := Cash.Proof.right1 _ _ _ _ _ q2116 (@Cash.Proof.aj ℝ q8 q1843 q2117)
     let q2119 := Cash.Proof.node q1843 q2117
     have q2120 := Cash.Proof.right0 _ _ _ _ _ q2118 (@Cash.Proof.aj ℝ q8 q2119 q1924)
     have q2121 := @Cash.Proof.aj ℝ q8 q1738 (Cash.Proof.node q2119 q1924)
     let q2122 := Cash.Proof.node q1582 q72
     let q2123 := Cash.Proof.node q2088 q1586
     have q2124 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q1582 q72) (@Cash.Proof.ajs ℝ q8 q1586 q2088) (@Cash.Proof.aj ℝ q8 q2122 q2123)
     have q2125 := @Cash.Proof.aLeaf ℝ q8 q12 (⟨0, 9984, 0⟩) (⟨1, 0, 0⟩) (⟨0, 9983, 0⟩) rfl
     let q2126 := Cash.Proof.leaf ⟨0, 9983, 0⟩ q12
     have q2127 := Cash.Proof.right0 _ _ _ _ _ q2125 (@Cash.Proof.aj ℝ q8 q2126 q2090)
     let q2128 := Cash.Proof.node q2126 q2090
     have q2129 := Cash.Proof.right1 _ _ _ _ _ q2127 (@Cash.Proof.aj ℝ q8 q1915 q2128)
     have q2130 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q2122 q2123) (Cash.Proof.node q1915 q2128)
     have q2131 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q2120 q2121) (Cash.Proof.both _ _ _ _ _ _ _ q2124 q2129 q2130) (@Cash.Proof.aj ℝ _ _ _)
     have q2132 := @Cash.Proof.cLeaf ℝ q8 q1650 (⟨159968000, 0, 0⟩) (⟨0, 159968000, 0⟩) rfl
     have q2133 := @Cash.Proof.left1 ℝ _ q1641 q1656 q2081 Cash.Proof.z q1641 q2132 (@Cash.Proof.azr ℝ q8 q1641)
     have q2134 := @Cash.Proof.cLeaf ℝ q8 q1723 (⟨4096, 0, 0⟩) (⟨0, 4096, 0⟩) rfl
     have q2135 := @Cash.Proof.cLeaf ℝ q8 q1698 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q2136 := @Cash.Proof.left1 ℝ _ q1687 q1699 q1878 Cash.Proof.z q1687 q2135 (@Cash.Proof.azr ℝ q8 q1687)
     let q2137 := Cash.Proof.node q1687 q1718
     have q2138 := @Cash.Proof.left0 ℝ _ (Cash.Proof.node q1687 q1699) q1718 q1878 q1687 q2137 q2136 (@Cash.Proof.aj ℝ q8 q1687 q1718)
     have q2139 := Cash.Proof.both _ _ _ _ _ _ _ q2138 q2134 (@Cash.Proof.azr ℝ q8 q2137)
     have q2140 := @Cash.Proof.cLeaf ℝ q8 q1765 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
     have q2141 := @Cash.Proof.left1 ℝ _ q1756 (Cash.Proof.leaf ⟨4, 0, 0⟩ q1765) q1957 Cash.Proof.z q1756 q2140 (@Cash.Proof.azr ℝ q8 q1756)
     have q2142 := Cash.Proof.both _ _ _ _ _ _ _ q2139 q2141 (@Cash.Proof.aj ℝ q8 q2137 q1756)
     let q2143 := Cash.Proof.node q2137 q1756
     have q2144 := Cash.Proof.both _ _ _ _ _ _ _ q2133 q2142 (@Cash.Proof.aj ℝ q8 q1641 q2143)
     have q2145 := @Cash.Proof.cLeaf ℝ q8 q1484 (⟨1024, 0, 0⟩) (⟨0, 1024, 0⟩) rfl
     have q2146 := @Cash.Proof.left0 ℝ _ q1505 q1593 (Cash.Proof.leaf ⟨0, 1024, 0⟩ q1484) Cash.Proof.z q1593 q2145 (@Cash.Proof.azl ℝ q8 q1593)
     have q2147 := @Cash.Proof.aj ℝ q8 q1593 (Cash.Proof.node q1641 q2143)
     have q2148 := @Cash.Proof.cLeaf ℝ q8 q1647 (⟨0, 319936000, 0⟩) (⟨319936000, 0, 0⟩) rfl
     have q2149 := @Cash.Proof.cLeaf ℝ q8 q1749 (⟨0, 1279744000, 0⟩) (⟨1279744000, 0, 0⟩) rfl
     have q2150 := @Cash.Proof.both ℝ _ q1657 q1757 q1846 q1874 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2148 q2149 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q2151 := @Cash.Proof.cLeaf ℝ q8 q1485 (⟨0, 1024, 0⟩) (⟨1024, 0, 0⟩) rfl
     have q2152 := @Cash.Proof.right0 ℝ _ q1958 q1970 q1744 Cash.Proof.z q1970 q1697 (@Cash.Proof.azl ℝ q8 q1970)
     have q2153 := @Cash.Proof.both ℝ _ q1506 q1744 q1939 q1971 Cash.Proof.z q1970 q1970 q2151 q2152 (@Cash.Proof.azl ℝ q8 q1970)
     have q2154 := @Cash.Proof.both ℝ _ q1792 q1811 q1928 q1972 Cash.Proof.z q1970 q1970 q2150 q2153 (@Cash.Proof.azl ℝ q8 q1970)
     have q2155 := @Cash.Proof.cLeaf ℝ q8 q1599 (⟨0, 512, 0⟩) (⟨512, 0, 0⟩) rfl
     have q2156 := @Cash.Proof.right1 ℝ _ q2108 (Cash.Proof.leaf ⟨512, 0, 0⟩ q1599) q1619 Cash.Proof.z q2108 q2155 (@Cash.Proof.azr ℝ q8 q2108)
     have q2157 := Cash.Proof.right0 _ _ _ _ _ q2156 (@Cash.Proof.aj ℝ q8 q2108 q2106)
     have q2158 := @Cash.Proof.aj ℝ q8 q1970 (Cash.Proof.node q2108 q2106)
     have q2159 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q2146 q2144 q2147) (Cash.Proof.both _ _ _ _ _ _ _ q2154 q2157 q2158) (@Cash.Proof.aj ℝ _ _ _)
     have q2160 := Cash.Proof.both _ _ _ _ _ _ _ q2131 q2159 (@Cash.Proof.aj ℝ _ _ _)
     have q2162 := @Cash.Proof.cLeaf ℝ q8 q137 (⟨256, 0, 0⟩) (⟨0, 256, 0⟩) rfl
     have q2163 := @Cash.Proof.cLeaf ℝ q8 q157 (⟨159968, 0, 0⟩) (⟨0, 159968, 0⟩) rfl
     have q2164 := @Cash.Proof.both ℝ _ q143 q163 q1684 q1717 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2162 q2163 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q2165 := @Cash.Proof.cLeaf ℝ q8 q182 (⟨319936000, 0, 0⟩) (⟨0, 319936000, 0⟩) rfl
     have q2166 := @Cash.Proof.cLeaf ℝ q8 q311 (⟨39992, 0, 0⟩) (⟨0, 39992, 0⟩) rfl
     have q2167 := @Cash.Proof.cLeaf ℝ q8 q334 (⟨64, 0, 0⟩) (⟨0, 64, 0⟩) rfl
     have q2168 := @Cash.Proof.both ℝ _ q317 q340 q1565 q2050 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2166 q2167 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q2169 := @Cash.Proof.cLeaf ℝ q8 q388 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
     have q2170 := @Cash.Proof.both ℝ _ q746 q497 q2115 q1530 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2168 q2169 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q2171 := @Cash.Proof.both ℝ _ q188 (Cash.Proof.node q746 q497) q1843 q2117 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2165 q2170 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q2172 := @Cash.Proof.cLeaf ℝ q8 q586 (⟨1599680000, 0, 0⟩) (⟨0, 1599680000, 0⟩) rfl
     have q2173 := Cash.Proof.both _ _ _ _ _ _ _ q2171 q2172 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q2174 := @Cash.Proof.both ℝ _ (Cash.Proof.node q143 q163) (Cash.Proof.node (Cash.Proof.node q188 (Cash.Proof.node q746 q497)) q1435) q1738 (Cash.Proof.node q2119 q1924) Cash.Proof.z Cash.Proof.z Cash.Proof.z q2164 q2173
       (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q2175 := @Cash.Proof.cLeaf ℝ q8 q786 (⟨5118976000, 0, 0⟩) (⟨0, 5118976000, 0⟩) rfl
     have q2176 := Cash.Proof.both _ _ _ _ _ _ _ q2175 q65 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q2177 := @Cash.Proof.cLeaf ℝ q8 q875 (⟨10237952000, 0, 0⟩) (⟨0, 10237952000, 0⟩) rfl
     have q2178 := @Cash.Proof.cLeaf ℝ q8 q934 (⟨327614464000, 0, 0⟩) (⟨0, 327614464000, 0⟩) rfl
     have q2179 := Cash.Proof.both _ _ _ _ _ _ _ q2177 q2178 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q2180 := @Cash.Proof.both ℝ _ q1443 q1447 q2122 q2123 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2176 q2179 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q2181 := @Cash.Proof.cLeaf ℝ q8 q1063 (⟨1279744000, 0, 0⟩) (⟨0, 1279744000, 0⟩) rfl
     have q2182 := @Cash.Proof.both ℝ _ q1069 q438 q1872 q1852 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2181 q436 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q2183 := @Cash.Proof.aLeaf ℝ q8 q12 (⟨9982, 0, 0⟩) (⟨0, 9983, 0⟩) (⟨0, 1, 0⟩) rfl
     have q2184 := @Cash.Proof.cLeaf ℝ q8 q215 (⟨5118976, 0, 0⟩) (⟨0, 5118976, 0⟩) rfl
     have q2185 := @Cash.Proof.cLeaf ℝ q8 q1211 (⟨9998, 0, 0⟩) (⟨0, 9998, 0⟩) rfl
     have q2186 := Cash.Proof.both _ _ _ _ _ _ _ q2184 q2185 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q2187 := @Cash.Proof.both ℝ _ q1455 q1461 q2126 q2090 q392 Cash.Proof.z q392 q2183 q2186 (@Cash.Proof.azr ℝ q8 q392)
     have q2188 := @Cash.Proof.both ℝ _ (Cash.Proof.node q1069 q438) (Cash.Proof.node q1455 q1461) q1915 q2128 Cash.Proof.z q392 q392 q2182 q2187 (@Cash.Proof.azl ℝ q8 q392)
     have q2189 := @Cash.Proof.both ℝ _ (Cash.Proof.node q1443 q1447) (Cash.Proof.node (Cash.Proof.node q1069 q438) (Cash.Proof.node q1455 q1461)) (Cash.Proof.node q2122 q2123)
       (Cash.Proof.node q1915 q2128) Cash.Proof.z q392 q392 q2180 q2188 (@Cash.Proof.azl ℝ q8 q392)
     have q2190 := Cash.Proof.both _ _ _ _ _ _ _ q2174 q2189 (@Cash.Proof.azl ℝ q8 q392)
     have q2191 := @Cash.Proof.cLeaf ℝ q8 q1348 (⟨0, 19996, 0⟩) (⟨19996, 0, 0⟩) rfl
     have q2192 := @Cash.Proof.cLeaf ℝ q8 q1060 (⟨0, 2559488000, 0⟩) (⟨2559488000, 0, 0⟩) rfl
     have q2193 := @Cash.Proof.both ℝ _ q1356 q1070 q1566 q1583 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2191 q2192 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q2194 := @Cash.Proof.cLeaf ℝ q8 q134 (⟨0, 512, 0⟩) (⟨512, 0, 0⟩) rfl
     have q2195 := @Cash.Proof.cLeaf ℝ q8 q912 (⟨0, 81903616000, 0⟩) (⟨81903616000, 0, 0⟩) rfl
     have q2196 := @Cash.Proof.both ℝ _ q144 q922 q1618 q1639 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2194 q2195 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q2197 := @Cash.Proof.cLeaf ℝ q8 q1030 (⟨0, 256, 0⟩) (⟨256, 0, 0⟩) rfl
     have q2198 := @Cash.Proof.cLeaf ℝ q8 q549 (⟨0, 79984, 0⟩) (⟨79984, 0, 0⟩) rfl
     have q2199 := @Cash.Proof.both ℝ _ q1038 q578 q1687 q1718 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2197 q2198 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q2200 := @Cash.Proof.cLeaf ℝ q8 q179 (⟨0, 639872000, 0⟩) (⟨639872000, 0, 0⟩) rfl
     have q2201 := @Cash.Proof.both ℝ _ q1469 q189 q2137 q1756 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2199 q2200 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q2202 := @Cash.Proof.both ℝ _ q1471 q1472 q1641 q2143 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2196 q2201 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q2203 := @Cash.Proof.both ℝ _ q1389 q1474 q1593 (Cash.Proof.node q1641 q2143) Cash.Proof.z Cash.Proof.z Cash.Proof.z q2193 q2202 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q2204 := @Cash.Proof.cLeaf ℝ q8 q1172 (⟨0, 9998, 0⟩) (⟨9998, 0, 0⟩) rfl
     have q2205 := Cash.Proof.left1 _ _ _ _ _ q2204 (@Cash.Proof.azr ℝ q8 q1091)
     have q2206 := @Cash.Proof.cLeaf ℝ q8 q788 (⟨0, 5118976000, 0⟩) (⟨5118976000, 0, 0⟩) rfl
     have q2207 := @Cash.Proof.cLeaf ℝ q8 q773 (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
     have q2208 := @Cash.Proof.cLeaf ℝ q8 q676 (⟨0, 2559488, 0⟩) (⟨2559488, 0, 0⟩) rfl
     have q2209 := @Cash.Proof.cLeaf ℝ q8 q533 (⟨0, 79984000, 0⟩) (⟨79984000, 0, 0⟩) rfl
     have q2210 := @Cash.Proof.both ℝ _ q692 q543 (Cash.Proof.leaf ⟨2559488, 0, 0⟩ q676) q2082 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2208 q2209 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q2211 := Cash.Proof.both _ _ _ _ _ _ _ q2207 q2210 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q2212 := Cash.Proof.both _ _ _ _ _ _ _ q2206 q2211 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q2213 := @Cash.Proof.both ℝ _ q1415 q1478 q1970 (Cash.Proof.node q2108 q2106) q1091 Cash.Proof.z q1091 q2205 q2212 (@Cash.Proof.azr ℝ q8 q1091)
     have q2214 := Cash.Proof.both _ _ _ _ _ _ _ q2203 q2213 (@Cash.Proof.azl ℝ q8 q1091)
     have q2215 := Cash.Proof.both _ _ _ _ _ _ _ q2190 q2214 (@Cash.Proof.aj ℝ q8 q392 q1091)
     have q2218 := fun (q1 : ¬Nat.cast (q3 * q4) ≤ q6) => have q55 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q54 (@Cash.Proof.negLE ℝ _ _ q6 q1) :); have q61 := (Cash.L.negD _ _ 2 q60 (Cash.L.negD _ _ 1 q58 (Cash.L.packD _ _ q55)) :);
       have q76 := (fun (q26 : Cash.L.D q28 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q28) q62 q63 q68 _ _ 1 7 q26 (Cash.L.refute _ _ q47) q61 (Cash.L.negD _ _ _ q71 (@Cash.L.topD ℝ q8 q74))
       (@Eq.refl Bool true) :); have q78 := (fun (q19 : Cash.L.D q22 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ q21 q14 _ _ _ _ (@Cash.Proof.preL ℝ _ q20 _ q14 q14 1 (@Cash.Proof.epsL ℝ _ q14)) rfl) _ 5 _ q19
       (Cash.L.packD _ _ q25) (Cash.L.refute _ _ q76) rfl :); have q80 := (fun (q18 : Cash.L.D q15 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ q14 _ _ _ _ (@Cash.Proof.preL ℝ _ _ _ q14 q14 1
       (@Cash.Proof.epsL ℝ _ q14)) rfl) _ _ _ (Cash.L.refute _ _ q78) q18 (Cash.L.refute _ _ q76) rfl :); have q93 := (fun (q7 : Cash.L.D q17 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q11)
       (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q15) (@Cash.Proof.left0 ℝ _ _ q11 q15 _ q11 (@Cash.Proof.cLeaf ℝ _ q14 _ _ rfl) (@Cash.Proof.azl ℝ _ q11)) (@Cash.Proof.left1 ℝ _ q13 _ _ _ q13 (@Cash.Proof.cLeaf ℝ _ q16 _ _ rfl)
       (@Cash.Proof.azr ℝ _ q13)) _ _ 5 _ (@Cash.L.topD ℝ q8 q11) (Cash.L.refute _ _ q80) q91 q7 rfl :); have q94 := (@Cash.L.unpackD ℝ q8 q17 Cash.Proof.Kind.ge (Cash.L.refute _ _ q93) :); have q441 := (fun (q422 : Cash.L.D q11 6) =>
       Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q11) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q22) q432 q435 _ _ 5 7 q422 (Cash.L.refute _ _ q78) q431 (Cash.L.negD _ _ _ q437
       (@Cash.L.topD ℝ q8 q439)) (@Eq.refl Bool true) :); have q445 := (fun (q420 : Cash.L.D q421 6) => Cash.L.Product.conflict _ _ _ q443 _ _ _ (Cash.L.refute _ _ q441) (Cash.L.refute _ _ q441) q420 (@Eq.refl Bool true) :);
       have q449 := (fun (q418 : Cash.L.D q419 6) => Cash.L.Product.conflict _ _ _ q447 _ _ _ (Cash.L.refute _ _ q445) (Cash.L.refute _ _ q445) q418 (@Eq.refl Bool true) :); have q453 := (fun (q416 : Cash.L.D q417 6) =>
       Cash.L.Product.conflict _ _ _ q451 _ _ _ (Cash.L.refute _ _ q449) (Cash.L.refute _ _ q449) q416 (@Eq.refl Bool true) :); have q457 := (fun (q414 : Cash.L.D q415 6) => Cash.L.Product.conflict _ _ _ q455 _ _ _ (Cash.L.refute _ _ q453)
       (Cash.L.refute _ _ q441) q414 (@Eq.refl Bool true) :); have q461 := (fun (q412 : Cash.L.D q413 6) => Cash.L.Product.conflict _ _ _ q459 _ _ _ (Cash.L.refute _ _ q457) (Cash.L.refute _ _ q457) q412 (@Eq.refl Bool true) :);
       have q465 := (fun (q411 : Cash.L.D q130 6) => Cash.L.Product.conflict _ _ _ q463 _ _ _ (Cash.L.refute _ _ q461) (Cash.L.refute _ _ q441) q411 (@Eq.refl Bool true) :); have q467 := (fun (q410 : Cash.L.D q131 6) =>
       Cash.L.Product.conflict _ _ _ q133 _ _ _ (Cash.L.refute _ _ q465) (Cash.L.refute _ _ q465) q410 rfl :); have q471 := (fun (q408 : Cash.L.D q409 6) => Cash.L.Product.conflict _ _ _ q469 _ _ _ (Cash.L.refute _ _ q467)
       (Cash.L.refute _ _ q441) q408 (@Eq.refl Bool true) :); have q475 := (fun (q407 : Cash.L.D q327 6) => Cash.L.Product.conflict _ _ _ q473 _ _ _ (Cash.L.refute _ _ q471) (Cash.L.refute _ _ q471) q407 (@Eq.refl Bool true) :);
       have q477 := (fun (q406 : Cash.L.D q328 6) => Cash.L.Product.conflict _ _ _ q330 _ _ _ (Cash.L.refute _ _ q475) (Cash.L.refute _ _ q475) q406 rfl :); have q481 := (fun (q404 : Cash.L.D q405 6) =>
       Cash.L.Product.conflict _ _ _ q479 _ _ _ (Cash.L.refute _ _ q477) (Cash.L.refute _ _ q477) q404 (@Eq.refl Bool true) :); have q485 := (fun (q403 : Cash.L.D q390 6) => Cash.L.Product.conflict _ _ _ q483 _ _ _ (Cash.L.refute _ _ q481)
       (Cash.L.refute _ _ q481) q403 (@Eq.refl Bool true) :); have q487 := (fun (q402 : Cash.L.D q387 6) => Cash.L.Product.conflict _ _ _ q395 _ _ _ (Cash.L.refute _ _ q485) (Cash.L.refute _ _ q441) q402 rfl :);
       have q488 := (@Cash.L.weaken ℝ _ q387 1 3 rfl (Cash.L.refute _ _ q487) :); have q489 := (fun (q386 : Cash.L.D q393 3) => Cash.L.orClash _ _ _ _ q401 q488 q386 :); have q490 := (@Cash.L.unpackD ℝ q8 q393 Cash.Proof.Kind.eq
       (Cash.L.refute _ _ q489) :); have q499 := (Cash.Proof.heqMul _ _ _ q490 (Cash.Proof.mulL _ _ _ _ _ _ q491 q496 q498) :); have q500 := (Cash.Proof.hadd _ _ _ _ _ q385 q499 (@Cash.Proof.both ℝ _ _ q383 q497 _ _ _ _
       (@Cash.Proof.aj ℝ _ _ q497) (@Cash.Proof.right1 ℝ _ q494 q495 q383 _ _ (@Cash.Proof.aj ℝ _ q383 q495) (@Cash.Proof.aj ℝ _ q494 _)) (@Cash.Proof.aj ℝ _ _ _)) :);
       have q513 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q375 q500 (Cash.Proof.both _ _ _ _ _ _ _ q505 q511 q512) :); have q528 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q210 q513
       (Cash.Proof.left0 _ _ _ _ _ q526 q527) :); have q743 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q528 q715 (Cash.Proof.both _ _ _ _ _ _ _ q739 q741 q742) :);
       have q772 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q174 q743 (Cash.Proof.both _ _ _ _ _ _ _ q768 q770 q771) :); have q870 := (fun (q868 : Cash.L.D q74 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _
       (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q28) q62 q63 q68 _ _ 1 6 (@Cash.L.topD ℝ q8 q28) (Cash.L.refute _ _ q47) q61 (@Cash.L.negD ℝ _ q74 _ 5 q71 q868) rfl :); have q872 := (@Cash.L.unpackD ℝ q8
       (Cash.Proof.node q871 q67) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q71 (Cash.L.refute _ _ q870)) :); have q873 := (Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q867 q872 (@Cash.Proof.both ℝ _ _ _ q871 q67 _ _ _
       (@Cash.Proof.left1 ℝ _ _ _ q871 _ _ (@Cash.Proof.aj ℝ _ _ q871) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.ajs ℝ _ _ q67) (@Cash.Proof.aj ℝ _ _ _)) :);
       have q1010 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q873 q992 q1009 :); have q1055 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q1010 q1041
       (Cash.Proof.both _ _ _ _ _ _ _ q1051 q1053 q1054) :); have q1098 := (@Cash.L.weaken ℝ _ q28 1 3 rfl (Cash.L.refute _ _ q76) :); have q1103 := (fun (q1090 : Cash.L.D q1093 3) => Cash.L.orClash _ _ _ _ q1097 q1098
       (Cash.L.negD _ _ _ q1101 q1090) :); have q1104 := (@Cash.L.unpackD ℝ q8 q1093 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1103) :); have q1105 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q1084 q1089) q1104
       (@Cash.Proof.right0 ℝ _ q438 q1092 _ _ _ (@Cash.Proof.left1 ℝ _ q1087 q1088 q438 _ _ (@Cash.Proof.aj ℝ _ q1088 q438) (@Cash.Proof.aj ℝ _ q1087 _)) (@Cash.Proof.aj ℝ _ _ q1092)) :);
       have q1137 := (Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q1105 q1129 (Cash.Proof.left0 _ _ _ _ _ q1135 q1136) :); have q1144 := (Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q1072 q1137 q1143 :);
       have q1393 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q1144 q1374 (Cash.Proof.both _ _ _ _ _ _ _ q1388 q1391 q1392) :);
       have q1421 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q1055 q1393 q1420 :); have q1482 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q772 q1421 q1481 :);
       have q1493 := (@Cash.L.weaken ℝ _ q415 1 3 rfl (Cash.L.refute _ _ q457) :); have q1500 := (fun (q1483 : Cash.L.D q1487 3) => Cash.L.orClash _ _ _ _ q1492 q1493 (Cash.L.negD _ _ _ q1498 q1483) :);
       have q1501 := (@Cash.L.unpackD ℝ q8 q1487 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1500) :); have q1510 := (Cash.Proof.heqMul _ _ _ q1501 (Cash.Proof.mulL _ _ _ _ _ _ q1502 q1507 q1509) :);
       have q1533 := (Cash.Proof.hadd _ _ _ _ _ q1510 (Cash.Proof.heqMul _ _ _ q1527 q1532) (@Cash.Proof.both ℝ _ q1508 _ q1530 q1531 _ _ _ (@Cash.Proof.ajs ℝ _ q1508 q1530) (@Cash.Proof.left0 ℝ _ q1505 q1506 q1531 _ _
       (@Cash.Proof.aj ℝ _ q1505 q1531) (@Cash.Proof.aj ℝ _ _ q1506)) (@Cash.Proof.aj ℝ _ _ _)) :); have q1550 := (Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q1533 (Cash.Proof.heqMul _ _ _ q1546 q1549) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
       (@Cash.Proof.left1 ℝ _ q1530 q1508 _ _ _ (@Cash.Proof.ajs ℝ _ q1508 _) (@Cash.Proof.aj ℝ _ q1530 _)) (@Cash.Proof.left0 ℝ _ _ q1506 _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ q1506)) (@Cash.Proof.aj ℝ _ _ _)) :);
       have q1597 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q1550 q1585 (Cash.Proof.both _ _ _ _ _ _ _ q1591 q1595 q1596) :); have q1607 := (@Cash.L.weaken ℝ _ q130 1 3 rfl (Cash.L.refute _ _ q465) :);
       have q1613 := (fun (q1598 : Cash.L.D q1601 3) => Cash.L.orClash _ _ _ _ q1606 q1607 (Cash.L.negD _ _ _ q1611 q1598) :); have q1614 := (@Cash.L.unpackD ℝ q8 q1601 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1613) :);
       have q1623 := (Cash.Proof.heqMul _ _ _ q1614 (Cash.Proof.mulL _ _ _ _ _ _ q1615 q1620 q1622) :); have q1646 := (Cash.Proof.hadd _ _ _ _ _ q1623 (Cash.Proof.heqMul _ _ _ q1635 q1640) (Cash.Proof.left1 _ _ _ _ _ q1644 q1645) :);
       have q1666 := (Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q1646 q1659 (Cash.Proof.left1 _ _ _ _ _ q1664 q1665) :); have q1673 := (@Cash.L.weaken ℝ _ q409 1 3 rfl (Cash.L.refute _ _ q471) :); have q1679 := (fun
       (q1667 : Cash.L.D q1668 3) => Cash.L.orClash _ _ _ _ q1672 q1673 (Cash.L.negD _ _ _ q1677 q1667) :); have q1680 := (@Cash.L.unpackD ℝ q8 q1668 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1679) :);
       have q1689 := (Cash.Proof.heqMul _ _ _ q1680 (Cash.Proof.mulL _ _ _ _ _ _ q1686 q1681 q1688) :); have q1702 := (Cash.Proof.hadd _ _ _ _ _ q1689 (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1701)) (@Cash.Proof.left1 ℝ _ _ q1687 _ _ _
       (@Cash.Proof.right0 ℝ _ q1699 _ q1687 _ _ (@Cash.Proof.aj ℝ _ q1687 q1699) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q1720 := (Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q1702 (Cash.Proof.heqMul _ _ _ q1714 q1719)
       (@Cash.Proof.both ℝ _ _ _ q1717 q1718 _ _ _ (@Cash.Proof.left0 ℝ _ q1684 q1685 q1717 _ _ (@Cash.Proof.aj ℝ _ q1684 q1717) (@Cash.Proof.aj ℝ _ _ q1685)) (@Cash.Proof.left0 ℝ _ _ _ q1718 _ _ (@Cash.Proof.aj ℝ _ _ q1718)
       (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q1748 := (Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q1720 (Cash.Proof.heqMul _ _ _ q1733 q1736) (Cash.Proof.both _ _ _ _ _ _ _ q1740 q1745 q1747) :);
       have q1788 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q1748 q1779 (Cash.Proof.left1 _ _ _ _ _ q1786 q1787) :); have q1803 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q1666 q1788
       (Cash.Proof.both _ _ _ _ _ _ _ q1801 q1798 q1802) :); have q1825 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q1597 q1803 (Cash.Proof.both _ _ _ _ _ _ _ q1823 q1817 q1824) :); have q1851 := (fun
       (q1849 : Cash.L.D q439 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q11) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q22) q432 q435 _ _ 5 2 (@Cash.L.topD ℝ q8 q11)
       (Cash.L.refute _ _ q78) q431 (@Cash.L.negD ℝ _ q439 _ 1 q437 q1849) rfl :); have q1853 := (@Cash.L.unpackD ℝ q8 (Cash.Proof.node q1852 q13) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q437 (Cash.L.refute _ _ q1851)) :); have q1886 := (fun
       (q1884 : Cash.L.D q1512 6) => Cash.L.Product.conflict _ _ _ q1514 _ _ _ (Cash.L.refute _ _ q487) (Cash.L.refute _ _ q487) q1884 rfl :); have q1888 := (fun (q1883 : Cash.L.D q1761 6) => Cash.L.Product.conflict _ _ _ q1763 _ _ _
       (Cash.L.refute _ _ q1886) (Cash.L.refute _ _ q1886) q1883 rfl :); have q1892 := (fun (q1882 : Cash.L.D q1690 6) => Cash.L.Product.conflict _ _ _ q1890 _ _ _ (Cash.L.refute _ _ q1888) (Cash.L.refute _ _ q1888) q1882
       (@Eq.refl Bool true) :); have q1894 := (fun (q1881 : Cash.L.D q1692 6) => Cash.L.Product.conflict _ _ _ q1694 _ _ _ (Cash.L.refute _ _ q1892) (Cash.L.refute _ _ q1892) q1881 rfl :); have q1912 := (fun (q1877 : Cash.L.D q1879 2) =>
       Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q1692) q62 (@Cash.Proof.left1 ℝ _ q1692 _ _ _ q1692 q56 (@Cash.Proof.azr ℝ _ q1692)) q1880 _ _ 6 1 (Cash.L.refute _ _ q1894) (@Cash.L.topD ℝ _ _)
       (Cash.L.negD _ _ 5 q1910 (Cash.L.packD _ _ q1908)) (@Cash.L.negD ℝ _ q1879 _ 2 (@Cash.Proof.both ℝ _ q72 q1878 q871 q1699 _ _ _ q69 (@Cash.Proof.cLeaf ℝ _ q1698 _ _ (@Eq.refl Bool true))
       (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) q1877) rfl :); have q1913 := (@Cash.L.unpackD ℝ q8 q1879 Cash.Proof.Kind.ge (Cash.L.refute _ _ q1912) :); have q1914 := (Cash.Proof.hadd _ _ _ _ _ q1876 q1913
       (@Cash.Proof.both ℝ _ _ q1874 q72 q1878 _ _ _ (@Cash.Proof.left1 ℝ _ q1871 q1872 q72 _ _ (@Cash.Proof.ajs ℝ _ q1872 q72) (@Cash.Proof.aj ℝ _ q1871 _)) (@Cash.Proof.ajs ℝ _ q1874 q1878) (@Cash.Proof.aj ℝ _ _ _)) :);
       have q1922 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q1853 q1914 (Cash.Proof.right0 _ _ _ _ _ q1920 q1921) :); have q1931 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q1848 q1922
       (Cash.Proof.both _ _ _ _ _ _ _ q1927 q1929 q1930) :); have q1991 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q1931 q1978 (Cash.Proof.both _ _ _ _ _ _ _ q1984 q1989 q1990) :);
       have q2114 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ q1991 q2087 q2113 :); have q2161 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ q1825 q2114 q2160 :);
       have q2216 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q1482 q2161 q2215 :); have q2217 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q94 q2216 (@Cash.Proof.both ℝ _ q13 _ q392 q1091 _ _ _ q1494 q1094
       (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) :); (Cash.Proof.hfalse q2217 :)
     exact Classical.byContradiction q2218)
  refine glyph_sum c fun v => glyph_trit (ha.trit ..) fun n => ?_
  refine (h i v.2).dye est (fuel_flake (A := t.fire 0) est b.mic i.1 v.1)
    (b.live.map fun y => y i.1 v.1) (grazes_slice ?_)
  intro p hp q hq hz s
  exact (ha.range t.valid t.fits (t.offset_le _) n hp hq hz s).2.trans (by (set_option backward.isDefEq.respectTransparency false in
                                                                            let qq2 := t.toEnv
                                                                            let qq3 := qq2.s
                                                                            let qq4 := qq2.eps
                                                                            let qq5 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                            let qq6 := Cash.Proof.pre qq3 8 Cash.Proof.eps
                                                                            have qq7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq6) (@Eq.refl Bool true)
                                                                            have qq8 := Cash.Proof.preB qq3 _ _ _ 8 8 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq8 rfl
                                                                            let qq10 := Cash.Proof.pre qq3 16 Cash.Proof.eps
                                                                            let qq11 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq10
                                                                            have qq12 := @Cash.Proof.ajs ℝ qq5 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq6) qq11
                                                                            have qq13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps) rfl
                                                                            have qq14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq5 qq6) (@Eq.refl Bool true)
                                                                            let qq15 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq6
                                                                            have qq16 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq15
                                                                            have qq17 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq11
                                                                            have qq18 := @Cash.Proof.cLeaf ℝ qq5 qq6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq19 := @Cash.Proof.azr ℝ qq5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq11)
                                                                            have qq20 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ qq13 qq14 qq16) (Cash.Proof.mulR _ _ _ _ _ _ qq7 qq9 qq12)
                                                                              (Cash.Proof.both _ _ _ _ _ _ _ qq17 qq18 qq19)
                                                                            let qq22 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq15
                                                                            have qq23 := @Cash.Proof.cLeaf ℝ qq5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq24 := Cash.L.linkNeg _ _ _ (@Cash.L.linkOne ℝ qq5 Cash.L.Rules.realLaw) qq23
                                                                            have qq25 := Cash.Proof.left0 _ _ _ _ _ qq23 (@Cash.Proof.azl ℝ qq5 qq15)
                                                                            let qq28 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 4 Cash.Proof.eps)
                                                                            let qq30 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 2 Cash.Proof.eps)
                                                                            have qq31 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ qq3 _ _ _ _ (@Cash.Proof.normAtom ℝ _ qq3) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                                              (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (And.left (And.right (Dial.geo t.toDial)))
                                                                            have qq32 := Cash.Proof.preB qq3 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq32 rfl
                                                                            have qq35 := fun (qq29 : Cash.L.D qq30 6) => Cash.L.Product.conflict _ _ _ qq33 1 1 _ (Cash.L.packD _ _ qq31) (Cash.L.packD _ _ qq31) qq29 (@Eq.refl Bool true)
                                                                            have qq36 := Cash.Proof.preB qq3 _ _ _ 2 2 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq36 rfl
                                                                            have qq39 := fun (qq27 : Cash.L.D qq28 6) => Cash.L.Product.conflict _ _ _ qq37 _ _ _ (Cash.L.refute _ _ qq35) (Cash.L.refute _ _ qq35) qq27 (@Eq.refl Bool true)
                                                                            have qq40 := Cash.Proof.preB qq3 _ _ _ 4 4 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq40 rfl
                                                                            have qq43 := fun (qq26 : Cash.L.D qq15 6) => Cash.L.Product.conflict _ _ _ qq41 _ _ _ (Cash.L.refute _ _ qq39) (Cash.L.refute _ _ qq39) qq26 (@Eq.refl Bool true)
                                                                            have qq44 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ qq5 (⟨1, 0, 0⟩) rfl)
                                                                            have qq46 := fun (qq21 : Cash.L.D qq22 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq15) qq24 qq25
                                                                              (@Cash.Proof.azr ℝ _ _) _ 2 _ _ (Cash.L.refute _ _ qq43) (Cash.L.negD _ _ 1 qq23 qq44) qq21 (@Cash.L.topD ℝ _ _) rfl
                                                                            have qq47 := @Cash.L.topD ℝ qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                                                            have qq48 := @Cash.Proof.hpos ℝ qq5 (⟨100000000, 0, 69314718⟩) rfl
                                                                            have qq49 := @Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                                                            have qq50 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            have qq51 := @Cash.Proof.azr ℝ qq5 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                                                            have qq52 := Cash.L.log2Upper _ _ qq49 (Cash.Proof.left1 _ _ _ _ _ qq50 qq51)
                                                                            have qq53 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps) rfl
                                                                            have qq54 := @Cash.Proof.epsR ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                                            have qq55 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) qq54 rfl
                                                                            have qq56 := Cash.Proof.mulL _ _ _ _ _ _ qq53 qq55 (@Cash.Proof.aj ℝ _ _ _)
                                                                            have qq57 := Cash.L.posScaleD _ _ _ 1 qq48 qq56 (Cash.L.packD _ _ qq52)
                                                                            have qq58 := @Cash.L.unpackD ℝ qq5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg
                                                                              (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt qq57
                                                                            have qq59 := @Cash.Proof.hpos ℝ qq5 (⟨855009367889733950953, 0, 318874⟩) rfl
                                                                            have qq60 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨855009367889733950953, 0, 318874⟩) (⟨855009367889733950953, 0, 318874⟩)
                                                                              (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps) rfl
                                                                            have qq61 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨855009367889733950953, 0, 318874⟩) (⟨0, 9868142065349600000, 2550⟩) qq54 rfl
                                                                            have qq62 := Cash.Proof.mulL _ _ _ _ _ _ qq60 qq61 (@Cash.Proof.aj ℝ _ _ _)
                                                                            let qq63 : ℝ := Nat.cast qq2.d
                                                                            let qq64 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq63 12500 Cash.Proof.eps)
                                                                            let qq65 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq63 25000 Cash.Proof.eps)
                                                                            have qq66 := Cash.Proof.preB qq63 _ _ _ 12500 12500 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq67 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq66 rfl
                                                                            let qq68 := Cash.Proof.pre (Cash.L.Lg qq64) 1 Cash.Proof.eps
                                                                            have qq69 := @Cash.Proof.aLeaf ℝ qq5 qq68 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq70 := @Cash.Proof.cLeaf ℝ qq5 qq68 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            let qq71 := Cash.Proof.pre (Cash.L.Lg qq65) 1 Cash.Proof.eps
                                                                            let qq72 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq71
                                                                            have qq73 := Cash.Proof.left1 _ _ _ _ _ qq70 (@Cash.Proof.azr ℝ qq5 qq72)
                                                                            have qq74 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq64) (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq65) qq67 qq69 qq73
                                                                            have qq75 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨112, 0, 0⟩) (⟨112, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq71) (@Eq.refl Bool true)
                                                                            have qq76 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨112, 0, 0⟩) (⟨0, 224, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq68) (@Eq.refl Bool true)
                                                                            let qq77 := Cash.Proof.leaf ⟨112, 0, 0⟩ qq71
                                                                            let qq78 := Cash.Proof.leaf ⟨0, 224, 0⟩ qq68
                                                                            have qq79 := Cash.Proof.mulL _ _ _ _ _ _ qq75 qq76 (@Cash.Proof.aj ℝ qq5 qq77 qq78)
                                                                            have qq80 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq74)) qq79
                                                                            have qq81 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq58 qq59 qq62) qq80 (@Cash.Proof.both ℝ _ _ _ qq77 qq78 _ _ _
                                                                              (@Cash.Proof.aj ℝ _ _ qq77) (@Cash.Proof.ajs ℝ _ _ qq78) (@Cash.Proof.aj ℝ _ _ _))
                                                                            let qq83 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq63 781 Cash.Proof.eps)
                                                                            let qq84 := Cash.Proof.pre (Cash.L.Lg qq83) 1 Cash.Proof.eps
                                                                            let qq85 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq84
                                                                            let qq86 := Cash.Proof.pre qq63 1 Cash.Proof.eps
                                                                            let qq87 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq86
                                                                            let qq88 := Cash.Proof.pre (Cash.L.Lg qq87) 1 Cash.Proof.eps
                                                                            let qq89 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq88
                                                                            let qq90 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq63 780 Cash.Proof.eps)
                                                                            let qq91 := Cash.Proof.pre (Cash.L.Lg qq90) 1 Cash.Proof.eps
                                                                            let qq92 := Cash.Proof.node (Cash.Proof.node qq85 qq89) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq91)
                                                                            have qq93 := Cash.Proof.preB qq63 _ _ _ 780 1 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq94 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq93 rfl
                                                                            let qq95 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq91
                                                                            let qq96 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq88
                                                                            have qq97 := @Cash.Proof.cLeaf ℝ qq5 qq88 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            have qq98 := Cash.Proof.left1 _ _ _ _ _ qq97 (@Cash.Proof.azr ℝ qq5 qq85)
                                                                            have qq99 := @Cash.Proof.cLeaf ℝ qq5 qq91 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            have qq100 := @Cash.Proof.both ℝ _ (Cash.Proof.node qq85 qq89) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq91) qq96 qq95 qq85 Cash.Proof.z qq85 qq98 qq99
                                                                              (@Cash.Proof.azr ℝ qq5 qq85)
                                                                            have qq101 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq90) (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq87)
                                                                              (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq83) qq94 (@Cash.Proof.ajs ℝ qq5 qq95 qq96) qq100
                                                                            let qq105 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq63 390 Cash.Proof.eps)
                                                                            let qq107 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq63 195 Cash.Proof.eps)
                                                                            let qq109 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq63 194 Cash.Proof.eps)
                                                                            let qq111 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq63 97 Cash.Proof.eps)
                                                                            let qq113 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq63 96 Cash.Proof.eps)
                                                                            let qq115 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq63 48 Cash.Proof.eps)
                                                                            let qq117 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq63 24 Cash.Proof.eps)
                                                                            let qq119 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq63 12 Cash.Proof.eps)
                                                                            let qq121 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq63 6 Cash.Proof.eps)
                                                                            let qq123 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq63 3 Cash.Proof.eps)
                                                                            let qq125 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq63 2 Cash.Proof.eps)
                                                                            have qq127 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps) rfl
                                                                            have qq128 := @Cash.Proof.aLeaf ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩)
                                                                              (⟨6, 0, 0⟩) rfl
                                                                            have qq129 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps) rfl
                                                                            have qq130 := @Cash.Proof.aLeaf ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩)
                                                                              (⟨3, 0, 0⟩) rfl
                                                                            have qq131 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps) rfl
                                                                            have qq132 := @Cash.Proof.aLeaf ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩)
                                                                              (⟨2, 0, 0⟩) rfl
                                                                            have qq133 := Cash.L.assemble _ _ _ _ _ _ qq49 qq49 (@Cash.Proof.hpos ℝ qq5 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq5 (⟨2, 0, 0⟩) rfl) qq131 qq132
                                                                            have qq134 := Cash.L.assemble _ _ _ _ _ _ qq133 qq49 (@Cash.Proof.hpos ℝ qq5 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq5 (⟨2, 0, 0⟩) rfl) qq129 qq130
                                                                            have qq135 := Cash.L.assemble _ _ _ _ _ _ qq134 qq134 (@Cash.Proof.hpos ℝ qq5 (⟨8, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq5 (⟨8, 0, 0⟩) rfl) qq127 qq128
                                                                            have qq136 := @Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)
                                                                            have qq137 := Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps) rfl
                                                                            have qq138 := Cash.L.assemble _ _ _ _ _ _ qq135 qq136 (@Cash.Proof.hpos ℝ qq5 (⟨64, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq5 (⟨15625, 0, 0⟩) rfl) qq137
                                                                              (@Cash.Proof.aj ℝ _ _ _)
                                                                            have qq139 := @Cash.Proof.cLeaf ℝ qq5 Cash.Proof.eps (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
                                                                            have qq140 := Cash.Proof.left0 _ _ _ _ _ qq139 (@Cash.Proof.azl ℝ qq5 qq87)
                                                                            have qq141 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps) rfl
                                                                            have qq142 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ qq5 (⟨1000000, 0, 0⟩) rfl) qq141 qq44
                                                                            have qq143 := @Cash.Proof.cLeaf ℝ qq5 Cash.Proof.eps (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
                                                                            have qq144 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ qq5 1000000) qq143
                                                                            have qq145 := @Cash.Proof.ajs ℝ qq5 qq87 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps)
                                                                            have qq146 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq5 qq63) qq144 qq145
                                                                            have qq147 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq146 (And.left (Dial.geo t.toDial))
                                                                            have qq148 := @Cash.Proof.cLeaf ℝ qq5 qq86 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq149 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) qq87 (Cash.Proof.leaf ⟨1000000, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
                                                                              ⟨0, 1, 0⟩ qq86) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq139 qq148 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq150 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps) rfl
                                                                            have qq151 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) (@Cash.Proof.epsR ℝ qq5 qq86) (@Eq.refl Bool true)
                                                                            have qq152 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 999999⟩ qq86)
                                                                            have qq153 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ qq5 (⟨1, 0, 999999⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq150 qq151 qq152) (Cash.L.negD _ _ 5 qq149
                                                                              (Cash.L.packD _ _ qq147))
                                                                            have qq154 := @Cash.Proof.cLeaf ℝ qq5 qq86 (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
                                                                            have qq155 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 999999⟩ qq86) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                                              (Cash.Proof.leaf ⟨1, 0, 999999⟩ qq86) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq23 qq154 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq156 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps) rfl
                                                                            have qq157 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq86) rfl
                                                                            have qq158 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) qq87
                                                                            have qq159 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 999999⟩ qq86) (Cash.Proof.leaf ⟨1000000, 0, 0⟩ Cash.Proof.eps)
                                                                              (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) qq87 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) qq87) qq156 qq157 qq158
                                                                            have qq160 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ qq5 (⟨1000000, 0, 0⟩) rfl) qq159 (Cash.L.negD _ _ _ qq155 qq153)
                                                                            have qq161 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
                                                                            have qq162 := Cash.Proof.left1 _ _ _ _ _ qq161 (@Cash.Proof.azr ℝ qq5 qq96)
                                                                            have qq163 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            have qq164 := Cash.Proof.both _ _ _ _ _ _ _ qq162 qq163 (@Cash.Proof.azr ℝ qq5 qq96)
                                                                            let qq165 := Cash.Proof.node (Cash.Proof.node qq96 (Cash.Proof.leaf ⟨0, 6, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                            have qq167 := fun (qq126 : Cash.L.D qq87 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                                                                              (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq87) qq138 qq140 qq164 _ _ _ _ qq126 qq142 qq160 (@Cash.L.topD ℝ qq5 qq165) (@Eq.refl Bool true)
                                                                            have qq168 := Cash.Proof.preB qq63 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq169 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq168 rfl
                                                                            have qq171 := fun (qq124 : Cash.L.D qq125 6) => Cash.L.Product.conflict _ _ _ qq169 _ _ _ (Cash.L.refute _ _ qq167) (Cash.L.refute _ _ qq167) qq124
                                                                              (@Eq.refl Bool true)
                                                                            have qq172 := Cash.Proof.preB qq63 _ _ _ 2 1 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq173 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq172 rfl
                                                                            have qq175 := fun (qq122 : Cash.L.D qq123 6) => Cash.L.Product.conflict _ _ _ qq173 _ _ _ (Cash.L.refute _ _ qq171) (Cash.L.refute _ _ qq167) qq122
                                                                              (@Eq.refl Bool true)
                                                                            have qq176 := Cash.Proof.preB qq63 _ _ _ 3 3 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq177 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq176 rfl
                                                                            have qq179 := fun (qq120 : Cash.L.D qq121 6) => Cash.L.Product.conflict _ _ _ qq177 _ _ _ (Cash.L.refute _ _ qq175) (Cash.L.refute _ _ qq175) qq120
                                                                              (@Eq.refl Bool true)
                                                                            have qq180 := Cash.Proof.preB qq63 _ _ _ 6 6 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq181 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq180 rfl
                                                                            have qq183 := fun (qq118 : Cash.L.D qq119 6) => Cash.L.Product.conflict _ _ _ qq181 _ _ _ (Cash.L.refute _ _ qq179) (Cash.L.refute _ _ qq179) qq118
                                                                              (@Eq.refl Bool true)
                                                                            have qq184 := Cash.Proof.preB qq63 _ _ _ 12 12 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq185 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq184 rfl
                                                                            have qq187 := fun (qq116 : Cash.L.D qq117 6) => Cash.L.Product.conflict _ _ _ qq185 _ _ _ (Cash.L.refute _ _ qq183) (Cash.L.refute _ _ qq183) qq116
                                                                              (@Eq.refl Bool true)
                                                                            have qq188 := Cash.Proof.preB qq63 _ _ _ 24 24 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq189 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq188 rfl
                                                                            have qq191 := fun (qq114 : Cash.L.D qq115 6) => Cash.L.Product.conflict _ _ _ qq189 _ _ _ (Cash.L.refute _ _ qq187) (Cash.L.refute _ _ qq187) qq114
                                                                              (@Eq.refl Bool true)
                                                                            have qq192 := Cash.Proof.preB qq63 _ _ _ 48 48 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq193 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq192 rfl
                                                                            have qq195 := fun (qq112 : Cash.L.D qq113 6) => Cash.L.Product.conflict _ _ _ qq193 _ _ _ (Cash.L.refute _ _ qq191) (Cash.L.refute _ _ qq191) qq112
                                                                              (@Eq.refl Bool true)
                                                                            have qq196 := Cash.Proof.preB qq63 _ _ _ 96 1 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq197 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq196 rfl
                                                                            have qq199 := fun (qq110 : Cash.L.D qq111 6) => Cash.L.Product.conflict _ _ _ qq197 _ _ _ (Cash.L.refute _ _ qq195) (Cash.L.refute _ _ qq167) qq110
                                                                              (@Eq.refl Bool true)
                                                                            have qq200 := Cash.Proof.preB qq63 _ _ _ 97 97 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq201 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq200 rfl
                                                                            have qq203 := fun (qq108 : Cash.L.D qq109 6) => Cash.L.Product.conflict _ _ _ qq201 _ _ _ (Cash.L.refute _ _ qq199) (Cash.L.refute _ _ qq199) qq108
                                                                              (@Eq.refl Bool true)
                                                                            have qq204 := Cash.Proof.preB qq63 _ _ _ 194 1 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq205 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq204 rfl
                                                                            have qq207 := fun (qq106 : Cash.L.D qq107 6) => Cash.L.Product.conflict _ _ _ qq205 _ _ _ (Cash.L.refute _ _ qq203) (Cash.L.refute _ _ qq167) qq106
                                                                              (@Eq.refl Bool true)
                                                                            have qq208 := Cash.Proof.preB qq63 _ _ _ 195 195 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq209 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq208 rfl
                                                                            have qq211 := fun (qq104 : Cash.L.D qq105 6) => Cash.L.Product.conflict _ _ _ qq209 _ _ _ (Cash.L.refute _ _ qq207) (Cash.L.refute _ _ qq207) qq104
                                                                              (@Eq.refl Bool true)
                                                                            have qq212 := Cash.Proof.preB qq63 _ _ _ 390 390 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq213 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq212 rfl
                                                                            have qq215 := fun (qq103 : Cash.L.D qq90 6) => Cash.L.Product.conflict _ _ _ qq213 _ _ _ (Cash.L.refute _ _ qq211) (Cash.L.refute _ _ qq211) qq103
                                                                              (@Eq.refl Bool true)
                                                                            have qq217 := fun (qq102 : Cash.L.D qq83 6) => Cash.L.Product.conflict _ _ _ qq94 _ _ _ (Cash.L.refute _ _ qq215) (Cash.L.refute _ _ qq167) qq102 rfl
                                                                            have qq218 := @Cash.L.weaken ℝ _ qq83 1 3 rfl (Cash.L.refute _ _ qq217)
                                                                            have qq219 := fun (qq82 : Cash.L.D qq92 3) => Cash.L.orClash _ _ _ _ qq101 qq218 qq82
                                                                            have qq220 := @Cash.L.unpackD ℝ qq5 qq92 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq219)
                                                                            have qq221 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3584, 0, 0⟩) (⟨0, 3584, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq91) (@Eq.refl Bool true)
                                                                            have qq222 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3584, 0, 0⟩) (⟨3584, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq84) (@Eq.refl Bool true)
                                                                            have qq223 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3584, 0, 0⟩) (⟨0, 3584, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq88) rfl
                                                                            let qq224 := Cash.Proof.leaf ⟨3584, 0, 0⟩ qq84
                                                                            let qq225 := Cash.Proof.leaf ⟨0, 3584, 0⟩ qq88
                                                                            have qq226 := Cash.Proof.mulL _ _ _ _ _ _ qq222 qq223 (@Cash.Proof.aj ℝ qq5 qq224 qq225)
                                                                            let qq227 := Cash.Proof.leaf ⟨0, 3584, 0⟩ qq91
                                                                            have qq228 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq224 qq225) qq227
                                                                            have qq229 := Cash.Proof.heqMul _ _ _ qq220 (Cash.Proof.mulL _ _ _ _ _ _ qq226 qq221 qq228)
                                                                            let qq230 := Cash.Proof.pre (Real.log qq3) 1 Cash.Proof.eps
                                                                            have qq231 := @Cash.Proof.cLeaf ℝ qq5 qq230 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq232 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq5 (Real.log qq3)) qq231
                                                                            let qq233 := qq3⁻¹
                                                                            let qq234 := Cash.Proof.pre (Real.log qq233) 1 Cash.Proof.eps
                                                                            have qq235 := @Cash.Proof.cLeaf ℝ qq5 qq234 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq236 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq5 (Real.log qq233)) qq235
                                                                            let qq237 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq234
                                                                            have qq238 := @Cash.Proof.ajs ℝ qq5 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq230) qq237
                                                                            have qq239 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq232 qq236 qq238) (And.right (And.right (Cash.L.Rules.inv qq3)))
                                                                            have qq240 := @Cash.Proof.cLeaf ℝ qq5 qq234 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            have qq241 := @Cash.Proof.cLeaf ℝ qq5 qq230 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            let qq242 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq234
                                                                            let qq243 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq230
                                                                            have qq244 := @Cash.Proof.both ℝ _ qq237 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq230) qq242 qq243 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq240 qq241
                                                                              (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq245 := @Cash.L.unpackD ℝ qq5 (Cash.Proof.node qq242 qq243) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 qq244 (Cash.L.packD _ _ qq239))
                                                                            have qq246 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 28, 0⟩) (⟨0, 28, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq234) rfl
                                                                            have qq247 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 28, 0⟩) (⟨0, 28, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq230) (@Eq.refl Bool true)
                                                                            let qq248 := Cash.Proof.leaf ⟨0, 28, 0⟩ qq234
                                                                            have qq249 := @Cash.Proof.aj ℝ qq5 qq248 (Cash.Proof.leaf ⟨0, 28, 0⟩ qq230)
                                                                            have qq250 := Cash.Proof.heqMul _ _ _ qq245 (Cash.Proof.mulL _ _ _ _ _ _ qq246 qq247 qq249)
                                                                            have qq251 := Cash.Proof.hadd _ _ _ _ _ qq229 qq250 (@Cash.Proof.left1 ℝ _ _ qq227 _ _ _ (@Cash.Proof.right1 ℝ _ qq248 _ qq227 _ _ (@Cash.Proof.aj ℝ _ qq227 _)
                                                                              (@Cash.Proof.aj ℝ _ qq248 _)) (@Cash.Proof.aj ℝ _ _ _))
                                                                            have qq252 := @Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq119
                                                                            have qq253 := @Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq117
                                                                            let qq254 := Cash.Proof.pre (Cash.L.Lg qq119) 1 Cash.Proof.eps
                                                                            have qq255 := @Cash.Proof.aLeaf ℝ qq5 qq254 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq256 := @Cash.Proof.cLeaf ℝ qq5 qq254 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            let qq257 := Cash.Proof.pre (Cash.L.Lg qq117) 1 Cash.Proof.eps
                                                                            let qq258 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq257
                                                                            have qq259 := Cash.Proof.left1 _ _ _ _ _ qq256 (@Cash.Proof.azr ℝ qq5 qq258)
                                                                            have qq260 := Cash.L.sqLinked _ _ _ _ _ _ qq252 qq253 qq185 qq255 qq259
                                                                            have qq261 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨114688, 0, 0⟩) (⟨114688, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq257) (@Eq.refl Bool true)
                                                                            have qq262 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨114688, 0, 0⟩) (⟨0, 229376, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq254) (@Eq.refl Bool true)
                                                                            let qq263 := Cash.Proof.leaf ⟨114688, 0, 0⟩ qq257
                                                                            let qq264 := Cash.Proof.leaf ⟨0, 229376, 0⟩ qq254
                                                                            have qq265 := Cash.Proof.mulL _ _ _ _ _ _ qq261 qq262 (@Cash.Proof.aj ℝ qq5 qq263 qq264)
                                                                            have qq266 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq260)) qq265
                                                                            have qq267 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ qq251 qq266 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ qq224 qq225 qq263 qq264 _ _ _
                                                                              (@Cash.Proof.aj ℝ _ qq224 qq263) (@Cash.Proof.aj ℝ _ qq225 qq264) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                                            let qq268 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq63 3125 Cash.Proof.eps)
                                                                            have qq269 := @Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq268
                                                                            let qq270 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq63 6250 Cash.Proof.eps)
                                                                            have qq271 := @Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq270
                                                                            have qq272 := Cash.Proof.preB qq63 _ _ _ 3125 3125 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq273 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq272 rfl
                                                                            let qq274 := Cash.Proof.pre (Cash.L.Lg qq268) 1 Cash.Proof.eps
                                                                            have qq275 := @Cash.Proof.aLeaf ℝ qq5 qq274 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq276 := @Cash.Proof.cLeaf ℝ qq5 qq274 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            let qq277 := Cash.Proof.pre (Cash.L.Lg qq270) 1 Cash.Proof.eps
                                                                            let qq278 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq277
                                                                            have qq279 := Cash.Proof.left1 _ _ _ _ _ qq276 (@Cash.Proof.azr ℝ qq5 qq278)
                                                                            have qq280 := Cash.L.sqLinked _ _ _ _ _ _ qq269 qq271 qq273 qq275 qq279
                                                                            have qq281 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨448, 0, 0⟩) (⟨448, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq277) (@Eq.refl Bool true)
                                                                            have qq282 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨448, 0, 0⟩) (⟨0, 896, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq274) (@Eq.refl Bool true)
                                                                            let qq283 := Cash.Proof.leaf ⟨448, 0, 0⟩ qq277
                                                                            let qq284 := Cash.Proof.leaf ⟨0, 896, 0⟩ qq274
                                                                            have qq285 := Cash.Proof.mulL _ _ _ _ _ _ qq281 qq282 (@Cash.Proof.aj ℝ qq5 qq283 qq284)
                                                                            have qq286 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq280)) qq285
                                                                            have qq287 := @Cash.Proof.aLeaf ℝ qq5 qq230 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq288 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ qq5 qq3) (@Cash.Proof.normAtom ℝ qq5 (Real.log qq3))
                                                                            have qq289 := @Cash.Proof.cLeaf ℝ qq5 qq230 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            let qq290 := Cash.Proof.pre (Cash.L.Lg qq30) 1 Cash.Proof.eps
                                                                            have qq291 := @Cash.Proof.azr ℝ qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq290)
                                                                            have qq292 := Cash.L.sqLinked _ _ _ _ _ _ qq288 (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq30) qq33 qq287 (Cash.Proof.left1 _ _ _ _ _ qq289 qq291)
                                                                            have qq293 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 12, 0⟩) (⟨0, 12, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq290) (@Eq.refl Bool true)
                                                                            have qq294 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 12, 0⟩) (⟨24, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq230) rfl
                                                                            let qq295 := Cash.Proof.leaf ⟨0, 12, 0⟩ qq290
                                                                            have qq296 := @Cash.Proof.aj ℝ qq5 qq295 (Cash.Proof.leaf ⟨24, 0, 0⟩ qq230)
                                                                            have qq297 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq292)) (Cash.Proof.mulL _ _ _ _ _ _ qq293 qq294 qq296)
                                                                            let qq298 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq63 50000 Cash.Proof.eps)
                                                                            have qq299 := @Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq298
                                                                            let qq300 := Cash.Proof.pre qq63 100000 Cash.Proof.eps
                                                                            let qq301 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq300
                                                                            have qq302 := @Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq301
                                                                            have qq303 := Cash.Proof.preB qq63 _ _ _ 50000 50000 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq304 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq303 rfl
                                                                            let qq305 := Cash.Proof.pre (Cash.L.Lg qq298) 1 Cash.Proof.eps
                                                                            have qq306 := @Cash.Proof.aLeaf ℝ qq5 qq305 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq307 := @Cash.Proof.cLeaf ℝ qq5 qq305 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            let qq308 := Cash.Proof.pre (Cash.L.Lg qq301) 1 Cash.Proof.eps
                                                                            let qq309 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq308
                                                                            have qq310 := Cash.Proof.left1 _ _ _ _ _ qq307 (@Cash.Proof.azr ℝ qq5 qq309)
                                                                            have qq311 := Cash.L.sqLinked _ _ _ _ _ _ qq299 qq302 qq304 qq306 qq310
                                                                            have qq312 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨28, 0, 0⟩) (⟨28, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq308) rfl
                                                                            have qq313 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨28, 0, 0⟩) (⟨0, 56, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq305) (@Eq.refl Bool true)
                                                                            let qq314 := Cash.Proof.leaf ⟨28, 0, 0⟩ qq308
                                                                            let qq315 := Cash.Proof.leaf ⟨0, 56, 0⟩ qq305
                                                                            have qq316 := Cash.Proof.mulL _ _ _ _ _ _ qq312 qq313 (@Cash.Proof.aj ℝ qq5 qq314 qq315)
                                                                            have qq317 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq311)) qq316
                                                                            have qq318 := Cash.Proof.hadd _ _ _ _ _ qq297 qq317 (@Cash.Proof.both ℝ _ qq295 _ qq314 qq315 _ _ _ (@Cash.Proof.ajs ℝ _ qq295 qq314) (@Cash.Proof.aj ℝ _ _ qq315)
                                                                              (@Cash.Proof.aj ℝ _ _ _))
                                                                            have qq319 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ qq286 qq318 (@Cash.Proof.both ℝ _ qq283 qq284 _ _ _ _ _ (@Cash.Proof.right0 ℝ _ qq314 qq295 qq283 _ _
                                                                              (@Cash.Proof.aj ℝ _ qq283 qq314) (@Cash.Proof.aj ℝ _ _ qq295)) (@Cash.Proof.right1 ℝ _ _ qq315 qq284 _ _ (@Cash.Proof.ajs ℝ _ qq284 qq315)
                                                                              (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                                            have qq320 := @Cash.Proof.aLeaf ℝ qq5 qq230 (⟨0, 28, 0⟩) (⟨24, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                                                            let qq321 := Cash.Proof.leaf ⟨0, 4, 0⟩ qq230
                                                                            have qq322 := Cash.Proof.left1 _ _ _ _ _ qq320 (@Cash.Proof.aj ℝ qq5 qq227 qq321)
                                                                            let qq323 := Cash.Proof.node qq227 qq321
                                                                            have qq324 := Cash.Proof.left1 _ _ _ _ _ qq322 (@Cash.Proof.aj ℝ qq5 qq248 qq323)
                                                                            let qq325 := Cash.Proof.node qq248 qq323
                                                                            let qq326 := Cash.Proof.node qq315 qq284
                                                                            have qq327 := Cash.Proof.right0 _ _ _ _ _ qq324 (@Cash.Proof.aj ℝ qq5 qq325 qq326)
                                                                            let qq328 := Cash.Proof.node qq224 qq263
                                                                            let qq329 := Cash.Proof.node qq283 qq314
                                                                            let qq330 := Cash.Proof.node qq264 qq295
                                                                            have qq331 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq264 qq295) (@Cash.Proof.aj ℝ qq5 qq225 qq330)
                                                                            let qq332 := Cash.Proof.node qq328 qq329
                                                                            let qq333 := Cash.Proof.node qq225 qq330
                                                                            have qq334 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq328 qq329) qq331 (@Cash.Proof.aj ℝ qq5 qq332 qq333)
                                                                            let qq335 := Cash.Proof.node qq325 qq326
                                                                            have qq336 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq332 qq333) qq335
                                                                            have qq337 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ qq267 qq319 (Cash.Proof.both _ _ _ _ _ _ _ qq334 qq327 qq336)
                                                                            let qq338 := Cash.Proof.node (Cash.Proof.leaf ⟨855009367889733950953, 0, 318874⟩ Cash.Proof.eps) qq77
                                                                            have qq339 := @Cash.Proof.ajs ℝ qq5 (Cash.Proof.leaf ⟨0, 9868142065349600000, 2550⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq295
                                                                            let qq340 := Cash.Proof.node qq295 (Cash.Proof.leaf ⟨0, 9868142065349600000, 2550⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                            have qq341 := Cash.Proof.right1 _ _ _ _ _ qq339 (@Cash.Proof.aj ℝ qq5 qq264 qq340)
                                                                            let qq342 := Cash.Proof.node qq225 qq78
                                                                            let qq343 := Cash.Proof.node qq264 qq340
                                                                            have qq344 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ qq5 qq78 qq225) qq341 (@Cash.Proof.aj ℝ qq5 qq342 qq343)
                                                                            let qq345 := Cash.Proof.node qq338 qq332
                                                                            let qq346 := Cash.Proof.node qq342 qq343
                                                                            have qq347 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq338 qq332) qq344 (@Cash.Proof.aj ℝ qq5 qq345 qq346)
                                                                            have qq348 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq345 qq346) qq335
                                                                            have qq349 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ qq81 qq337 (Cash.Proof.right0 _ _ _ _ _ qq347 qq348)
                                                                            let qq351 := Cash.Proof.pre (Cash.L.Lg qq111) 1 Cash.Proof.eps
                                                                            let qq352 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq351
                                                                            let qq353 := Cash.Proof.pre (Cash.L.Lg qq113) 1 Cash.Proof.eps
                                                                            let qq354 := Cash.Proof.node (Cash.Proof.node qq352 qq89) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq353)
                                                                            have qq355 := @Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq113
                                                                            have qq356 := @Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq111
                                                                            let qq357 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq353
                                                                            have qq358 := Cash.Proof.left1 _ _ _ _ _ qq97 (@Cash.Proof.azr ℝ qq5 qq352)
                                                                            have qq359 := @Cash.Proof.cLeaf ℝ qq5 qq353 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            have qq360 := Cash.Proof.both _ _ _ _ _ _ _ qq358 qq359 (@Cash.Proof.azr ℝ qq5 qq352)
                                                                            have qq361 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq355 (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq87) qq356 qq197 (@Cash.Proof.ajs ℝ qq5 qq357 qq96) qq360
                                                                            have qq362 := @Cash.L.weaken ℝ _ qq111 1 3 rfl (Cash.L.refute _ _ qq199)
                                                                            have qq363 := fun (qq350 : Cash.L.D qq354 3) => Cash.L.orClash _ _ _ _ qq361 qq362 qq350
                                                                            have qq364 := @Cash.L.unpackD ℝ qq5 qq354 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq363)
                                                                            have qq365 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨28672, 0, 0⟩) (⟨0, 28672, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq353) rfl
                                                                            have qq366 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨28672, 0, 0⟩) (⟨28672, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq351) (@Eq.refl Bool true)
                                                                            have qq367 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨28672, 0, 0⟩) (⟨0, 28672, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq88) rfl
                                                                            let qq368 := Cash.Proof.leaf ⟨28672, 0, 0⟩ qq351
                                                                            let qq369 := Cash.Proof.leaf ⟨0, 28672, 0⟩ qq88
                                                                            have qq370 := Cash.Proof.mulL _ _ _ _ _ _ qq366 qq367 (@Cash.Proof.aj ℝ qq5 qq368 qq369)
                                                                            let qq371 := Cash.Proof.leaf ⟨0, 28672, 0⟩ qq353
                                                                            have qq372 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq368 qq369) qq371
                                                                            have qq373 := Cash.Proof.heqMul _ _ _ qq364 (Cash.Proof.mulL _ _ _ _ _ _ qq370 qq365 qq372)
                                                                            have qq374 := @Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq115
                                                                            have qq375 := @Cash.Proof.aLeaf ℝ qq5 qq257 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq376 := @Cash.Proof.cLeaf ℝ qq5 qq257 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            let qq377 := Cash.Proof.pre (Cash.L.Lg qq115) 1 Cash.Proof.eps
                                                                            let qq378 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq377
                                                                            have qq379 := Cash.Proof.left0 _ _ _ _ _ qq376 (@Cash.Proof.azl ℝ qq5 qq378)
                                                                            have qq380 := Cash.L.sqLinked _ _ _ _ _ _ qq253 qq374 qq189 qq375 qq379
                                                                            have qq381 := @Cash.Proof.cLeaf ℝ qq5 qq377 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq382 := Cash.Proof.both _ _ _ _ _ _ _ qq376 qq381 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq383 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq257) rfl
                                                                            have qq384 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq5 qq377) rfl
                                                                            let qq385 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq377
                                                                            have qq386 := Cash.Proof.mulL _ _ _ _ _ _ qq383 qq384 (@Cash.Proof.aj ℝ qq5 qq258 qq385)
                                                                            have qq387 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq5 (⟨1, 0, 1⟩) rfl) qq386 (Cash.L.negD _ _ 4 qq382 (Cash.L.packD _ _ qq380))
                                                                            have qq388 := @Cash.L.unpackD ℝ qq5 (Cash.Proof.node qq258 qq385) Cash.Proof.Kind.eq qq387
                                                                            have qq389 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 114688, 0⟩) (⟨0, 114688, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq257) rfl
                                                                            have qq390 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 114688, 0⟩) (⟨57344, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq377) rfl
                                                                            let qq391 := Cash.Proof.leaf ⟨0, 114688, 0⟩ qq257
                                                                            let qq392 := Cash.Proof.leaf ⟨57344, 0, 0⟩ qq377
                                                                            have qq393 := Cash.Proof.mulL _ _ _ _ _ _ qq389 qq390 (@Cash.Proof.aj ℝ qq5 qq391 qq392)
                                                                            have qq394 := @Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq123
                                                                            have qq395 := @Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq121
                                                                            let qq396 := Cash.Proof.pre (Cash.L.Lg qq123) 1 Cash.Proof.eps
                                                                            have qq397 := @Cash.Proof.aLeaf ℝ qq5 qq396 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq398 := @Cash.Proof.cLeaf ℝ qq5 qq396 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            let qq399 := Cash.Proof.pre (Cash.L.Lg qq121) 1 Cash.Proof.eps
                                                                            let qq400 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq399
                                                                            have qq401 := Cash.Proof.left1 _ _ _ _ _ qq398 (@Cash.Proof.azr ℝ qq5 qq400)
                                                                            have qq402 := Cash.L.sqLinked _ _ _ _ _ _ qq394 qq395 qq177 qq397 qq401
                                                                            have qq403 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨458752, 0, 0⟩) (⟨458752, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq399) (@Eq.refl Bool true)
                                                                            have qq404 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨458752, 0, 0⟩) (⟨0, 917504, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq396) (@Eq.refl Bool true)
                                                                            let qq405 := Cash.Proof.leaf ⟨458752, 0, 0⟩ qq399
                                                                            let qq406 := Cash.Proof.leaf ⟨0, 917504, 0⟩ qq396
                                                                            have qq407 := Cash.Proof.mulL _ _ _ _ _ _ qq403 qq404 (@Cash.Proof.aj ℝ qq5 qq405 qq406)
                                                                            have qq408 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq402)) qq407
                                                                            have qq409 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq388 qq393) qq408 (@Cash.Proof.right0 ℝ _ qq405 qq406 _ _ _
                                                                              (@Cash.Proof.left1 ℝ _ qq391 qq392 qq405 _ _ (@Cash.Proof.aj ℝ _ qq392 qq405) (@Cash.Proof.aj ℝ _ qq391 _)) (@Cash.Proof.aj ℝ _ _ qq406))
                                                                            have qq412 := fun (qq410 : Cash.L.D qq165 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq87) qq138 qq140 qq164 _ _ _ _
                                                                              (@Cash.L.topD ℝ qq5 qq87) qq142 qq160 qq410 rfl
                                                                            have qq413 := @Cash.L.unpackD ℝ qq5 qq165 Cash.Proof.Kind.ge (Cash.L.refute _ _ qq412)
                                                                            have qq414 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2800000, 0, 0⟩) (⟨2800000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq88) rfl
                                                                            have qq415 := Cash.Proof.mLeaf _ _ _ (⟨0, 6, 0⟩) (⟨2800000, 0, 0⟩) (⟨0, 16800000, 0⟩) qq54 rfl
                                                                            have qq416 := Cash.Proof.mulL _ _ _ _ _ _ qq414 qq415 (@Cash.Proof.aj ℝ _ _ _)
                                                                            have qq417 := @Cash.Proof.epsR ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                                            have qq418 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2800000, 0, 0⟩) (⟨0, 2800000, 0⟩) qq417 (@Eq.refl Bool true)
                                                                            let qq419 := Cash.Proof.leaf ⟨2800000, 0, 0⟩ qq88
                                                                            have qq420 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq419 (Cash.Proof.leaf ⟨0, 16800000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 2800000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                            have qq421 := Cash.Proof.hmul _ _ _ _ _ qq413 (@Cash.Proof.hpos ℝ qq5 (⟨2800000, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq416 qq418 qq420)
                                                                            have qq422 := @Cash.Proof.aLeaf ℝ qq5 qq277 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq423 := Cash.Proof.preB qq63 _ _ _ 6250 6250 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq424 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq423 rfl
                                                                            have qq425 := @Cash.Proof.cLeaf ℝ qq5 qq277 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq426 := @Cash.Proof.azl ℝ qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq68)
                                                                            have qq427 := Cash.L.sqLinked _ _ _ _ _ _ qq271 (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq64) qq424 qq422 (Cash.Proof.left0 _ _ _ _ _ qq425 qq426)
                                                                            have qq428 := @Cash.Proof.cLeaf ℝ qq5 qq68 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq429 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq277) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq68) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq277) (Cash.Proof.leaf
                                                                              ⟨0, 1, 0⟩ qq68) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq425 qq428 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq430 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq277) rfl
                                                                            have qq431 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq5 qq68) rfl
                                                                            let qq432 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq68
                                                                            have qq433 := Cash.Proof.mulL _ _ _ _ _ _ qq430 qq431 (@Cash.Proof.aj ℝ qq5 qq278 qq432)
                                                                            have qq434 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq5 (⟨1, 0, 1⟩) rfl) qq433 (Cash.L.negD _ _ 4 qq429 (Cash.L.packD _ _ qq427))
                                                                            have qq435 := @Cash.L.unpackD ℝ qq5 (Cash.Proof.node qq278 qq432) Cash.Proof.Kind.eq qq434
                                                                            have qq436 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 448, 0⟩) (⟨0, 448, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq277) rfl
                                                                            have qq437 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 448, 0⟩) (⟨224, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq68) rfl
                                                                            let qq438 := Cash.Proof.leaf ⟨0, 448, 0⟩ qq277
                                                                            let qq439 := Cash.Proof.leaf ⟨224, 0, 0⟩ qq68
                                                                            have qq440 := Cash.Proof.mulL _ _ _ _ _ _ qq436 qq437 (@Cash.Proof.aj ℝ qq5 qq438 qq439)
                                                                            let qq441 := Cash.Proof.node qq419 qq439
                                                                            have qq442 := @Cash.Proof.aj ℝ qq5 qq441 (Cash.Proof.leaf ⟨0, 16800000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                            have qq443 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq419 qq439) qq442
                                                                            let qq444 := Cash.Proof.node qq441 (Cash.Proof.leaf ⟨0, 16800000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                            have qq445 := Cash.Proof.right1 _ _ _ _ _ qq443 (@Cash.Proof.aj ℝ qq5 qq438 qq444)
                                                                            have qq446 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq438 qq444) (Cash.Proof.leaf ⟨0, 2800000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                            have qq447 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ qq421 (Cash.Proof.heqMul _ _ _ qq435 qq440) (Cash.Proof.left0 _ _ _ _ _ qq445 qq446)
                                                                            let qq448 := Cash.Proof.node qq392 qq405
                                                                            let qq449 := Cash.Proof.node qq448 qq441
                                                                            have qq450 := @Cash.Proof.aj ℝ qq5 qq449 (Cash.Proof.leaf ⟨0, 16800000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                            have qq451 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq448 qq441) qq450
                                                                            let qq452 := Cash.Proof.node qq391 qq438
                                                                            let qq453 := Cash.Proof.node qq449 (Cash.Proof.leaf ⟨0, 16800000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                            have qq454 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq391 qq438) qq451 (@Cash.Proof.aj ℝ qq5 qq452 qq453)
                                                                            have qq455 := @Cash.Proof.aj ℝ qq5 qq406 (Cash.Proof.leaf ⟨0, 2800000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                            have qq456 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq452 qq453) (Cash.Proof.node qq406 (Cash.Proof.leaf ⟨0, 2800000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                                                            have qq457 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ qq409 qq447 (Cash.Proof.both _ _ _ _ _ _ _ qq454 qq455 qq456)
                                                                            have qq458 := @Cash.Proof.aLeaf ℝ qq5 qq88 (⟨0, 28672, 0⟩) (⟨2800000, 0, 0⟩) (⟨2771328, 0, 0⟩) rfl
                                                                            let qq459 := Cash.Proof.leaf ⟨2771328, 0, 0⟩ qq88
                                                                            have qq460 := Cash.Proof.right0 _ _ _ _ _ qq458 (@Cash.Proof.aj ℝ qq5 qq459 qq439)
                                                                            let qq461 := Cash.Proof.node qq459 qq439
                                                                            have qq462 := Cash.Proof.right1 _ _ _ _ _ qq460 (@Cash.Proof.aj ℝ qq5 qq448 qq461)
                                                                            let qq463 := Cash.Proof.node qq448 qq461
                                                                            have qq464 := Cash.Proof.left1 _ _ _ _ _ qq462 (@Cash.Proof.aj ℝ qq5 qq368 qq463)
                                                                            let qq465 := Cash.Proof.node qq368 qq463
                                                                            have qq466 := @Cash.Proof.aj ℝ qq5 qq465 (Cash.Proof.leaf ⟨0, 16800000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                            let qq467 := Cash.Proof.node qq465 (Cash.Proof.leaf ⟨0, 16800000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                            have qq468 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq464 qq466) (@Cash.Proof.aj ℝ qq5 qq452 qq467)
                                                                            have qq469 := @Cash.Proof.aj ℝ qq5 qq371 (Cash.Proof.leaf ⟨0, 2800000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                            let qq470 := Cash.Proof.node qq371 (Cash.Proof.leaf ⟨0, 2800000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                            have qq471 := Cash.Proof.right1 _ _ _ _ _ qq469 (@Cash.Proof.aj ℝ qq5 qq406 qq470)
                                                                            have qq472 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq452 qq467) (Cash.Proof.node qq406 qq470)
                                                                            have qq473 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq373 qq457 (Cash.Proof.both _ _ _ _ _ _ _ qq468 qq471 qq472)
                                                                            let qq475 := Cash.Proof.pre (Cash.L.Lg qq107) 1 Cash.Proof.eps
                                                                            let qq476 := Cash.Proof.pre (Cash.L.Lg qq109) 1 Cash.Proof.eps
                                                                            let qq477 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq476
                                                                            let qq478 := Cash.Proof.node (Cash.Proof.node qq96 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq475)) qq477
                                                                            have qq479 := @Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq109
                                                                            have qq480 := @Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq107
                                                                            have qq481 := @Cash.Proof.cLeaf ℝ qq5 qq476 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            let qq482 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq475
                                                                            have qq483 := Cash.Proof.left0 _ _ _ _ _ qq97 (@Cash.Proof.azl ℝ qq5 qq482)
                                                                            have qq484 := Cash.Proof.both _ _ _ _ _ _ _ qq483 qq481 (@Cash.Proof.azr ℝ qq5 qq482)
                                                                            have qq485 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq479 (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq87) qq480 qq205 (@Cash.Proof.ajs ℝ qq5 qq477 qq96) qq484
                                                                            have qq486 := @Cash.L.weaken ℝ _ qq107 1 3 rfl (Cash.L.refute _ _ qq207)
                                                                            have qq487 := @Cash.Proof.cLeaf ℝ qq5 qq476 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq488 := @Cash.Proof.cLeaf ℝ qq5 qq88 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq489 := @Cash.Proof.cLeaf ℝ qq5 qq475 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            have qq490 := Cash.Proof.both _ _ _ _ _ _ _ qq488 qq489 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq491 := Cash.Proof.both _ _ _ _ _ _ _ qq490 qq487 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq493 := fun (qq474 : Cash.L.D qq478 3) => Cash.L.orClash _ _ _ _ qq485 qq486 (Cash.L.negD _ _ _ qq491 qq474)
                                                                            have qq494 := @Cash.L.unpackD ℝ qq5 qq478 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq493)
                                                                            have qq495 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 14336, 0⟩) (⟨0, 14336, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq476) rfl
                                                                            have qq496 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 14336, 0⟩) (⟨0, 14336, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq88) rfl
                                                                            have qq497 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 14336, 0⟩) (⟨14336, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq475) rfl
                                                                            have qq498 := Cash.Proof.mulL _ _ _ _ _ _ qq496 qq497 (@Cash.Proof.aj ℝ _ _ _)
                                                                            let qq499 := Cash.Proof.leaf ⟨0, 14336, 0⟩ qq88
                                                                            let qq500 := Cash.Proof.leaf ⟨14336, 0, 0⟩ qq475
                                                                            let qq501 := Cash.Proof.leaf ⟨0, 14336, 0⟩ qq476
                                                                            have qq502 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq499 qq500) qq501
                                                                            have qq503 := Cash.Proof.heqMul _ _ _ qq494 (Cash.Proof.mulL _ _ _ _ _ _ qq498 qq495 qq502)
                                                                            have qq504 := @Cash.Proof.aLeaf ℝ qq5 qq399 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq505 := @Cash.Proof.cLeaf ℝ qq5 qq399 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq506 := @Cash.Proof.azl ℝ qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq254)
                                                                            have qq507 := Cash.L.sqLinked _ _ _ _ _ _ qq395 qq252 qq181 qq504 (Cash.Proof.left0 _ _ _ _ _ qq505 qq506)
                                                                            have qq508 := @Cash.Proof.cLeaf ℝ qq5 qq254 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq509 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq399) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq254) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq399) (Cash.Proof.leaf
                                                                              ⟨0, 1, 0⟩ qq254) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq505 qq508 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq510 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq399) rfl
                                                                            have qq511 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq5 qq254) rfl
                                                                            let qq512 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq254
                                                                            have qq513 := Cash.Proof.mulL _ _ _ _ _ _ qq510 qq511 (@Cash.Proof.aj ℝ qq5 qq400 qq512)
                                                                            have qq514 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq5 (⟨1, 0, 1⟩) rfl) qq513 (Cash.L.negD _ _ 4 qq509 (Cash.L.packD _ _ qq507))
                                                                            have qq515 := @Cash.L.unpackD ℝ qq5 (Cash.Proof.node qq400 qq512) Cash.Proof.Kind.eq qq514
                                                                            have qq516 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 458752, 0⟩) (⟨0, 458752, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq399) rfl
                                                                            have qq517 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 458752, 0⟩) (⟨229376, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq254) rfl
                                                                            let qq518 := Cash.Proof.leaf ⟨0, 458752, 0⟩ qq399
                                                                            let qq519 := Cash.Proof.leaf ⟨229376, 0, 0⟩ qq254
                                                                            have qq520 := Cash.Proof.mulL _ _ _ _ _ _ qq516 qq517 (@Cash.Proof.aj ℝ qq5 qq518 qq519)
                                                                            let qq521 := Cash.Proof.pre (Cash.L.Lg qq28) 1 Cash.Proof.eps
                                                                            have qq522 := @Cash.Proof.aLeaf ℝ qq5 qq521 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq523 := @Cash.Proof.cLeaf ℝ qq5 qq521 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            let qq524 := Cash.Proof.pre (Cash.L.Lg qq15) 1 Cash.Proof.eps
                                                                            have qq525 := @Cash.Proof.azl ℝ qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq524)
                                                                            have qq526 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq28) (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq15) qq41 qq522
                                                                              (Cash.Proof.left0 _ _ _ _ _ qq523 qq525)
                                                                            have qq527 := @Cash.Proof.cLeaf ℝ qq5 qq524 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            let qq528 := Cash.Proof.leaf ⟨2, 0, 0⟩ qq521
                                                                            let qq529 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq524
                                                                            have qq530 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq521) (Cash.Proof.leaf
                                                                              ⟨1, 0, 0⟩ qq524) qq528 qq529 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq523 qq527 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq531 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq521) (@Eq.refl Bool true)
                                                                            have qq532 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq5 qq524) (@Eq.refl Bool true)
                                                                            let qq533 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq521
                                                                            let qq534 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq524
                                                                            have qq535 := Cash.Proof.mulL _ _ _ _ _ _ qq531 qq532 (@Cash.Proof.aj ℝ qq5 qq533 qq534)
                                                                            have qq536 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq5 (⟨1, 0, 1⟩) rfl) qq535 (Cash.L.negD _ _ 4 qq530 (Cash.L.packD _ _ qq526))
                                                                            have qq537 := @Cash.L.unpackD ℝ qq5 (Cash.Proof.node qq533 qq534) Cash.Proof.Kind.eq qq536
                                                                            have qq538 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq521) rfl
                                                                            have qq539 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq524) rfl
                                                                            have qq540 := @Cash.Proof.mulL ℝ _ qq533 qq534 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) qq528 qq529 (Cash.Proof.node qq528 qq529) qq538 qq539
                                                                              (@Cash.Proof.aj ℝ qq5 qq528 qq529)
                                                                            have qq541 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq515 qq520) (Cash.Proof.heqMul _ _ _ qq537 qq540) (@Cash.Proof.right1 ℝ _ qq528 qq529 _ _ _
                                                                              (@Cash.Proof.left1 ℝ _ qq518 qq519 qq529 _ _ (@Cash.Proof.aj ℝ _ qq519 qq529) (@Cash.Proof.aj ℝ _ qq518 _)) (@Cash.Proof.aj ℝ _ qq528 _))
                                                                            let qq542 := Cash.Proof.node qq519 qq529
                                                                            let qq543 := Cash.Proof.node qq518 qq499
                                                                            let qq544 := Cash.Proof.node qq500 qq542
                                                                            have qq545 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ qq5 qq499 qq518) (@Cash.Proof.aj ℝ qq5 qq500 qq542) (@Cash.Proof.aj ℝ qq5 qq543 qq544)
                                                                            let qq546 := Cash.Proof.node qq543 qq544
                                                                            have qq547 := Cash.Proof.right1 _ _ _ _ _ qq545 (@Cash.Proof.aj ℝ qq5 qq528 qq546)
                                                                            have qq548 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq528 qq546) qq501
                                                                            have qq549 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ qq503 qq541 (Cash.Proof.left0 _ _ _ _ _ qq547 qq548)
                                                                            let qq551 := Cash.Proof.pre qq3 20 Cash.Proof.eps
                                                                            let qq552 := Cash.Proof.pre qq4 1 qq551
                                                                            let qq553 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq552
                                                                            let qq554 := Cash.Proof.pre (Cash.L.Lg qq553) 1 Cash.Proof.eps
                                                                            let qq555 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq554
                                                                            let qq556 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq551
                                                                            let qq557 := Cash.Proof.pre (Cash.L.Lg qq556) 1 Cash.Proof.eps
                                                                            let qq558 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq557
                                                                            let qq559 := Cash.Proof.pre (Real.log qq4) 1 Cash.Proof.eps
                                                                            let qq560 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq559
                                                                            let qq561 := Cash.Proof.node (Cash.Proof.node qq555 qq558) qq560
                                                                            have qq562 := @Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq556
                                                                            have qq563 := @Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq553
                                                                            have qq564 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ qq5 qq4) (@Cash.Proof.normAtom ℝ qq5 (Real.log qq4))
                                                                            have qq565 := Cash.Proof.preL qq4 _ _ _ 1 (@Cash.Proof.epsL ℝ qq5 qq551)
                                                                            have qq566 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq565 rfl
                                                                            let qq567 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq559
                                                                            let qq568 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq557
                                                                            have qq569 := @Cash.Proof.cLeaf ℝ qq5 qq557 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            have qq570 := @Cash.Proof.left1 ℝ _ qq555 qq558 qq568 Cash.Proof.z qq555 qq569 (@Cash.Proof.azr ℝ qq5 qq555)
                                                                            have qq571 := @Cash.Proof.cLeaf ℝ qq5 qq559 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            have qq572 := @Cash.Proof.both ℝ _ (Cash.Proof.node qq555 qq558) qq560 qq568 qq567 qq555 Cash.Proof.z qq555 qq570 qq571 (@Cash.Proof.azr ℝ qq5 qq555)
                                                                            have qq573 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq564 qq562 qq563 qq566 (@Cash.Proof.ajs ℝ qq5 qq567 qq568) qq572
                                                                            have qq575 := And.right (And.right (And.right (Dial.geo t.toDial)))
                                                                            have qq576 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ qq4 _ _ _ _ (@Cash.Proof.normAtom ℝ qq5 qq4) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                                              (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (And.right (And.right (And.right qq575)))
                                                                            let qq579 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 10 Cash.Proof.eps)
                                                                            let qq581 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 5 Cash.Proof.eps)
                                                                            have qq582 := Cash.Proof.preB qq3 _ _ _ 4 1 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq583 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq582 rfl
                                                                            have qq585 := fun (qq580 : Cash.L.D qq581 6) => Cash.L.Product.conflict _ _ _ qq583 _ 1 _ (Cash.L.refute _ _ qq39) (Cash.L.packD _ _ qq31) qq580
                                                                              (@Eq.refl Bool true)
                                                                            have qq586 := Cash.Proof.preB qq3 _ _ _ 5 5 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq587 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq586 rfl
                                                                            have qq589 := fun (qq578 : Cash.L.D qq579 6) => Cash.L.Product.conflict _ _ _ qq587 _ _ _ (Cash.L.refute _ _ qq585) (Cash.L.refute _ _ qq585) qq578
                                                                              (@Eq.refl Bool true)
                                                                            have qq590 := Cash.Proof.preB qq3 _ _ _ 10 10 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq591 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq590 rfl
                                                                            have qq593 := fun (qq577 : Cash.L.D qq556 6) => Cash.L.Product.conflict _ _ _ qq591 _ _ _ (Cash.L.refute _ _ qq589) (Cash.L.refute _ _ qq589) qq577
                                                                              (@Eq.refl Bool true)
                                                                            have qq595 := fun (qq574 : Cash.L.D qq553 6) => Cash.L.Product.conflict _ _ _ qq566 1 _ _ (Cash.L.packD _ _ qq576) (Cash.L.refute _ _ qq593) qq574 rfl
                                                                            have qq596 := @Cash.L.weaken ℝ _ qq553 1 3 rfl (Cash.L.refute _ _ qq595)
                                                                            have qq597 := fun (qq550 : Cash.L.D qq561 3) => Cash.L.orClash _ _ _ _ qq573 qq596 qq550
                                                                            have qq598 := @Cash.L.unpackD ℝ qq5 qq561 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq597)
                                                                            have qq599 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq559) (@Eq.refl Bool true)
                                                                            have qq600 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq554) rfl
                                                                            have qq601 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq557) (@Eq.refl Bool true)
                                                                            let qq602 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq554
                                                                            have qq603 := Cash.Proof.mulL _ _ _ _ _ _ qq600 qq601 (@Cash.Proof.aj ℝ qq5 qq602 qq568)
                                                                            have qq604 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq602 qq568) qq567
                                                                            have qq605 := Cash.Proof.heqMul _ _ _ qq598 (Cash.Proof.mulL _ _ _ _ _ _ qq603 qq599 qq604)
                                                                            have qq606 := @Cash.Proof.aLeaf ℝ qq5 qq290 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq607 := @Cash.Proof.cLeaf ℝ qq5 qq290 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq608 := @Cash.Proof.left1 ℝ _ qq533 (Cash.Proof.leaf ⟨0, 2, 0⟩ qq290) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq290) Cash.Proof.z qq533 qq607 (@Cash.Proof.azr ℝ qq5 qq533)
                                                                            have qq609 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq30) (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq28) qq37 qq606 qq608
                                                                            have qq610 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 6, 0⟩) (⟨0, 6, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq521) rfl
                                                                            have qq611 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 6, 0⟩) (⟨12, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq290) rfl
                                                                            let qq612 := Cash.Proof.leaf ⟨12, 0, 0⟩ qq290
                                                                            have qq613 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.leaf ⟨0, 6, 0⟩ qq521) qq612
                                                                            have qq614 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq609)) (Cash.Proof.mulL _ _ _ _ _ _ qq610 qq611 qq613)
                                                                            have qq615 := Cash.Proof.hadd _ _ _ _ _ qq605 qq614 (@Cash.Proof.left0 ℝ _ _ qq567 _ _ _ (@Cash.Proof.both ℝ _ qq602 qq568 _ qq612 _ _ _
                                                                              (@Cash.Proof.ajs ℝ _ qq602 _) (@Cash.Proof.aj ℝ _ qq568 qq612) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ qq567))
                                                                            have qq616 := @Cash.Proof.hpos ℝ qq5 (⟨50000000, 0, 34657358⟩) rfl
                                                                            have qq617 := @Cash.Proof.cLeaf ℝ qq5 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                                                            have qq618 := @Cash.Proof.azl ℝ qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                            have qq619 := Cash.L.log2Lower _ _ qq49 (Cash.Proof.left0 _ _ _ _ _ qq617 qq618)
                                                                            have qq620 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq621 := Cash.Proof.both _ _ _ _ _ _ _ qq617 qq620 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq622 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps) rfl
                                                                            have qq623 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) qq54 rfl
                                                                            have qq624 := Cash.Proof.mulL _ _ _ _ _ _ qq622 qq623 (@Cash.Proof.aj ℝ _ _ _)
                                                                            have qq625 := Cash.L.posScaleD _ _ _ 2 qq616 qq624 (Cash.L.negD _ _ 1 qq621 (Cash.L.packD _ _ qq619))
                                                                            have qq626 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩)
                                                                              (⟨50000000, 0, 34657358⟩) rfl
                                                                            have qq627 := Cash.Proof.both _ _ _ _ _ _ _ qq23 qq626 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq628 := @Cash.L.unpackD ℝ qq5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg
                                                                              (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ qq627 qq625)
                                                                            have qq629 := @Cash.Proof.hpos ℝ qq5 (⟨855009367889734269828, 0, 318874⟩) rfl
                                                                            have qq630 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨855009367889734269828, 0, 318874⟩) (⟨0, 855009367889734269828, 318874⟩)
                                                                              (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps) rfl
                                                                            have qq631 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨855009367889734269828, 0, 318874⟩) (⟨9868142207716800000, 0, 2550⟩) qq54 rfl
                                                                            have qq632 := Cash.Proof.mulL _ _ _ _ _ _ qq630 qq631 (@Cash.Proof.aj ℝ _ _ _)
                                                                            have qq633 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ qq615 (Cash.Proof.hmul _ _ _ _ _ qq628 qq629 qq632) (@Cash.Proof.left0 ℝ _ _ qq567 _ _ _
                                                                              (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ qq567))
                                                                            have qq634 := @Cash.Proof.aLeaf ℝ qq5 qq521 (⟨2, 0, 0⟩) (⟨0, 6, 0⟩) (⟨0, 4, 0⟩) rfl
                                                                            let qq635 := Cash.Proof.leaf ⟨0, 4, 0⟩ qq521
                                                                            have qq636 := Cash.Proof.right0 _ _ _ _ _ qq634 (@Cash.Proof.aj ℝ qq5 qq635 qq602)
                                                                            let qq637 := Cash.Proof.node qq635 qq602
                                                                            have qq638 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.leaf ⟨0, 855009367889734269828, 318874⟩ Cash.Proof.eps) qq637
                                                                            let qq639 := Cash.Proof.node qq568 qq612
                                                                            let qq640 := Cash.Proof.node qq639 (Cash.Proof.leaf ⟨9868142207716800000, 0, 2550⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                            let qq641 := Cash.Proof.node qq544 qq640
                                                                            have qq642 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq544 qq640) (@Cash.Proof.aj ℝ qq5 qq543 qq641)
                                                                            let qq643 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 855009367889734269828, 318874⟩ Cash.Proof.eps) qq637
                                                                            let qq644 := Cash.Proof.node qq543 qq641
                                                                            have qq645 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq636 qq638) qq642 (@Cash.Proof.aj ℝ qq5 qq643 qq644)
                                                                            let qq646 := Cash.Proof.node qq567 qq501
                                                                            have qq647 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq643 qq644) qq646
                                                                            have qq648 := Cash.Proof.both _ _ _ _ _ _ _ qq645 (@Cash.Proof.ajs ℝ qq5 qq501 qq567) qq647
                                                                            have qq649 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ qq549 qq633 qq648
                                                                            have qq650 := @Cash.Proof.cLeaf ℝ qq5 qq399 (⟨458752, 0, 0⟩) (⟨0, 458752, 0⟩) rfl
                                                                            have qq651 := @Cash.Proof.left1 ℝ _ qq392 qq405 qq518 Cash.Proof.z qq392 qq650 (@Cash.Proof.azr ℝ qq5 qq392)
                                                                            have qq652 := @Cash.Proof.aLeaf ℝ qq5 qq88 (⟨2771328, 0, 0⟩) (⟨0, 14336, 0⟩) (⟨2756992, 0, 0⟩) rfl
                                                                            let qq653 := Cash.Proof.leaf ⟨2756992, 0, 0⟩ qq88
                                                                            have qq654 := Cash.Proof.left0 _ _ _ _ _ qq652 (@Cash.Proof.aj ℝ qq5 qq653 qq439)
                                                                            let qq655 := Cash.Proof.node qq653 qq439
                                                                            have qq656 := Cash.Proof.both _ _ _ _ _ _ _ qq651 qq654 (@Cash.Proof.aj ℝ qq5 qq392 qq655)
                                                                            let qq657 := Cash.Proof.node qq392 qq655
                                                                            have qq658 := Cash.Proof.left1 _ _ _ _ _ qq656 (@Cash.Proof.aj ℝ qq5 qq368 qq657)
                                                                            have qq659 := @Cash.Proof.aLeaf ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 16800000, 0⟩)
                                                                              (⟨9868142207716800000, 0, 2550⟩) (⟨9868142164860000000, 0, 2550⟩) rfl
                                                                            have qq660 := @Cash.Proof.aj ℝ qq5 qq639 (Cash.Proof.leaf ⟨9868142164860000000, 0, 2550⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                            let qq661 := Cash.Proof.node qq639 (Cash.Proof.leaf ⟨9868142164860000000, 0, 2550⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                            have qq662 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq659 qq660) (@Cash.Proof.aj ℝ qq5 qq544 qq661)
                                                                            let qq663 := Cash.Proof.node qq368 qq657
                                                                            let qq664 := Cash.Proof.node qq544 qq661
                                                                            have qq665 := Cash.Proof.both _ _ _ _ _ _ _ qq658 qq662 (@Cash.Proof.aj ℝ qq5 qq663 qq664)
                                                                            let qq666 := Cash.Proof.node qq635 qq391
                                                                            let qq667 := Cash.Proof.node qq438 qq602
                                                                            have qq668 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ qq5 qq391 qq635) (@Cash.Proof.aj ℝ qq5 qq438 qq602) (@Cash.Proof.aj ℝ qq5 qq666 qq667)
                                                                            let qq669 := Cash.Proof.node qq666 qq667
                                                                            have qq670 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.leaf ⟨0, 855009367889734269828, 318874⟩ Cash.Proof.eps) qq669
                                                                            let qq671 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 855009367889734269828, 318874⟩ Cash.Proof.eps) qq669
                                                                            let qq672 := Cash.Proof.node qq663 qq664
                                                                            have qq673 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq668 qq670) qq665 (@Cash.Proof.aj ℝ qq5 qq671 qq672)
                                                                            let qq674 := Cash.Proof.node qq646 qq406
                                                                            have qq675 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq5 qq406 qq646) (@Cash.Proof.aj ℝ qq5 qq674 qq470)
                                                                            have qq676 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq671 qq672) (Cash.Proof.node qq674 qq470)
                                                                            have qq677 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq473 qq649 (Cash.Proof.both _ _ _ _ _ _ _ qq673 qq675 qq676)
                                                                            have qq678 := @Cash.Proof.aLeaf ℝ qq5 Cash.Proof.eps (⟨855009367889733950953, 0, 318874⟩) (⟨0, 855009367889734269828, 318874⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq679 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq77
                                                                            have qq680 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨855009367889733950953, 0, 318874⟩ Cash.Proof.eps) qq77 (Cash.Proof.leaf
                                                                              ⟨0, 855009367889734269828, 318874⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf
                                                                              ⟨0, 1, 0⟩ Cash.Proof.eps) qq77) qq678 qq679
                                                                            have qq681 := @Cash.Proof.cLeaf ℝ qq5 qq257 (⟨114688, 0, 0⟩) (⟨0, 114688, 0⟩) rfl
                                                                            let qq682 := Cash.Proof.node qq224 qq635
                                                                            have qq683 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq224 qq635) qq681 (@Cash.Proof.azr ℝ qq5 qq682)
                                                                            have qq684 := @Cash.Proof.cLeaf ℝ qq5 qq277 (⟨448, 0, 0⟩) (⟨0, 448, 0⟩) rfl
                                                                            let qq685 := Cash.Proof.node qq602 qq314
                                                                            have qq686 := Cash.Proof.both _ _ _ _ _ _ _ qq684 (@Cash.Proof.ajs ℝ qq5 qq314 qq602) (@Cash.Proof.azl ℝ qq5 qq685)
                                                                            have qq687 := Cash.Proof.both _ _ _ _ _ _ _ qq683 qq686 (@Cash.Proof.aj ℝ qq5 qq682 qq685)
                                                                            have qq688 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq77) (Cash.Proof.node qq682 qq685)
                                                                            have qq689 := @Cash.Proof.aLeaf ℝ qq5 qq88 (⟨0, 3584, 0⟩) (⟨2756992, 0, 0⟩) (⟨2753408, 0, 0⟩) rfl
                                                                            have qq690 := @Cash.Proof.cLeaf ℝ qq5 qq68 (⟨0, 224, 0⟩) (⟨224, 0, 0⟩) rfl
                                                                            let qq691 := Cash.Proof.leaf ⟨2753408, 0, 0⟩ qq88
                                                                            have qq692 := Cash.Proof.both _ _ _ _ _ _ _ qq689 qq690 (@Cash.Proof.azr ℝ qq5 qq691)
                                                                            have qq693 := Cash.Proof.right1 _ _ _ _ _ qq692 (@Cash.Proof.aj ℝ qq5 qq392 qq691)
                                                                            have qq694 := @Cash.Proof.aj ℝ qq5 qq368 (Cash.Proof.node qq392 qq691)
                                                                            have qq695 := @Cash.Proof.cLeaf ℝ qq5 qq254 (⟨0, 229376, 0⟩) (⟨229376, 0, 0⟩) rfl
                                                                            have qq696 := @Cash.Proof.right0 ℝ _ qq519 qq529 qq264 Cash.Proof.z qq529 qq695 (@Cash.Proof.azl ℝ qq5 qq529)
                                                                            have qq697 := @Cash.Proof.right1 ℝ _ qq500 qq542 qq264 qq529 (Cash.Proof.node qq500 qq529) qq696 (@Cash.Proof.aj ℝ qq5 qq500 qq529)
                                                                            have qq698 := @Cash.Proof.cLeaf ℝ qq5 qq290 (⟨0, 12, 0⟩) (⟨12, 0, 0⟩) rfl
                                                                            have qq699 := @Cash.Proof.right1 ℝ _ qq568 qq612 qq295 Cash.Proof.z qq568 qq698 (@Cash.Proof.azr ℝ qq5 qq568)
                                                                            have qq700 := @Cash.Proof.aLeaf ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 9868142065349600000, 2550⟩)
                                                                              (⟨9868142164860000000, 0, 2550⟩) (⟨99510400000, 0, 2550⟩) rfl
                                                                            have qq701 := @Cash.Proof.aj ℝ qq5 qq568 (Cash.Proof.leaf ⟨99510400000, 0, 2550⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                            have qq702 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq500 qq529) (Cash.Proof.node qq568 (Cash.Proof.leaf ⟨99510400000, 0, 2550⟩ (Cash.Proof.pre (Cash.L.Lg
                                                                              (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                                                            have qq703 := Cash.Proof.both _ _ _ _ _ _ _ qq697 (Cash.Proof.both _ _ _ _ _ _ _ qq699 qq700 qq701) qq702
                                                                            have qq704 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq693 qq694) qq703 (@Cash.Proof.aj ℝ _ _ _)
                                                                            have qq705 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ qq680 qq687 qq688) qq704 (@Cash.Proof.aj ℝ _ _ _)
                                                                            let qq706 := Cash.Proof.node qq406 qq248
                                                                            have qq707 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq5 qq248 qq406) (@Cash.Proof.aj ℝ qq5 qq706 qq323)
                                                                            let qq708 := Cash.Proof.node qq706 qq323
                                                                            have qq709 := Cash.Proof.right1 _ _ _ _ _ qq707 (@Cash.Proof.aj ℝ qq5 qq646 qq708)
                                                                            have qq710 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq646 qq708) (Cash.Proof.node qq470 qq326)
                                                                            have qq711 := Cash.Proof.both _ _ _ _ _ _ _ qq709 (@Cash.Proof.ajs ℝ qq5 qq326 qq470) qq710
                                                                            have qq712 := Cash.Proof.both _ _ _ _ _ _ _ qq705 qq711 (@Cash.Proof.aj ℝ _ _ _)
                                                                            have qq713 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq349 qq677 qq712
                                                                            let qq715 := Cash.Proof.pre qq4 1 (Cash.Proof.pre qq3 28 Cash.Proof.eps)
                                                                            let qq716 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq715
                                                                            let qq717 := Cash.Proof.node qq716 qq553
                                                                            let qq718 := Cash.Proof.pre (Cash.L.Lg qq717) 1 Cash.Proof.eps
                                                                            let qq719 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq718
                                                                            let qq720 := Cash.Proof.node qq719 qq560
                                                                            have qq721 := @Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq717
                                                                            have qq722 := Cash.Proof.left1 _ _ _ _ _ qq571 (@Cash.Proof.azr ℝ qq5 qq719)
                                                                            have qq723 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.powDouble ℝ _ qq3 1 _ qq30 (@Cash.Proof.normPowOne ℝ _ qq3 _ (@Cash.Proof.normAtom ℝ qq5 qq3)) qq33) qq37
                                                                            have qq724 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq15
                                                                            have qq725 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normOne ℝ qq5) (Cash.Proof.powDouble _ _ _ _ qq723 qq41) qq724
                                                                            have qq726 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.powSucc ℝ _ qq3 4 qq28 _ qq581 qq723 (@Cash.Proof.normAtom ℝ qq5 qq3) qq583) qq587
                                                                            have qq727 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq5 qq4) (Cash.Proof.powDouble _ _ _ _ qq726 qq591) qq566
                                                                            have qq728 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq5 qq552) (@Eq.refl Bool true)
                                                                            have qq729 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preR ℝ _ qq4 qq6 qq551 _ 1 (@Cash.Proof.preB ℝ _ qq3 _ _ _ 8 20
                                                                              (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps))) rfl
                                                                            have qq730 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq15 qq553 qq553 qq716 qq717 qq728 qq729 (@Cash.Proof.ajs ℝ qq5 qq553 qq716)
                                                                            let qq731 := Cash.Proof.pre qq4 1 Cash.Proof.eps
                                                                            have qq732 := @Cash.Proof.cLeaf ℝ qq5 qq731 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq733 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq5 qq4) qq732
                                                                            have qq734 := @Cash.Proof.ajs ℝ qq5 qq717 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq731)
                                                                            have qq735 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ qq725 qq727 qq730) qq733 qq734
                                                                            have qq737 := @Cash.Proof.cLeaf ℝ qq5 qq731 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            have qq738 := @Cash.Proof.cLeaf ℝ qq5 qq715 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq739 := @Cash.Proof.cLeaf ℝ qq5 qq552 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq740 := @Cash.Proof.both ℝ _ qq716 qq553 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq715) (Cash.Proof.leaf
                                                                              ⟨0, 1, 0⟩ qq552) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq738 qq739 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq741 := Cash.Proof.both _ _ _ _ _ _ _ qq737 qq740 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq742 := @Cash.Proof.cLeaf ℝ qq5 qq715 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            have qq743 := @Cash.Proof.cLeaf ℝ qq5 qq552 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            have qq744 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ qq715) (Cash.Proof.leaf
                                                                              ⟨0, 1, 0⟩ qq552) qq716 qq553 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq742 qq743 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq745 := Cash.Proof.both _ _ _ _ _ _ _ qq732 qq744 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq747 := Cash.Proof.left0 _ _ _ _ _ qq737 (@Cash.Proof.azl ℝ qq5 qq717)
                                                                            have qq751 := @Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq125
                                                                            have qq752 := @Cash.Proof.aLeaf ℝ qq5 qq88 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq753 := @Cash.Proof.cLeaf ℝ qq5 qq88 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            let qq754 := Cash.Proof.pre (Cash.L.Lg qq125) 1 Cash.Proof.eps
                                                                            let qq755 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq754
                                                                            have qq756 := Cash.Proof.left0 _ _ _ _ _ qq753 (@Cash.Proof.azl ℝ qq5 qq755)
                                                                            have qq757 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq87) qq751 qq169 qq752 qq756
                                                                            have qq758 := @Cash.Proof.cLeaf ℝ qq5 qq754 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq759 := Cash.Proof.both _ _ _ _ _ _ _ qq753 qq758 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq760 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq88) rfl
                                                                            have qq761 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq5 qq754) rfl
                                                                            have qq762 := Cash.Proof.mulL _ _ _ _ _ _ qq760 qq761 (@Cash.Proof.aj ℝ _ qq96 _)
                                                                            have qq763 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq5 (⟨1, 0, 1⟩) rfl) qq762 (Cash.L.negD _ _ 4 qq759 (Cash.L.packD _ _ qq757))
                                                                            have qq764 := @Cash.L.unpackD ℝ qq5 (Cash.Proof.node qq96 (Cash.Proof.leaf ⟨0, 1, 1⟩ qq754)) Cash.Proof.Kind.eq qq763
                                                                            have qq765 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1835008, 0⟩) (⟨0, 1835008, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq88) rfl
                                                                            have qq766 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1835008, 0⟩) (⟨917504, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq754) rfl
                                                                            have qq767 := Cash.Proof.mulL _ _ _ _ _ _ qq765 qq766 (@Cash.Proof.aj ℝ _ _ _)
                                                                            have qq769 := @Cash.Proof.aLeaf ℝ qq5 qq351 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq770 := @Cash.Proof.cLeaf ℝ qq5 qq351 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq771 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq351) qq477 (Cash.Proof.leaf ⟨2, 0, 0⟩ qq351) Cash.Proof.z qq477 qq770 (@Cash.Proof.azl ℝ qq5 qq477)
                                                                            have qq772 := Cash.L.sqLinked _ _ _ _ _ _ qq356 qq479 qq201 qq769 qq771
                                                                            have qq773 := Cash.Proof.both _ _ _ _ _ _ _ qq770 qq487 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq774 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq351) rfl
                                                                            have qq775 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq5 qq476) rfl
                                                                            let qq776 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq476
                                                                            have qq777 := Cash.Proof.mulL _ _ _ _ _ _ qq774 qq775 (@Cash.Proof.aj ℝ qq5 qq352 qq776)
                                                                            have qq778 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq5 (⟨1, 0, 1⟩) rfl) qq777 (Cash.L.negD _ _ 4 qq773 (Cash.L.packD _ _ qq772))
                                                                            have qq779 := @Cash.L.unpackD ℝ qq5 (Cash.Proof.node qq352 qq776) Cash.Proof.Kind.eq qq778
                                                                            have qq780 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 28672, 0⟩) (⟨0, 28672, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq351) rfl
                                                                            have qq781 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 28672, 0⟩) (⟨14336, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq476) rfl
                                                                            let qq782 := Cash.Proof.leaf ⟨0, 28672, 0⟩ qq351
                                                                            let qq783 := Cash.Proof.leaf ⟨14336, 0, 0⟩ qq476
                                                                            have qq784 := Cash.Proof.mulL _ _ _ _ _ _ qq780 qq781 (@Cash.Proof.aj ℝ qq5 qq782 qq783)
                                                                            let qq787 := Cash.Proof.node qq96 (Cash.Proof.node qq755 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq396))
                                                                            have qq788 := @Cash.Proof.cLeaf ℝ qq5 qq754 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            have qq789 := @Cash.Proof.azl ℝ qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq396)
                                                                            have qq790 := Cash.Proof.both _ _ _ _ _ _ _ qq97 (Cash.Proof.left0 _ _ _ _ _ qq788 qq789) qq789
                                                                            have qq791 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq751 (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq87) qq394 qq173 (@Cash.Proof.ajs ℝ qq5 qq755 qq96) qq790
                                                                            have qq792 := @Cash.L.weaken ℝ _ qq123 1 3 rfl (Cash.L.refute _ _ qq175)
                                                                            have qq793 := @Cash.Proof.cLeaf ℝ qq5 qq396 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            have qq794 := @Cash.Proof.both ℝ _ qq755 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq396) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq754) (Cash.Proof.leaf
                                                                              ⟨1, 0, 0⟩ qq396) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq758 qq793 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq795 := Cash.Proof.both _ _ _ _ _ _ _ qq488 qq794 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq797 := fun (qq786 : Cash.L.D qq787 3) => Cash.L.orClash _ _ _ _ qq791 qq792 (Cash.L.negD _ _ _ qq795 qq786)
                                                                            have qq798 := @Cash.L.unpackD ℝ qq5 qq787 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq797)
                                                                            have qq799 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 917504, 0⟩) (⟨0, 917504, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq88) rfl
                                                                            have qq800 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 917504, 0⟩) (⟨0, 917504, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq754) rfl
                                                                            have qq801 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 917504, 0⟩) (⟨917504, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq396) rfl
                                                                            let qq802 := Cash.Proof.leaf ⟨0, 917504, 0⟩ qq754
                                                                            let qq803 := Cash.Proof.leaf ⟨917504, 0, 0⟩ qq396
                                                                            have qq804 := Cash.Proof.mulL _ _ _ _ _ _ qq800 qq801 (@Cash.Proof.aj ℝ qq5 qq802 qq803)
                                                                            let qq805 := Cash.Proof.leaf ⟨0, 917504, 0⟩ qq88
                                                                            have qq806 := @Cash.Proof.aj ℝ qq5 qq805 (Cash.Proof.node qq802 qq803)
                                                                            have qq807 := Cash.Proof.heqMul _ _ _ qq798 (Cash.Proof.mulL _ _ _ _ _ _ qq799 qq804 qq806)
                                                                            have qq809 := Cash.Proof.left1 _ _ _ _ _ qq240 (@Cash.Proof.azr ℝ qq5 qq309)
                                                                            let qq817 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq63 3124 Cash.Proof.eps)
                                                                            let qq819 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq63 1562 Cash.Proof.eps)
                                                                            have qq820 := Cash.Proof.preB qq63 _ _ _ 781 781 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq821 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq820 rfl
                                                                            have qq823 := fun (qq818 : Cash.L.D qq819 6) => Cash.L.Product.conflict _ _ _ qq821 _ _ _ (Cash.L.refute _ _ qq217) (Cash.L.refute _ _ qq217) qq818
                                                                              (@Eq.refl Bool true)
                                                                            have qq824 := Cash.Proof.preB qq63 _ _ _ 1562 1562 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq825 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq824 rfl
                                                                            have qq827 := fun (qq816 : Cash.L.D qq817 6) => Cash.L.Product.conflict _ _ _ qq825 _ _ _ (Cash.L.refute _ _ qq823) (Cash.L.refute _ _ qq823) qq816
                                                                              (@Eq.refl Bool true)
                                                                            have qq828 := Cash.Proof.preB qq63 _ _ _ 3124 1 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq829 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq828 rfl
                                                                            have qq831 := fun (qq815 : Cash.L.D qq268 6) => Cash.L.Product.conflict _ _ _ qq829 _ _ _ (Cash.L.refute _ _ qq827) (Cash.L.refute _ _ qq167) qq815
                                                                              (@Eq.refl Bool true)
                                                                            have qq833 := fun (qq814 : Cash.L.D qq270 6) => Cash.L.Product.conflict _ _ _ qq273 _ _ _ (Cash.L.refute _ _ qq831) (Cash.L.refute _ _ qq831) qq814 rfl
                                                                            have qq835 := fun (qq813 : Cash.L.D qq64 6) => Cash.L.Product.conflict _ _ _ qq424 _ _ _ (Cash.L.refute _ _ qq833) (Cash.L.refute _ _ qq833) qq813 rfl
                                                                            have qq837 := fun (qq812 : Cash.L.D qq65 6) => Cash.L.Product.conflict _ _ _ qq67 _ _ _ (Cash.L.refute _ _ qq835) (Cash.L.refute _ _ qq835) qq812 rfl
                                                                            have qq838 := Cash.Proof.preB qq63 _ _ _ 25000 25000 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq839 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq838 rfl
                                                                            have qq841 := fun (qq811 : Cash.L.D qq298 6) => Cash.L.Product.conflict _ _ _ qq839 _ _ _ (Cash.L.refute _ _ qq837) (Cash.L.refute _ _ qq837) qq811
                                                                              (@Eq.refl Bool true)
                                                                            have qq843 := fun (qq810 : Cash.L.D qq301 6) => Cash.L.Product.conflict _ _ _ qq304 _ _ _ (Cash.L.refute _ _ qq841) (Cash.L.refute _ _ qq841) qq810 rfl
                                                                            have qq844 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq5 qq63)
                                                                            have qq845 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq844 qq169) (@Cash.Proof.normAtom ℝ qq5 qq63) qq173
                                                                            have qq846 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq845 qq177) qq181
                                                                            have qq847 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq846 qq185) qq189
                                                                            have qq848 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq847 qq193) (@Cash.Proof.normAtom ℝ qq5 qq63) qq197
                                                                            have qq849 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq848 qq201) (@Cash.Proof.normAtom ℝ qq5 qq63) qq205
                                                                            have qq850 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq849 qq209) qq213
                                                                            have qq851 := Cash.Proof.powSucc _ _ _ _ _ qq850 (@Cash.Proof.normAtom ℝ qq5 qq63) qq94
                                                                            have qq852 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq851 qq821) qq825
                                                                            have qq853 := Cash.Proof.powSucc _ _ _ _ _ qq852 (@Cash.Proof.normAtom ℝ qq5 qq63) qq829
                                                                            have qq854 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq853 qq273) qq424
                                                                            have qq855 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq854 qq67) qq839
                                                                            have qq856 := @Cash.Proof.cLeaf ℝ qq5 qq300 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq857 := @Cash.Proof.normNeg ℝ _ (qq63 ^ 100000 :) qq301 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq300) (Cash.Proof.powDouble _ _ _ _ qq855 qq304) qq856
                                                                            have qq858 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq5 qq233) qq857 (@Cash.Proof.ajs ℝ _ _ _)
                                                                            have qq859 := And.left (And.right (And.right (Dial.geo t.toDial)))
                                                                            have qq860 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq858 qq859
                                                                            have qq861 := @Cash.Proof.cLeaf ℝ qq5 qq300 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            let qq862 := Cash.Proof.pre qq233 1 Cash.Proof.eps
                                                                            have qq863 := @Cash.Proof.cLeaf ℝ qq5 qq862 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq864 := Cash.Proof.both _ _ _ _ _ _ _ qq861 qq863 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq865 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ qq5 qq233) (@Cash.Proof.normAtom ℝ qq5 (Real.log qq233))
                                                                            have qq866 := @Cash.Proof.cLeaf ℝ qq5 qq862 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            have qq867 := @Cash.Proof.left1 ℝ _ qq301 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq862) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq862) Cash.Proof.z qq301 qq866 (@Cash.Proof.azr ℝ qq5 qq301)
                                                                            have qq868 := @Cash.L.topD ℝ qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq862)
                                                                            have qq870 := fun (qq808 : Cash.L.D (Cash.Proof.node qq309 qq237) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq302 qq865 qq867 qq809 _ _ 6 _
                                                                              (Cash.L.refute _ _ qq843) qq868 (Cash.L.negD _ _ 5 qq864 (Cash.L.packD _ _ qq860)) qq808 (@Eq.refl Bool true)
                                                                            have qq871 := @Cash.Proof.cLeaf ℝ qq5 qq308 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq872 := Cash.Proof.both _ _ _ _ _ _ _ qq871 qq240 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq873 := Cash.L.negD _ _ _ qq872 (Cash.L.refute _ _ qq870)
                                                                            have qq874 := @Cash.L.unpackD ℝ qq5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq308) qq242) Cash.Proof.Kind.ge qq873
                                                                            have qq875 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨28, 0, 0⟩) (⟨0, 28, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq308) rfl
                                                                            have qq876 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨28, 0, 0⟩) (⟨28, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq234) rfl
                                                                            have qq877 := Cash.Proof.mulL _ _ _ _ _ _ qq875 qq876 (@Cash.Proof.aj ℝ _ _ _)
                                                                            have qq878 := Cash.Proof.hmul _ _ _ _ _ qq874 (@Cash.Proof.hpos ℝ qq5 (⟨28, 0, 0⟩) rfl) qq877
                                                                            have qq879 := @Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq819
                                                                            have qq880 := @Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq817
                                                                            let qq881 := Cash.Proof.pre (Cash.L.Lg qq819) 1 Cash.Proof.eps
                                                                            have qq882 := @Cash.Proof.aLeaf ℝ qq5 qq881 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq883 := @Cash.Proof.cLeaf ℝ qq5 qq881 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            let qq884 := Cash.Proof.pre (Cash.L.Lg qq817) 1 Cash.Proof.eps
                                                                            let qq885 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq884
                                                                            have qq886 := Cash.Proof.left1 _ _ _ _ _ qq883 (@Cash.Proof.azr ℝ qq5 qq885)
                                                                            have qq887 := Cash.L.sqLinked _ _ _ _ _ _ qq879 qq880 qq825 qq882 qq886
                                                                            have qq888 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨896, 0, 0⟩) (⟨896, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq884) (@Eq.refl Bool true)
                                                                            have qq889 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨896, 0, 0⟩) (⟨0, 1792, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq881) (@Eq.refl Bool true)
                                                                            let qq890 := Cash.Proof.leaf ⟨896, 0, 0⟩ qq884
                                                                            let qq891 := Cash.Proof.leaf ⟨0, 1792, 0⟩ qq881
                                                                            have qq892 := Cash.Proof.mulL _ _ _ _ _ _ qq888 qq889 (@Cash.Proof.aj ℝ qq5 qq890 qq891)
                                                                            have qq893 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq887)) qq892
                                                                            have qq894 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ qq878 qq893 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ qq890 qq891 _ _ _
                                                                              (@Cash.Proof.aj ℝ _ _ qq890) (@Cash.Proof.aj ℝ _ _ qq891)) (@Cash.Proof.aj ℝ _ _ _))
                                                                            let qq895 := Cash.Proof.leaf ⟨0, 28, 0⟩ qq308
                                                                            let qq896 := Cash.Proof.leaf ⟨28, 0, 0⟩ qq234
                                                                            let qq897 := Cash.Proof.node qq896 qq890
                                                                            let qq898 := Cash.Proof.node qq803 qq897
                                                                            have qq899 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq803 qq897) (@Cash.Proof.aj ℝ qq5 qq802 qq898)
                                                                            let qq900 := Cash.Proof.node qq802 qq898
                                                                            have qq901 := Cash.Proof.right0 _ _ _ _ _ qq899 (@Cash.Proof.aj ℝ qq5 qq900 qq891)
                                                                            have qq902 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq895 qq805) (Cash.Proof.node qq900 qq891)
                                                                            have qq903 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ qq5 qq805 qq895) qq901 qq902
                                                                            have qq904 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq807 qq894 qq903
                                                                            have qq905 := @Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq105
                                                                            let qq906 := Cash.Proof.pre (Cash.L.Lg qq105) 1 Cash.Proof.eps
                                                                            have qq907 := @Cash.Proof.aLeaf ℝ qq5 qq906 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq908 := @Cash.Proof.cLeaf ℝ qq5 qq906 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq909 := @Cash.Proof.left1 ℝ _ qq95 (Cash.Proof.leaf ⟨0, 2, 0⟩ qq906) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq906) Cash.Proof.z qq95 qq908 (@Cash.Proof.azr ℝ qq5 qq95)
                                                                            have qq910 := Cash.L.sqLinked _ _ _ _ _ _ qq905 (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq90) qq213 qq907 qq909
                                                                            have qq911 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3584, 0, 0⟩) (⟨3584, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq91) rfl
                                                                            have qq912 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨3584, 0, 0⟩) (⟨0, 7168, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq906) (@Eq.refl Bool true)
                                                                            let qq913 := Cash.Proof.leaf ⟨3584, 0, 0⟩ qq91
                                                                            let qq914 := Cash.Proof.leaf ⟨0, 7168, 0⟩ qq906
                                                                            have qq915 := Cash.Proof.mulL _ _ _ _ _ _ qq911 qq912 (@Cash.Proof.aj ℝ qq5 qq913 qq914)
                                                                            have qq916 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq910)) qq915
                                                                            let qq918 := Cash.Proof.pre (Cash.L.Lg qq581) 1 Cash.Proof.eps
                                                                            let qq919 := Cash.Proof.node qq533 (Cash.Proof.node qq243 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq918))
                                                                            have qq920 := @Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq581
                                                                            have qq921 := @Cash.Proof.cLeaf ℝ qq5 qq521 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            let qq922 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq918
                                                                            have qq923 := Cash.Proof.left0 _ _ _ _ _ qq241 (@Cash.Proof.azl ℝ qq5 qq922)
                                                                            have qq924 := Cash.Proof.both _ _ _ _ _ _ _ qq921 qq923 (@Cash.Proof.azl ℝ qq5 qq922)
                                                                            have qq925 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq28) qq288 qq920 qq583 (@Cash.Proof.aj ℝ qq5 qq533 qq243) qq924
                                                                            have qq926 := @Cash.L.weaken ℝ _ qq581 1 3 rfl (Cash.L.refute _ _ qq585)
                                                                            have qq927 := @Cash.Proof.cLeaf ℝ qq5 qq521 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq928 := @Cash.Proof.cLeaf ℝ qq5 qq918 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            have qq929 := Cash.Proof.both _ _ _ _ _ _ _ qq231 qq928 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq930 := Cash.Proof.both _ _ _ _ _ _ _ qq927 qq929 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq932 := fun (qq917 : Cash.L.D qq919 3) => Cash.L.orClash _ _ _ _ qq925 qq926 (Cash.L.negD _ _ _ qq930 qq917)
                                                                            have qq933 := @Cash.L.unpackD ℝ qq5 qq919 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq932)
                                                                            have qq934 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq521) rfl
                                                                            have qq935 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq230) rfl
                                                                            have qq936 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq918) rfl
                                                                            let qq937 := Cash.Proof.leaf ⟨4, 0, 0⟩ qq230
                                                                            let qq938 := Cash.Proof.leaf ⟨0, 4, 0⟩ qq918
                                                                            have qq939 := Cash.Proof.mulL _ _ _ _ _ _ qq935 qq936 (@Cash.Proof.aj ℝ qq5 qq937 qq938)
                                                                            let qq940 := Cash.Proof.leaf ⟨4, 0, 0⟩ qq521
                                                                            have qq941 := @Cash.Proof.aj ℝ qq5 qq940 (Cash.Proof.node qq937 qq938)
                                                                            have qq942 := Cash.Proof.heqMul _ _ _ qq933 (Cash.Proof.mulL _ _ _ _ _ _ qq934 qq939 qq941)
                                                                            have qq943 := Cash.Proof.hadd _ _ _ _ _ qq916 qq942 (@Cash.Proof.right1 ℝ _ qq940 _ _ _ _ (@Cash.Proof.both ℝ _ qq913 qq914 qq937 qq938 _ _ _
                                                                              (@Cash.Proof.aj ℝ _ qq913 qq937) (@Cash.Proof.ajs ℝ _ qq914 qq938) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ qq940 _))
                                                                            let qq944 := Cash.Proof.node qq940 qq895
                                                                            have qq945 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq5 qq895 qq940) (@Cash.Proof.aj ℝ qq5 qq944 qq805)
                                                                            let qq946 := Cash.Proof.node qq913 qq937
                                                                            let qq947 := Cash.Proof.node qq898 qq946
                                                                            have qq948 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq898 qq946) (@Cash.Proof.aj ℝ qq5 qq802 qq947)
                                                                            let qq949 := Cash.Proof.node qq938 qq914
                                                                            let qq950 := Cash.Proof.node qq802 qq947
                                                                            let qq951 := Cash.Proof.node qq891 qq949
                                                                            have qq952 := Cash.Proof.both _ _ _ _ _ _ _ qq948 (@Cash.Proof.aj ℝ qq5 qq891 qq949) (@Cash.Proof.aj ℝ qq5 qq950 qq951)
                                                                            have qq953 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq944 qq805) (Cash.Proof.node qq950 qq951)
                                                                            have qq954 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ qq904 qq943 (Cash.Proof.both _ _ _ _ _ _ _ qq945 qq952 qq953)
                                                                            have qq955 := @Cash.Proof.cLeaf ℝ qq5 qq754 (⟨917504, 0, 0⟩) (⟨0, 917504, 0⟩) rfl
                                                                            have qq956 := Cash.Proof.left1 _ _ _ _ _ qq955 (@Cash.Proof.azr ℝ qq5 qq560)
                                                                            have qq957 := Cash.Proof.left0 _ _ _ _ _ qq956 (@Cash.Proof.aj ℝ qq5 qq560 qq783)
                                                                            let qq958 := Cash.Proof.node qq560 qq783
                                                                            have qq959 := Cash.Proof.right0 _ _ _ _ _ qq957 (@Cash.Proof.aj ℝ qq5 qq958 qq947)
                                                                            let qq960 := Cash.Proof.node qq958 qq947
                                                                            have qq961 := Cash.Proof.right0 _ _ _ _ _ qq959 (@Cash.Proof.aj ℝ qq5 qq960 qq951)
                                                                            let qq962 := Cash.Proof.node qq719 qq895
                                                                            have qq963 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq719 qq895) (@Cash.Proof.aj ℝ qq5 qq940 qq962)
                                                                            have qq964 := @Cash.Proof.aLeaf ℝ qq5 qq88 (⟨0, 1835008, 0⟩) (⟨0, 917504, 0⟩) (⟨0, 2752512, 0⟩) rfl
                                                                            let qq965 := Cash.Proof.leaf ⟨0, 2752512, 0⟩ qq88
                                                                            have qq966 := Cash.Proof.left1 _ _ _ _ _ qq964 (@Cash.Proof.aj ℝ qq5 qq782 qq965)
                                                                            let qq967 := Cash.Proof.node qq940 qq962
                                                                            let qq968 := Cash.Proof.node qq782 qq965
                                                                            have qq969 := Cash.Proof.both _ _ _ _ _ _ _ qq963 qq966 (@Cash.Proof.aj ℝ qq5 qq967 qq968)
                                                                            have qq970 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq967 qq968) (Cash.Proof.node qq960 qq951)
                                                                            have qq972 := @Cash.Proof.aLeaf ℝ qq5 qq84 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq973 := @Cash.Proof.cLeaf ℝ qq5 qq84 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq974 := @Cash.Proof.azl ℝ qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq881)
                                                                            have qq975 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq83) qq879 qq821 qq972 (Cash.Proof.left0 _ _ _ _ _ qq973 qq974)
                                                                            have qq976 := @Cash.Proof.cLeaf ℝ qq5 qq881 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq977 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq84) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq881) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq84) (Cash.Proof.leaf
                                                                              ⟨0, 1, 0⟩ qq881) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq973 qq976 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq978 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq84) rfl
                                                                            have qq979 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq5 qq881) rfl
                                                                            let qq980 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq881
                                                                            have qq981 := Cash.Proof.mulL _ _ _ _ _ _ qq978 qq979 (@Cash.Proof.aj ℝ qq5 qq85 qq980)
                                                                            have qq982 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq5 (⟨1, 0, 1⟩) rfl) qq981 (Cash.L.negD _ _ 4 qq977 (Cash.L.packD _ _ qq975))
                                                                            have qq983 := @Cash.L.unpackD ℝ qq5 (Cash.Proof.node qq85 qq980) Cash.Proof.Kind.eq qq982
                                                                            have qq984 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 3584, 0⟩) (⟨0, 3584, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq84) rfl
                                                                            have qq985 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 3584, 0⟩) (⟨1792, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq881) rfl
                                                                            let qq986 := Cash.Proof.leaf ⟨0, 3584, 0⟩ qq84
                                                                            let qq987 := Cash.Proof.leaf ⟨1792, 0, 0⟩ qq881
                                                                            have qq988 := Cash.Proof.mulL _ _ _ _ _ _ qq984 qq985 (@Cash.Proof.aj ℝ qq5 qq986 qq987)
                                                                            have qq989 := @Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq579
                                                                            have qq990 := @Cash.Proof.aLeaf ℝ qq5 qq918 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq991 := @Cash.Proof.cLeaf ℝ qq5 qq918 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            let qq992 := Cash.Proof.pre (Cash.L.Lg qq579) 1 Cash.Proof.eps
                                                                            have qq993 := @Cash.Proof.azl ℝ qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq992)
                                                                            have qq994 := Cash.L.sqLinked _ _ _ _ _ _ qq920 qq989 qq587 qq990 (Cash.Proof.left0 _ _ _ _ _ qq991 qq993)
                                                                            have qq995 := @Cash.Proof.cLeaf ℝ qq5 qq992 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq996 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq918) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq992) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq918) (Cash.Proof.leaf
                                                                              ⟨0, 1, 0⟩ qq992) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq991 qq995 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq997 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq918) rfl
                                                                            have qq998 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq5 qq992) (@Eq.refl Bool true)
                                                                            let qq999 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq992
                                                                            have qq1000 := Cash.Proof.mulL _ _ _ _ _ _ qq997 qq998 (@Cash.Proof.aj ℝ qq5 qq922 qq999)
                                                                            have qq1001 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq5 (⟨1, 0, 1⟩) rfl) qq1000 (Cash.L.negD _ _ 4 qq996 (Cash.L.packD _ _ qq994))
                                                                            have qq1002 := @Cash.L.unpackD ℝ qq5 (Cash.Proof.node qq922 qq999) Cash.Proof.Kind.eq qq1001
                                                                            have qq1003 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq918) rfl
                                                                            have qq1004 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨4, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq992) rfl
                                                                            let qq1005 := Cash.Proof.leaf ⟨4, 0, 0⟩ qq918
                                                                            have qq1006 := @Cash.Proof.aj ℝ qq5 qq1005 (Cash.Proof.leaf ⟨0, 2, 0⟩ qq992)
                                                                            have qq1007 := Cash.Proof.heqMul _ _ _ qq1002 (Cash.Proof.mulL _ _ _ _ _ _ qq1003 qq1004 qq1006)
                                                                            have qq1008 := @Cash.Proof.aLeaf ℝ qq5 qq475 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq1009 := @Cash.Proof.cLeaf ℝ qq5 qq475 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq1010 := @Cash.Proof.azl ℝ qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq906)
                                                                            have qq1011 := Cash.L.sqLinked _ _ _ _ _ _ qq480 qq905 qq209 qq1008 (Cash.Proof.left0 _ _ _ _ _ qq1009 qq1010)
                                                                            have qq1012 := @Cash.Proof.cLeaf ℝ qq5 qq906 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq1013 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq475) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq906) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq475) (Cash.Proof.leaf
                                                                              ⟨0, 1, 0⟩ qq906) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1009 qq1012 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1014 := Cash.L.negD _ _ 4 qq1013 (Cash.L.packD _ _ qq1011)
                                                                            have qq1015 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq475) rfl
                                                                            have qq1016 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq5 qq906) rfl
                                                                            let qq1017 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq906
                                                                            have qq1018 := Cash.Proof.mulL _ _ _ _ _ _ qq1015 qq1016 (@Cash.Proof.aj ℝ qq5 qq482 qq1017)
                                                                            have qq1019 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq5 (⟨1, 0, 1⟩) rfl) qq1018 qq1014
                                                                            have qq1020 := @Cash.L.unpackD ℝ qq5 (Cash.Proof.node qq482 qq1017) Cash.Proof.Kind.eq qq1019
                                                                            have qq1021 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 14336, 0⟩) (⟨0, 14336, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq475) rfl
                                                                            have qq1022 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 14336, 0⟩) (⟨7168, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq906) rfl
                                                                            let qq1023 := Cash.Proof.leaf ⟨0, 14336, 0⟩ qq475
                                                                            let qq1024 := Cash.Proof.leaf ⟨7168, 0, 0⟩ qq906
                                                                            have qq1025 := Cash.Proof.mulL _ _ _ _ _ _ qq1021 qq1022 (@Cash.Proof.aj ℝ qq5 qq1023 qq1024)
                                                                            have qq1026 := @Cash.Proof.aLeaf ℝ qq5 qq992 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq1027 := @Cash.Proof.cLeaf ℝ qq5 qq992 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            let qq1028 := Cash.Proof.leaf ⟨2, 0, 0⟩ qq992
                                                                            have qq1029 := @Cash.Proof.left1 ℝ _ qq568 (Cash.Proof.leaf ⟨0, 2, 0⟩ qq992) qq1028 Cash.Proof.z qq568 qq1027 (@Cash.Proof.azr ℝ qq5 qq568)
                                                                            have qq1030 := Cash.L.sqLinked _ _ _ _ _ _ qq989 qq562 qq591 qq1026 qq1029
                                                                            have qq1031 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq557) rfl
                                                                            have qq1032 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq992) rfl
                                                                            have qq1033 := @Cash.Proof.mulL ℝ _ qq568 (Cash.Proof.leaf ⟨0, 2, 0⟩ qq992) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq558 qq1028
                                                                              (Cash.Proof.node qq558 qq1028) qq1031 qq1032 (@Cash.Proof.aj ℝ qq5 qq558 qq1028)
                                                                            have qq1034 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1030)) qq1033
                                                                            have qq1035 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq1020 qq1025) qq1034 (@Cash.Proof.both ℝ _ qq1023 qq1024 qq558 qq1028 _ _ _
                                                                              (@Cash.Proof.aj ℝ _ qq1023 qq558) (@Cash.Proof.aj ℝ _ qq1024 qq1028) (@Cash.Proof.aj ℝ _ _ _))
                                                                            have qq1036 := @Cash.Proof.right1 ℝ _ qq1024 qq1028 (Cash.Proof.leaf ⟨0, 2, 0⟩ qq992) Cash.Proof.z qq1024 qq1027 (@Cash.Proof.azr ℝ qq5 qq1024)
                                                                            have qq1037 := Cash.Proof.left1 _ _ _ _ _ qq1036 (@Cash.Proof.aj ℝ qq5 qq1005 qq1024)
                                                                            let qq1038 := Cash.Proof.node qq1005 qq1024
                                                                            have qq1039 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq1023 qq558) qq1038
                                                                            have qq1040 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ qq1007 qq1035 (Cash.Proof.right1 _ _ _ _ _ qq1037 qq1039)
                                                                            have qq1041 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ qq983 qq988) qq1040 (@Cash.Proof.both ℝ _ qq986 qq987 _ qq1038 _ _ _
                                                                              (@Cash.Proof.aj ℝ _ qq986 _) (@Cash.Proof.aj ℝ _ qq987 qq1038) (@Cash.Proof.aj ℝ _ _ _))
                                                                            have qq1042 := @Cash.Proof.aLeaf ℝ qq5 qq377 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq1043 := @Cash.Proof.cLeaf ℝ qq5 qq377 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq1044 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq377) qq357 (Cash.Proof.leaf ⟨2, 0, 0⟩ qq377) Cash.Proof.z qq357 qq1043
                                                                              (@Cash.Proof.azl ℝ qq5 qq357)
                                                                            have qq1045 := Cash.L.sqLinked _ _ _ _ _ _ qq374 qq355 qq193 qq1042 qq1044
                                                                            have qq1046 := @Cash.Proof.cLeaf ℝ qq5 qq353 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq1047 := Cash.Proof.both _ _ _ _ _ _ _ qq1043 qq1046 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1048 := Cash.L.negD _ _ 4 qq1047 (Cash.L.packD _ _ qq1045)
                                                                            have qq1049 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq377) rfl
                                                                            have qq1050 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq5 qq353) rfl
                                                                            have qq1051 := Cash.Proof.mulL _ _ _ _ _ _ qq1049 qq1050 (@Cash.Proof.aj ℝ _ qq378 _)
                                                                            have qq1052 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq5 (⟨1, 0, 1⟩) rfl) qq1051 qq1048
                                                                            have qq1053 := @Cash.L.unpackD ℝ qq5 (Cash.Proof.node qq378 (Cash.Proof.leaf ⟨0, 1, 1⟩ qq353)) Cash.Proof.Kind.eq qq1052
                                                                            have qq1054 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 57344, 0⟩) (⟨0, 57344, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq377) rfl
                                                                            have qq1055 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 57344, 0⟩) (⟨28672, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq353) rfl
                                                                            have qq1056 := Cash.Proof.mulL _ _ _ _ _ _ qq1054 qq1055 (@Cash.Proof.aj ℝ _ _ _)
                                                                            have qq1057 := @Cash.Proof.epsL ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                                            have qq1058 := Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 0⟩) (⟨248776, 0, 0⟩) qq1057 rfl
                                                                            have qq1059 := @Cash.Proof.epsL ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                                            have qq1060 := Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 0⟩) (⟨17857, 0, 0⟩) qq1059 (@Eq.refl Bool true)
                                                                            have qq1061 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 248776, 0⟩)
                                                                              (⟨248776, 0, 0⟩) rfl
                                                                            have qq1062 := @Cash.Proof.azl ℝ qq5 (Cash.Proof.leaf ⟨17857, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                            have qq1063 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ qq49 qq136 (@Cash.Proof.hpos ℝ qq5 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq5 (⟨15625, 0, 0⟩) rfl) qq1058 qq1060
                                                                              (Cash.Proof.left0 _ _ _ _ _ qq1061 qq1062) (@Eq.refl Bool true)
                                                                            have qq1064 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨17857, 0, 0⟩)
                                                                              (⟨0, 17857, 0⟩) rfl
                                                                            have qq1065 := Cash.Proof.both _ _ _ _ _ _ _ qq1061 qq1064 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1066 := Cash.L.negD _ _ 1 qq1065 (Cash.L.packD _ _ qq1063)
                                                                            have qq1067 := Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 248775⟩) (⟨1, 0, 0⟩) qq54 rfl
                                                                            have qq1068 := Cash.Proof.mLeaf _ _ _ (⟨0, 17857, 0⟩) (⟨1, 0, 248775⟩) (⟨0, 17857, 248775⟩) qq417 rfl
                                                                            have qq1069 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                              (Cash.Proof.leaf ⟨0, 17857, 248775⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                            have qq1070 := Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ qq5 (⟨1, 0, 248775⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq1067 qq1068 qq1069) qq1066
                                                                            have qq1071 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 17857, 248775⟩)
                                                                              (⟨17857, 0, 248775⟩) rfl
                                                                            have qq1072 := Cash.Proof.both _ _ _ _ _ _ _ qq620 qq1071 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1073 := @Cash.L.unpackD ℝ qq5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨17857, 0, 248775⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ qq1072 qq1070)
                                                                            have qq1074 := @Cash.Proof.hpos ℝ qq5 (⟨99510400000, 0, 2550⟩) rfl
                                                                            have qq1075 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨99510400000, 0, 2550⟩) (⟨0, 99510400000, 2550⟩) qq54 rfl
                                                                            have qq1076 := Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 248775⟩) (⟨99510400000, 0, 2550⟩) (⟨2800000, 0, 0⟩) qq417 rfl
                                                                            have qq1077 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.leaf ⟨0, 99510400000, 2550⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2800000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                            have qq1078 := Cash.Proof.hmul _ _ _ _ _ qq1073 qq1074 (Cash.Proof.mulL _ _ _ _ _ _ qq1075 qq1076 qq1077)
                                                                            have qq1079 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ qq1053 qq1056) qq1078 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                                                              (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                                                            let qq1081 := Cash.Proof.pre (Cash.L.Lg qq22) 1 Cash.Proof.eps
                                                                            let qq1082 := Cash.Proof.node (Cash.Proof.node qq719 qq602) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq1081)
                                                                            let qq1083 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1081
                                                                            have qq1084 := @Cash.Proof.cLeaf ℝ qq5 qq554 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            have qq1085 := Cash.Proof.left1 _ _ _ _ _ qq1084 (@Cash.Proof.azr ℝ qq5 qq719)
                                                                            have qq1086 := @Cash.Proof.cLeaf ℝ qq5 qq1081 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            have qq1087 := @Cash.Proof.both ℝ _ (Cash.Proof.node qq719 qq602) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq1081) qq555 qq1083 qq719 Cash.Proof.z qq719 qq1085 qq1086
                                                                              (@Cash.Proof.azr ℝ qq5 qq719)
                                                                            have qq1088 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq22) qq563 qq721 qq730 (@Cash.Proof.ajs ℝ qq5 qq1083 qq555) qq1087
                                                                            have qq1091 := fun (qq1089 : Cash.L.D qq717 6) => Cash.L.Product.conflict _ _ _ qq730 _ _ _ (Cash.L.refute _ _ qq46) (Cash.L.refute _ _ qq595) qq1089 rfl
                                                                            have qq1092 := @Cash.L.weaken ℝ _ qq717 1 3 rfl (Cash.L.refute _ _ qq1091)
                                                                            have qq1093 := fun (qq1080 : Cash.L.D qq1082 3) => Cash.L.orClash _ _ _ _ qq1088 qq1092 qq1080
                                                                            have qq1094 := @Cash.L.unpackD ℝ qq5 qq1082 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq1093)
                                                                            have qq1095 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq1081) (@Eq.refl Bool true)
                                                                            have qq1096 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq718) (@Eq.refl Bool true)
                                                                            have qq1097 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq554) rfl
                                                                            let qq1098 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq718
                                                                            have qq1099 := Cash.Proof.mulL _ _ _ _ _ _ qq1096 qq1097 (@Cash.Proof.aj ℝ qq5 qq1098 qq555)
                                                                            let qq1100 := Cash.Proof.node qq1098 qq555
                                                                            have qq1101 := Cash.Proof.mulL _ _ _ _ _ _ qq1099 qq1095 (@Cash.Proof.aj ℝ qq5 qq1100 qq1083)
                                                                            have qq1102 := @Cash.Proof.aLeaf ℝ qq5 qq71 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq1103 := @Cash.Proof.cLeaf ℝ qq5 qq71 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq1104 := @Cash.Proof.azl ℝ qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq305)
                                                                            have qq1105 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq65) qq299 qq839 qq1102 (Cash.Proof.left0 _ _ _ _ _ qq1103 qq1104)
                                                                            have qq1106 := @Cash.Proof.cLeaf ℝ qq5 qq305 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq1107 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq71) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq305) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq71) (Cash.Proof.leaf
                                                                              ⟨0, 1, 0⟩ qq305) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1103 qq1106 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1108 := Cash.L.negD _ _ 4 qq1107 (Cash.L.packD _ _ qq1105)
                                                                            have qq1109 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq71) rfl
                                                                            have qq1110 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq5 qq305) rfl
                                                                            let qq1111 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq305
                                                                            have qq1112 := Cash.Proof.mulL _ _ _ _ _ _ qq1109 qq1110 (@Cash.Proof.aj ℝ qq5 qq72 qq1111)
                                                                            have qq1113 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq5 (⟨1, 0, 1⟩) rfl) qq1112 qq1108
                                                                            have qq1114 := @Cash.L.unpackD ℝ qq5 (Cash.Proof.node qq72 qq1111) Cash.Proof.Kind.eq qq1113
                                                                            have qq1115 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 112, 0⟩) (⟨0, 112, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq71) rfl
                                                                            have qq1116 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 112, 0⟩) (⟨56, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq305) rfl
                                                                            let qq1117 := Cash.Proof.leaf ⟨0, 112, 0⟩ qq71
                                                                            let qq1118 := Cash.Proof.leaf ⟨56, 0, 0⟩ qq305
                                                                            have qq1119 := Cash.Proof.mulL _ _ _ _ _ _ qq1115 qq1116 (@Cash.Proof.aj ℝ qq5 qq1117 qq1118)
                                                                            let qq1121 := Cash.Proof.node qq96 (Cash.Proof.node qq885 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq274))
                                                                            have qq1122 := @Cash.Proof.cLeaf ℝ qq5 qq884 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            have qq1123 := @Cash.Proof.azl ℝ qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq274)
                                                                            have qq1124 := Cash.Proof.both _ _ _ _ _ _ _ qq97 (Cash.Proof.left0 _ _ _ _ _ qq1122 qq1123) qq1123
                                                                            have qq1125 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq880 (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq87) qq269 qq829 (@Cash.Proof.ajs ℝ qq5 qq885 qq96) qq1124
                                                                            have qq1126 := @Cash.L.weaken ℝ _ qq268 1 3 rfl (Cash.L.refute _ _ qq831)
                                                                            have qq1127 := @Cash.Proof.cLeaf ℝ qq5 qq884 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq1128 := @Cash.Proof.cLeaf ℝ qq5 qq274 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            have qq1129 := @Cash.Proof.both ℝ _ qq885 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq274) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq884) (Cash.Proof.leaf
                                                                              ⟨1, 0, 0⟩ qq274) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1127 qq1128 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1130 := Cash.Proof.both _ _ _ _ _ _ _ qq488 qq1129 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1132 := fun (qq1120 : Cash.L.D qq1121 3) => Cash.L.orClash _ _ _ _ qq1125 qq1126 (Cash.L.negD _ _ _ qq1130 qq1120)
                                                                            have qq1133 := @Cash.L.unpackD ℝ qq5 qq1121 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq1132)
                                                                            have qq1134 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 896, 0⟩) (⟨0, 896, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq88) rfl
                                                                            have qq1135 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 896, 0⟩) (⟨0, 896, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq884) rfl
                                                                            have qq1136 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 896, 0⟩) (⟨896, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq274) rfl
                                                                            let qq1137 := Cash.Proof.leaf ⟨0, 896, 0⟩ qq884
                                                                            let qq1138 := Cash.Proof.leaf ⟨896, 0, 0⟩ qq274
                                                                            have qq1139 := Cash.Proof.mulL _ _ _ _ _ _ qq1135 qq1136 (@Cash.Proof.aj ℝ qq5 qq1137 qq1138)
                                                                            let qq1140 := Cash.Proof.leaf ⟨0, 896, 0⟩ qq88
                                                                            have qq1141 := @Cash.Proof.aj ℝ qq5 qq1140 (Cash.Proof.node qq1137 qq1138)
                                                                            have qq1142 := Cash.Proof.heqMul _ _ _ qq1133 (Cash.Proof.mulL _ _ _ _ _ _ qq1134 qq1139 qq1141)
                                                                            have qq1143 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq1114 qq1119) qq1142 (@Cash.Proof.both ℝ _ qq1117 qq1118 qq1140 _ _ _ _
                                                                              (@Cash.Proof.aj ℝ _ qq1117 qq1140) (@Cash.Proof.right1 ℝ _ qq1137 qq1138 qq1118 _ _ (@Cash.Proof.aj ℝ _ qq1118 qq1138) (@Cash.Proof.aj ℝ _ qq1137 _))
                                                                              (@Cash.Proof.aj ℝ _ _ _))
                                                                            have qq1144 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ qq1094 qq1101) qq1143 (@Cash.Proof.both ℝ _ qq1100 qq1083 _ _ _ _ _
                                                                              (@Cash.Proof.right0 ℝ _ qq1117 qq1140 qq1100 _ _ (@Cash.Proof.ajs ℝ _ qq1100 qq1117) (@Cash.Proof.aj ℝ _ _ qq1140)) (@Cash.Proof.right1 ℝ _ qq1137 _ qq1083 _ _
                                                                              (@Cash.Proof.aj ℝ _ qq1083 _) (@Cash.Proof.aj ℝ _ qq1137 _)) (@Cash.Proof.aj ℝ _ _ _))
                                                                            let qq1145 := Cash.Proof.leaf ⟨0, 57344, 0⟩ qq377
                                                                            let qq1146 := Cash.Proof.node qq1145 qq1140
                                                                            have qq1147 := @Cash.Proof.aj ℝ qq5 qq1146 (Cash.Proof.leaf ⟨0, 99510400000, 2550⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                            have qq1148 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq1145 qq1140) qq1147
                                                                            let qq1149 := Cash.Proof.node qq1117 qq1100
                                                                            let qq1150 := Cash.Proof.node qq1146 (Cash.Proof.leaf ⟨0, 99510400000, 2550⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                            have qq1151 := Cash.Proof.right1 _ _ _ _ _ qq1148 (@Cash.Proof.aj ℝ qq5 qq1149 qq1150)
                                                                            let qq1152 := Cash.Proof.node (Cash.Proof.leaf ⟨28672, 0, 0⟩ qq353) (Cash.Proof.leaf ⟨2800000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                            let qq1153 := Cash.Proof.node qq1083 (Cash.Proof.node qq1118 qq1138)
                                                                            let qq1154 := Cash.Proof.node qq1152 qq1153
                                                                            have qq1155 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq1152 qq1153) (@Cash.Proof.aj ℝ qq5 qq1137 qq1154)
                                                                            have qq1156 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq1149 qq1150) (Cash.Proof.node qq1137 qq1154)
                                                                            have qq1157 := Cash.Proof.both _ _ _ _ _ _ _ qq1151 qq1155 qq1156
                                                                            have qq1158 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ qq1079 qq1144 qq1157
                                                                            let qq1159 := Cash.Proof.node qq986 qq1100
                                                                            have qq1160 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq986 qq1100) (@Cash.Proof.aj ℝ qq5 qq1117 qq1159)
                                                                            have qq1161 := @Cash.Proof.aj ℝ qq5 qq558 (Cash.Proof.leaf ⟨0, 99510400000, 2550⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                            let qq1162 := Cash.Proof.node qq558 (Cash.Proof.leaf ⟨0, 99510400000, 2550⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                            have qq1163 := Cash.Proof.left1 _ _ _ _ _ qq1161 (@Cash.Proof.aj ℝ qq5 qq1023 qq1162)
                                                                            let qq1164 := Cash.Proof.node qq1023 qq1162
                                                                            have qq1165 := Cash.Proof.right1 _ _ _ _ _ qq1163 (@Cash.Proof.aj ℝ qq5 qq1146 qq1164)
                                                                            let qq1166 := Cash.Proof.node qq1117 qq1159
                                                                            let qq1167 := Cash.Proof.node qq1146 qq1164
                                                                            have qq1168 := Cash.Proof.both _ _ _ _ _ _ _ qq1160 qq1165 (@Cash.Proof.aj ℝ qq5 qq1166 qq1167)
                                                                            let qq1169 := Cash.Proof.node qq987 qq1038
                                                                            let qq1170 := Cash.Proof.node qq1169 qq1154
                                                                            have qq1171 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq1169 qq1154) (@Cash.Proof.aj ℝ qq5 qq1137 qq1170)
                                                                            have qq1172 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq1166 qq1167) (Cash.Proof.node qq1137 qq1170)
                                                                            have qq1173 := Cash.Proof.both _ _ _ _ _ _ _ qq1168 qq1171 qq1172
                                                                            have qq1174 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ qq1041 qq1158 qq1173
                                                                            have qq1175 := @Cash.Proof.cLeaf ℝ qq5 qq718 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq1176 := @Cash.Proof.right0 ℝ _ qq1098 qq555 qq719 Cash.Proof.z qq555 qq1175 (@Cash.Proof.azl ℝ qq5 qq555)
                                                                            let qq1177 := Cash.Proof.node qq555 qq895
                                                                            have qq1178 := @Cash.Proof.left0 ℝ _ qq719 qq895 qq1100 qq555 qq1177 qq1176 (@Cash.Proof.aj ℝ qq5 qq555 qq895)
                                                                            let qq1179 := Cash.Proof.node qq986 qq940
                                                                            have qq1180 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ qq5 qq940 qq986) qq1178 (@Cash.Proof.aj ℝ qq5 qq1179 qq1177)
                                                                            have qq1181 := @Cash.Proof.aj ℝ qq5 qq1117 (Cash.Proof.node qq1179 qq1177)
                                                                            have qq1182 := @Cash.Proof.aLeaf ℝ qq5 qq88 (⟨0, 2752512, 0⟩) (⟨0, 896, 0⟩) (⟨0, 2753408, 0⟩) rfl
                                                                            let qq1183 := Cash.Proof.leaf ⟨0, 2753408, 0⟩ qq88
                                                                            have qq1184 := Cash.Proof.right1 _ _ _ _ _ qq1182 (@Cash.Proof.aj ℝ qq5 qq1145 qq1183)
                                                                            let qq1185 := Cash.Proof.node qq1145 qq1183
                                                                            have qq1186 := Cash.Proof.left1 _ _ _ _ _ qq1184 (@Cash.Proof.aj ℝ qq5 qq782 qq1185)
                                                                            have qq1187 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq782 qq1185) qq1164
                                                                            have qq1188 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq1180 qq1181) (Cash.Proof.right0 _ _ _ _ _ qq1186 qq1187) (@Cash.Proof.aj ℝ _ _ _)
                                                                            have qq1189 := @Cash.Proof.cLeaf ℝ qq5 qq884 (⟨896, 0, 0⟩) (⟨0, 896, 0⟩) rfl
                                                                            have qq1190 := @Cash.Proof.left1 ℝ _ qq896 qq890 qq1137 Cash.Proof.z qq896 qq1189 (@Cash.Proof.azr ℝ qq5 qq896)
                                                                            let qq1191 := Cash.Proof.node qq803 qq896
                                                                            have qq1192 := @Cash.Proof.left1 ℝ _ qq803 qq897 qq1137 qq896 qq1191 qq1190 (@Cash.Proof.aj ℝ qq5 qq803 qq896)
                                                                            have qq1193 := Cash.Proof.left0 _ _ _ _ _ qq1192 (@Cash.Proof.aj ℝ qq5 qq1191 qq946)
                                                                            have qq1194 := @Cash.Proof.aj ℝ qq5 qq958 (Cash.Proof.node qq1191 qq946)
                                                                            have qq1195 := @Cash.Proof.cLeaf ℝ qq5 qq881 (⟨0, 1792, 0⟩) (⟨1792, 0, 0⟩) rfl
                                                                            have qq1196 := @Cash.Proof.cLeaf ℝ qq5 qq918 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                                                            have qq1197 := @Cash.Proof.cLeaf ℝ qq5 qq906 (⟨0, 7168, 0⟩) (⟨7168, 0, 0⟩) rfl
                                                                            have qq1198 := @Cash.Proof.both ℝ _ qq938 qq914 qq1005 qq1024 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1196 qq1197 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1199 := @Cash.Proof.both ℝ _ qq891 qq949 qq987 qq1038 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1195 qq1198 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1200 := @Cash.Proof.right0 ℝ _ qq1169 qq1154 qq951 Cash.Proof.z qq1154 qq1199 (@Cash.Proof.azl ℝ qq5 qq1154)
                                                                            have qq1201 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq1193 qq1194) qq1200 (@Cash.Proof.aj ℝ _ _ qq1154)
                                                                            have qq1202 := Cash.Proof.both _ _ _ _ _ _ _ qq1188 qq1201 (@Cash.Proof.aj ℝ _ _ _)
                                                                            have qq1204 := @Cash.Proof.cLeaf ℝ qq5 qq71 (⟨112, 0, 0⟩) (⟨0, 112, 0⟩) rfl
                                                                            have qq1205 := @Cash.Proof.azr ℝ qq5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                                            have qq1206 := @Cash.Proof.left1 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq77 qq1117 Cash.Proof.z (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq1204 qq1205
                                                                            have qq1207 := @Cash.Proof.cLeaf ℝ qq5 qq84 (⟨3584, 0, 0⟩) (⟨0, 3584, 0⟩) rfl
                                                                            have qq1208 := @Cash.Proof.cLeaf ℝ qq5 qq521 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                                                            have qq1209 := @Cash.Proof.both ℝ _ qq224 qq635 qq986 qq940 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1207 qq1208 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1210 := @Cash.Proof.cLeaf ℝ qq5 qq308 (⟨28, 0, 0⟩) (⟨0, 28, 0⟩) rfl
                                                                            have qq1211 := Cash.Proof.both _ _ _ _ _ _ _ qq1084 qq1210 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1212 := @Cash.Proof.both ℝ _ qq682 qq685 qq1179 qq1177 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1209 qq1211 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1213 := @Cash.Proof.both ℝ _ (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq77) (Cash.Proof.node qq682 qq685) qq1117
                                                                              (Cash.Proof.node qq1179 qq1177) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) Cash.Proof.z (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq1206 qq1212 qq1205
                                                                            have qq1214 := @Cash.Proof.cLeaf ℝ qq5 qq351 (⟨28672, 0, 0⟩) (⟨0, 28672, 0⟩) rfl
                                                                            have qq1215 := @Cash.Proof.cLeaf ℝ qq5 qq377 (⟨57344, 0, 0⟩) (⟨0, 57344, 0⟩) rfl
                                                                            have qq1216 := @Cash.Proof.cLeaf ℝ qq5 qq88 (⟨2753408, 0, 0⟩) (⟨0, 2753408, 0⟩) rfl
                                                                            have qq1217 := Cash.Proof.both _ _ _ _ _ _ _ qq1215 qq1216 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1218 := @Cash.Proof.both ℝ _ qq368 (Cash.Proof.node qq392 qq691) qq782 qq1185 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1214 qq1217
                                                                              (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1219 := @Cash.Proof.cLeaf ℝ qq5 qq475 (⟨14336, 0, 0⟩) (⟨0, 14336, 0⟩) rfl
                                                                            have qq1220 := Cash.Proof.left0 _ _ _ _ _ qq1219 (@Cash.Proof.azl ℝ qq5 qq529)
                                                                            have qq1221 := @Cash.Proof.cLeaf ℝ qq5 qq557 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq1222 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨99510400000, 0, 2550⟩)
                                                                              (⟨0, 99510400000, 2550⟩) rfl
                                                                            have qq1223 := @Cash.Proof.both ℝ _ qq568 (Cash.Proof.leaf ⟨99510400000, 0, 2550⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq558 (Cash.Proof.leaf ⟨0, 99510400000, 2550⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1221 qq1222 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1224 := Cash.Proof.both _ _ _ _ _ _ _ qq1220 qq1223 (@Cash.Proof.azr ℝ qq5 qq529)
                                                                            have qq1225 := Cash.Proof.both _ _ _ _ _ _ _ qq1218 qq1224 (@Cash.Proof.azl ℝ qq5 qq529)
                                                                            have qq1226 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq529
                                                                            have qq1227 := Cash.Proof.both _ _ _ _ _ _ _ qq1213 qq1225 qq1226
                                                                            have qq1228 := @Cash.Proof.cLeaf ℝ qq5 qq559 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq1229 := @Cash.Proof.cLeaf ℝ qq5 qq476 (⟨0, 14336, 0⟩) (⟨14336, 0, 0⟩) rfl
                                                                            have qq1230 := @Cash.Proof.both ℝ _ qq567 qq501 qq560 qq783 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1228 qq1229 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1231 := @Cash.Proof.cLeaf ℝ qq5 qq396 (⟨0, 917504, 0⟩) (⟨917504, 0, 0⟩) rfl
                                                                            have qq1232 := @Cash.Proof.cLeaf ℝ qq5 qq234 (⟨0, 28, 0⟩) (⟨28, 0, 0⟩) rfl
                                                                            have qq1233 := @Cash.Proof.both ℝ _ qq406 qq248 qq803 qq896 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1231 qq1232 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1234 := @Cash.Proof.cLeaf ℝ qq5 qq91 (⟨0, 3584, 0⟩) (⟨3584, 0, 0⟩) rfl
                                                                            have qq1235 := @Cash.Proof.cLeaf ℝ qq5 qq230 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                                                            have qq1236 := @Cash.Proof.both ℝ _ qq227 qq321 qq913 qq937 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1234 qq1235 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1237 := @Cash.Proof.both ℝ _ qq706 qq323 qq1191 qq946 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1233 qq1236 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1238 := @Cash.Proof.both ℝ _ qq646 qq708 qq958 (Cash.Proof.node qq1191 qq946) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1230 qq1237
                                                                              (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1239 := @Cash.Proof.cLeaf ℝ qq5 qq353 (⟨0, 28672, 0⟩) (⟨28672, 0, 0⟩) rfl
                                                                            have qq1240 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 2800000, 0⟩)
                                                                              (⟨2800000, 0, 0⟩) rfl
                                                                            have qq1241 := Cash.Proof.both _ _ _ _ _ _ _ qq1239 qq1240 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1242 := @Cash.Proof.cLeaf ℝ qq5 qq305 (⟨0, 56, 0⟩) (⟨56, 0, 0⟩) rfl
                                                                            have qq1243 := @Cash.Proof.cLeaf ℝ qq5 qq274 (⟨0, 896, 0⟩) (⟨896, 0, 0⟩) rfl
                                                                            have qq1244 := @Cash.Proof.both ℝ _ qq315 qq284 qq1118 qq1138 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1242 qq1243 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1245 := @Cash.Proof.right1 ℝ _ qq1083 (Cash.Proof.node qq1118 qq1138) qq326 Cash.Proof.z qq1083 qq1244 (@Cash.Proof.azr ℝ qq5 qq1083)
                                                                            have qq1246 := Cash.Proof.both _ _ _ _ _ _ _ qq1241 qq1245 (@Cash.Proof.azl ℝ qq5 qq1083)
                                                                            have qq1247 := Cash.Proof.both _ _ _ _ _ _ _ qq1238 qq1246 (@Cash.Proof.azl ℝ qq5 qq1083)
                                                                            have qq1248 := Cash.Proof.both _ _ _ _ _ _ _ qq1227 qq1247 (@Cash.Proof.aj ℝ _ _ qq1083)
                                                                            have qq1250 := @Cash.Proof.cLeaf ℝ qq5 qq1081 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq1251 := @Cash.Proof.cLeaf ℝ qq5 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            have qq1252 := @Cash.Proof.cLeaf ℝ qq5 qq524 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            have qq1253 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq529 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
                                                                              ⟨1, 0, 0⟩ qq524) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1251 qq1252 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1254 := Cash.Proof.both _ _ _ _ _ _ _ qq1253 qq1250 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1256 := @Cash.Proof.hpos ℝ qq5 (⟨855009359048641542503, 0, 446424⟩) rfl
                                                                            have qq1257 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨855009359048641542503, 0, 446424⟩) (⟨855009359048641542503, 0, 446424⟩)
                                                                              (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps) rfl
                                                                            have qq1258 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨855009359048641542503, 0, 446424⟩) (⟨0, 49340709816548000000, 17856⟩) qq54 rfl
                                                                            have qq1259 := Cash.Proof.mulL _ _ _ _ _ _ qq1257 qq1258 (@Cash.Proof.aj ℝ _ _ _)
                                                                            have qq1260 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨80, 0, 0⟩) (⟨80, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq71) rfl
                                                                            have qq1261 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨80, 0, 0⟩) (⟨0, 160, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq68) rfl
                                                                            let qq1262 := Cash.Proof.leaf ⟨80, 0, 0⟩ qq71
                                                                            let qq1263 := Cash.Proof.leaf ⟨0, 160, 0⟩ qq68
                                                                            have qq1264 := Cash.Proof.mulL _ _ _ _ _ _ qq1260 qq1261 (@Cash.Proof.aj ℝ qq5 qq1262 qq1263)
                                                                            have qq1265 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq74)) qq1264
                                                                            have qq1266 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.leaf ⟨855009359048641542503, 0, 446424⟩ Cash.Proof.eps) qq1262
                                                                            have qq1267 := @Cash.Proof.ajs ℝ qq5 (Cash.Proof.leaf ⟨0, 49340709816548000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq1263
                                                                            let qq1268 := Cash.Proof.node (Cash.Proof.leaf ⟨855009359048641542503, 0, 446424⟩ Cash.Proof.eps) qq1262
                                                                            have qq1269 := @Cash.Proof.aj ℝ qq5 qq1268 (Cash.Proof.node qq1263 (Cash.Proof.leaf ⟨0, 49340709816548000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                                                            have qq1270 := Cash.Proof.both _ _ _ _ _ _ _ qq1266 qq1267 qq1269
                                                                            have qq1271 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq58 qq1256 qq1259) qq1265 qq1270
                                                                            have qq1272 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2560, 0, 0⟩) (⟨0, 2560, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq91) rfl
                                                                            have qq1273 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2560, 0, 0⟩) (⟨2560, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq84) rfl
                                                                            have qq1274 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2560, 0, 0⟩) (⟨0, 2560, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq88) rfl
                                                                            let qq1275 := Cash.Proof.leaf ⟨2560, 0, 0⟩ qq84
                                                                            let qq1276 := Cash.Proof.leaf ⟨0, 2560, 0⟩ qq88
                                                                            have qq1277 := Cash.Proof.mulL _ _ _ _ _ _ qq1273 qq1274 (@Cash.Proof.aj ℝ qq5 qq1275 qq1276)
                                                                            let qq1278 := Cash.Proof.node qq1275 qq1276
                                                                            let qq1279 := Cash.Proof.leaf ⟨0, 2560, 0⟩ qq91
                                                                            have qq1280 := Cash.Proof.mulL _ _ _ _ _ _ qq1277 qq1272 (@Cash.Proof.aj ℝ qq5 qq1278 qq1279)
                                                                            have qq1281 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 20, 0⟩) (⟨0, 20, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq234) rfl
                                                                            have qq1282 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 20, 0⟩) (⟨0, 20, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq230) rfl
                                                                            let qq1283 := Cash.Proof.leaf ⟨0, 20, 0⟩ qq234
                                                                            let qq1284 := Cash.Proof.leaf ⟨0, 20, 0⟩ qq230
                                                                            have qq1285 := Cash.Proof.mulL _ _ _ _ _ _ qq1281 qq1282 (@Cash.Proof.aj ℝ qq5 qq1283 qq1284)
                                                                            let qq1286 := Cash.Proof.node qq1279 qq1284
                                                                            have qq1287 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq1279 qq1284) (@Cash.Proof.aj ℝ qq5 qq1283 qq1286)
                                                                            let qq1288 := Cash.Proof.node qq1283 qq1286
                                                                            have qq1289 := Cash.Proof.left1 _ _ _ _ _ qq1287 (@Cash.Proof.aj ℝ qq5 qq1278 qq1288)
                                                                            have qq1290 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq220 qq1280) (Cash.Proof.heqMul _ _ _ qq245 qq1285) qq1289
                                                                            have qq1291 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨81920, 0, 0⟩) (⟨81920, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq257) rfl
                                                                            have qq1292 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨81920, 0, 0⟩) (⟨0, 163840, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq254) rfl
                                                                            let qq1293 := Cash.Proof.leaf ⟨81920, 0, 0⟩ qq257
                                                                            let qq1294 := Cash.Proof.leaf ⟨0, 163840, 0⟩ qq254
                                                                            have qq1295 := Cash.Proof.mulL _ _ _ _ _ _ qq1291 qq1292 (@Cash.Proof.aj ℝ qq5 qq1293 qq1294)
                                                                            have qq1296 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq260)) qq1295
                                                                            let qq1297 := Cash.Proof.node qq1275 qq1293
                                                                            let qq1298 := Cash.Proof.node qq1276 qq1294
                                                                            have qq1299 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq1275 qq1293) (@Cash.Proof.aj ℝ qq5 qq1276 qq1294) (@Cash.Proof.aj ℝ qq5 qq1297 qq1298)
                                                                            have qq1300 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq1297 qq1298) qq1288
                                                                            have qq1301 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ qq1290 qq1296 (Cash.Proof.left0 _ _ _ _ _ qq1299 qq1300)
                                                                            have qq1302 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq290) rfl
                                                                            have qq1303 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 8, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq230) rfl
                                                                            let qq1304 := Cash.Proof.leaf ⟨0, 8, 0⟩ qq290
                                                                            let qq1305 := Cash.Proof.leaf ⟨16, 0, 0⟩ qq230
                                                                            have qq1306 := Cash.Proof.mulL _ _ _ _ _ _ qq1302 qq1303 (@Cash.Proof.aj ℝ qq5 qq1304 qq1305)
                                                                            have qq1307 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq292)) qq1306
                                                                            have qq1308 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) (⟨20, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq308) rfl
                                                                            have qq1309 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨20, 0, 0⟩) (⟨0, 40, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq305) rfl
                                                                            let qq1310 := Cash.Proof.leaf ⟨20, 0, 0⟩ qq308
                                                                            let qq1311 := Cash.Proof.leaf ⟨0, 40, 0⟩ qq305
                                                                            have qq1312 := Cash.Proof.mulL _ _ _ _ _ _ qq1308 qq1309 (@Cash.Proof.aj ℝ qq5 qq1310 qq1311)
                                                                            have qq1313 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq311)) qq1312
                                                                            have qq1314 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq1310 qq1304) (Cash.Proof.node qq1305 qq1311)
                                                                            have qq1315 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ qq5 qq1304 qq1310) (@Cash.Proof.aj ℝ qq5 qq1305 qq1311) qq1314
                                                                            have qq1316 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨320, 0, 0⟩) (⟨320, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq277) rfl
                                                                            have qq1317 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨320, 0, 0⟩) (⟨0, 640, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq274) rfl
                                                                            let qq1318 := Cash.Proof.leaf ⟨320, 0, 0⟩ qq277
                                                                            let qq1319 := Cash.Proof.leaf ⟨0, 640, 0⟩ qq274
                                                                            have qq1320 := Cash.Proof.mulL _ _ _ _ _ _ qq1316 qq1317 (@Cash.Proof.aj ℝ qq5 qq1318 qq1319)
                                                                            have qq1321 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq280)) qq1320
                                                                            let qq1322 := Cash.Proof.node qq1318 qq1310
                                                                            have qq1323 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq1318 qq1310) (@Cash.Proof.aj ℝ qq5 qq1322 qq1304)
                                                                            let qq1324 := Cash.Proof.node qq1311 qq1319
                                                                            have qq1325 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq5 qq1319 qq1311) (@Cash.Proof.aj ℝ qq5 qq1305 qq1324)
                                                                            have qq1326 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq1322 qq1304) (Cash.Proof.node qq1305 qq1324)
                                                                            have qq1327 := Cash.Proof.both _ _ _ _ _ _ _ qq1323 qq1325 qq1326
                                                                            have qq1328 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ qq1321 (Cash.Proof.hadd _ _ _ _ _ qq1307 qq1313 qq1315) qq1327
                                                                            have qq1329 := @Cash.Proof.aLeaf ℝ qq5 qq230 (⟨0, 20, 0⟩) (⟨16, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                                                            let qq1330 := Cash.Proof.node qq1279 qq321
                                                                            have qq1331 := @Cash.Proof.left1 ℝ _ qq1279 qq1284 qq1305 qq321 qq1330 qq1329 (@Cash.Proof.aj ℝ qq5 qq1279 qq321)
                                                                            have qq1332 := Cash.Proof.left1 _ _ _ _ _ qq1331 (@Cash.Proof.aj ℝ qq5 qq1283 qq1330)
                                                                            let qq1333 := Cash.Proof.node qq1283 qq1330
                                                                            have qq1334 := Cash.Proof.right0 _ _ _ _ _ qq1332 (@Cash.Proof.aj ℝ qq5 qq1333 qq1324)
                                                                            let qq1335 := Cash.Proof.node qq1294 qq1304
                                                                            have qq1336 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq1294 qq1304) (@Cash.Proof.aj ℝ qq5 qq1276 qq1335)
                                                                            let qq1337 := Cash.Proof.node qq1297 qq1322
                                                                            let qq1338 := Cash.Proof.node qq1276 qq1335
                                                                            have qq1339 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq1297 qq1322) qq1336 (@Cash.Proof.aj ℝ qq5 qq1337 qq1338)
                                                                            let qq1340 := Cash.Proof.node qq1333 qq1324
                                                                            have qq1341 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq1337 qq1338) qq1340
                                                                            have qq1342 := Cash.Proof.both _ _ _ _ _ _ _ qq1339 qq1334 qq1341
                                                                            have qq1343 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ qq1301 qq1328 qq1342
                                                                            have qq1344 := @Cash.Proof.ajs ℝ qq5 (Cash.Proof.leaf ⟨0, 49340709816548000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq1304
                                                                            let qq1345 := Cash.Proof.node qq1304 (Cash.Proof.leaf ⟨0, 49340709816548000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                            have qq1346 := Cash.Proof.right1 _ _ _ _ _ qq1344 (@Cash.Proof.aj ℝ qq5 qq1294 qq1345)
                                                                            let qq1347 := Cash.Proof.node qq1276 qq1263
                                                                            let qq1348 := Cash.Proof.node qq1294 qq1345
                                                                            have qq1349 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ qq5 qq1263 qq1276) qq1346 (@Cash.Proof.aj ℝ qq5 qq1347 qq1348)
                                                                            let qq1350 := Cash.Proof.node qq1268 qq1337
                                                                            let qq1351 := Cash.Proof.node qq1347 qq1348
                                                                            have qq1352 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq1268 qq1337) qq1349 (@Cash.Proof.aj ℝ qq5 qq1350 qq1351)
                                                                            have qq1353 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq1350 qq1351) qq1340
                                                                            have qq1354 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ qq1271 qq1343 (Cash.Proof.right0 _ _ _ _ _ qq1352 qq1353)
                                                                            have qq1355 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨20480, 0, 0⟩) (⟨0, 20480, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq353) rfl
                                                                            have qq1356 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨20480, 0, 0⟩) (⟨20480, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq351) rfl
                                                                            have qq1357 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨20480, 0, 0⟩) (⟨0, 20480, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq88) rfl
                                                                            let qq1358 := Cash.Proof.leaf ⟨20480, 0, 0⟩ qq351
                                                                            let qq1359 := Cash.Proof.leaf ⟨0, 20480, 0⟩ qq88
                                                                            have qq1360 := Cash.Proof.mulL _ _ _ _ _ _ qq1356 qq1357 (@Cash.Proof.aj ℝ qq5 qq1358 qq1359)
                                                                            let qq1361 := Cash.Proof.leaf ⟨0, 20480, 0⟩ qq353
                                                                            have qq1362 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq1358 qq1359) qq1361
                                                                            have qq1363 := Cash.Proof.heqMul _ _ _ qq364 (Cash.Proof.mulL _ _ _ _ _ _ qq1360 qq1355 qq1362)
                                                                            have qq1364 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 81920, 0⟩) (⟨0, 81920, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq257) rfl
                                                                            have qq1365 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 81920, 0⟩) (⟨40960, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq377) rfl
                                                                            let qq1366 := Cash.Proof.leaf ⟨0, 81920, 0⟩ qq257
                                                                            let qq1367 := Cash.Proof.leaf ⟨40960, 0, 0⟩ qq377
                                                                            have qq1368 := Cash.Proof.mulL _ _ _ _ _ _ qq1364 qq1365 (@Cash.Proof.aj ℝ qq5 qq1366 qq1367)
                                                                            have qq1369 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨327680, 0, 0⟩) (⟨327680, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq399) rfl
                                                                            have qq1370 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨327680, 0, 0⟩) (⟨0, 655360, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq396) rfl
                                                                            let qq1371 := Cash.Proof.leaf ⟨327680, 0, 0⟩ qq399
                                                                            let qq1372 := Cash.Proof.leaf ⟨0, 655360, 0⟩ qq396
                                                                            have qq1373 := Cash.Proof.mulL _ _ _ _ _ _ qq1369 qq1370 (@Cash.Proof.aj ℝ qq5 qq1371 qq1372)
                                                                            have qq1374 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq402)) qq1373
                                                                            let qq1375 := Cash.Proof.node qq1367 qq1371
                                                                            have qq1376 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq1367 qq1371) (@Cash.Proof.aj ℝ qq5 qq1366 qq1375)
                                                                            have qq1377 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq1366 qq1375) qq1372
                                                                            have qq1378 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq388 qq1368) qq1374 (Cash.Proof.right0 _ _ _ _ _ qq1376 qq1377)
                                                                            have qq1379 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2000000, 0, 0⟩) (⟨2000000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq88) rfl
                                                                            have qq1380 := Cash.Proof.mLeaf _ _ _ (⟨0, 6, 0⟩) (⟨2000000, 0, 0⟩) (⟨0, 12000000, 0⟩) qq54 rfl
                                                                            have qq1381 := Cash.Proof.mulL _ _ _ _ _ _ qq1379 qq1380 (@Cash.Proof.aj ℝ _ _ _)
                                                                            have qq1382 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2000000, 0, 0⟩) (⟨0, 2000000, 0⟩) qq417 rfl
                                                                            let qq1383 := Cash.Proof.leaf ⟨2000000, 0, 0⟩ qq88
                                                                            have qq1384 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq1383 (Cash.Proof.leaf ⟨0, 12000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 2000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                            have qq1385 := Cash.Proof.hmul _ _ _ _ _ qq413 (@Cash.Proof.hpos ℝ qq5 (⟨2000000, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq1381 qq1382 qq1384)
                                                                            let qq1386 := Cash.Proof.leaf ⟨160, 0, 0⟩ qq68
                                                                            let qq1387 := Cash.Proof.node qq1383 qq1386
                                                                            have qq1388 := @Cash.Proof.aj ℝ qq5 qq1387 (Cash.Proof.leaf ⟨0, 12000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                            have qq1389 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq1383 qq1386) qq1388
                                                                            let qq1390 := Cash.Proof.leaf ⟨0, 320, 0⟩ qq277
                                                                            let qq1391 := Cash.Proof.node qq1387 (Cash.Proof.leaf ⟨0, 12000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                            have qq1392 := Cash.Proof.right1 _ _ _ _ _ qq1389 (@Cash.Proof.aj ℝ qq5 qq1390 qq1391)
                                                                            have qq1393 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq1390 qq1391) (Cash.Proof.leaf ⟨0, 2000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                            have qq1394 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 320, 0⟩) (⟨0, 320, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq277) rfl
                                                                            have qq1395 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 320, 0⟩) (⟨160, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq68) rfl
                                                                            have qq1396 := @Cash.Proof.mulL ℝ _ qq278 qq432 (Cash.Proof.leaf ⟨0, 320, 0⟩ Cash.Proof.eps) qq1390 qq1386 (Cash.Proof.node qq1390 qq1386) qq1394 qq1395
                                                                              (@Cash.Proof.aj ℝ qq5 qq1390 qq1386)
                                                                            have qq1397 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ qq1385 (Cash.Proof.heqMul _ _ _ qq435 qq1396) (Cash.Proof.left0 _ _ _ _ _ qq1392 qq1393)
                                                                            let qq1398 := Cash.Proof.node qq1375 qq1387
                                                                            have qq1399 := @Cash.Proof.aj ℝ qq5 qq1398 (Cash.Proof.leaf ⟨0, 12000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                            have qq1400 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq1375 qq1387) qq1399
                                                                            let qq1401 := Cash.Proof.node qq1366 qq1390
                                                                            let qq1402 := Cash.Proof.node qq1398 (Cash.Proof.leaf ⟨0, 12000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                            have qq1403 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq1366 qq1390) qq1400 (@Cash.Proof.aj ℝ qq5 qq1401 qq1402)
                                                                            have qq1404 := @Cash.Proof.aj ℝ qq5 qq1372 (Cash.Proof.leaf ⟨0, 2000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                            have qq1405 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq1401 qq1402) (Cash.Proof.node qq1372 (Cash.Proof.leaf ⟨0, 2000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg
                                                                              (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                                                            have qq1406 := Cash.Proof.both _ _ _ _ _ _ _ qq1403 qq1404 qq1405
                                                                            have qq1407 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ qq1378 qq1397 qq1406
                                                                            have qq1408 := @Cash.Proof.aLeaf ℝ qq5 qq88 (⟨0, 20480, 0⟩) (⟨2000000, 0, 0⟩) (⟨1979520, 0, 0⟩) rfl
                                                                            let qq1409 := Cash.Proof.leaf ⟨1979520, 0, 0⟩ qq88
                                                                            have qq1410 := Cash.Proof.right0 _ _ _ _ _ qq1408 (@Cash.Proof.aj ℝ qq5 qq1409 qq1386)
                                                                            let qq1411 := Cash.Proof.node qq1409 qq1386
                                                                            have qq1412 := Cash.Proof.right1 _ _ _ _ _ qq1410 (@Cash.Proof.aj ℝ qq5 qq1375 qq1411)
                                                                            let qq1413 := Cash.Proof.node qq1375 qq1411
                                                                            have qq1414 := Cash.Proof.left1 _ _ _ _ _ qq1412 (@Cash.Proof.aj ℝ qq5 qq1358 qq1413)
                                                                            let qq1415 := Cash.Proof.node qq1358 qq1413
                                                                            have qq1416 := @Cash.Proof.aj ℝ qq5 qq1415 (Cash.Proof.leaf ⟨0, 12000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                            let qq1417 := Cash.Proof.node qq1415 (Cash.Proof.leaf ⟨0, 12000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                            have qq1418 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq1414 qq1416) (@Cash.Proof.aj ℝ qq5 qq1401 qq1417)
                                                                            have qq1419 := @Cash.Proof.aj ℝ qq5 qq1361 (Cash.Proof.leaf ⟨0, 2000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                            let qq1420 := Cash.Proof.node qq1361 (Cash.Proof.leaf ⟨0, 2000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                            have qq1421 := Cash.Proof.right1 _ _ _ _ _ qq1419 (@Cash.Proof.aj ℝ qq5 qq1372 qq1420)
                                                                            have qq1422 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq1401 qq1417) (Cash.Proof.node qq1372 qq1420)
                                                                            have qq1423 := Cash.Proof.both _ _ _ _ _ _ _ qq1418 qq1421 qq1422
                                                                            have qq1424 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq1363 qq1407 qq1423
                                                                            have qq1425 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 10240, 0⟩) (⟨0, 10240, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq476) rfl
                                                                            have qq1426 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 10240, 0⟩) (⟨0, 10240, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq88) rfl
                                                                            have qq1427 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 10240, 0⟩) (⟨10240, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq475) rfl
                                                                            have qq1428 := Cash.Proof.mulL _ _ _ _ _ _ qq1426 qq1427 (@Cash.Proof.aj ℝ _ _ _)
                                                                            let qq1429 := Cash.Proof.leaf ⟨0, 10240, 0⟩ qq88
                                                                            let qq1430 := Cash.Proof.leaf ⟨10240, 0, 0⟩ qq475
                                                                            let qq1431 := Cash.Proof.leaf ⟨0, 10240, 0⟩ qq476
                                                                            have qq1432 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq1429 qq1430) qq1431
                                                                            have qq1433 := Cash.Proof.heqMul _ _ _ qq494 (Cash.Proof.mulL _ _ _ _ _ _ qq1428 qq1425 qq1432)
                                                                            have qq1434 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 327680, 0⟩) (⟨0, 327680, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq399) rfl
                                                                            have qq1435 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 327680, 0⟩) (⟨163840, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq254) rfl
                                                                            let qq1436 := Cash.Proof.leaf ⟨0, 327680, 0⟩ qq399
                                                                            let qq1437 := Cash.Proof.leaf ⟨163840, 0, 0⟩ qq254
                                                                            have qq1438 := Cash.Proof.mulL _ _ _ _ _ _ qq1434 qq1435 (@Cash.Proof.aj ℝ qq5 qq1436 qq1437)
                                                                            let qq1439 := Cash.Proof.node qq1436 qq1429
                                                                            let qq1440 := Cash.Proof.node qq1430 qq1437
                                                                            have qq1441 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ qq5 qq1429 qq1436) (@Cash.Proof.aj ℝ qq5 qq1430 qq1437) (@Cash.Proof.aj ℝ qq5 qq1439 qq1440)
                                                                            have qq1442 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq1439 qq1440) qq1431
                                                                            have qq1443 := Cash.Proof.hadd _ _ _ _ _ qq1433 (Cash.Proof.heqMul _ _ _ qq515 qq1438) (Cash.Proof.left0 _ _ _ _ _ qq1441 qq1442)
                                                                            have qq1444 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq521) rfl
                                                                            have qq1445 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 4, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq290) rfl
                                                                            let qq1446 := Cash.Proof.leaf ⟨8, 0, 0⟩ qq290
                                                                            have qq1447 := Cash.Proof.mulL _ _ _ _ _ _ qq1444 qq1445 (@Cash.Proof.aj ℝ qq5 qq635 qq1446)
                                                                            have qq1448 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq609)) qq1447
                                                                            let qq1449 := Cash.Proof.node qq568 qq1446
                                                                            have qq1450 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ qq5 qq602 qq635) (@Cash.Proof.aj ℝ qq5 qq568 qq1446) (@Cash.Proof.aj ℝ qq5 qq637 qq1449)
                                                                            have qq1451 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq637 qq1449) qq567
                                                                            have qq1452 := Cash.Proof.hadd _ _ _ _ _ qq605 qq1448 (Cash.Proof.left0 _ _ _ _ _ qq1450 qq1451)
                                                                            have qq1453 := @Cash.Proof.hpos ℝ qq5 (⟨855009359048641988928, 0, 446424⟩) rfl
                                                                            have qq1454 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨855009359048641988928, 0, 446424⟩) (⟨0, 855009359048641988928, 446424⟩)
                                                                              (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps) rfl
                                                                            have qq1455 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨855009359048641988928, 0, 446424⟩) (⟨49340710528384000000, 0, 17856⟩) qq54 rfl
                                                                            have qq1456 := Cash.Proof.mulL _ _ _ _ _ _ qq1454 qq1455 (@Cash.Proof.aj ℝ _ _ _)
                                                                            have qq1457 := @Cash.Proof.ajs ℝ qq5 qq637 (Cash.Proof.leaf ⟨0, 855009359048641988928, 446424⟩ Cash.Proof.eps)
                                                                            have qq1458 := @Cash.Proof.aj ℝ qq5 qq1449 (Cash.Proof.leaf ⟨49340710528384000000, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                            let qq1459 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 855009359048641988928, 446424⟩ Cash.Proof.eps) qq637
                                                                            let qq1460 := Cash.Proof.node qq1449 (Cash.Proof.leaf ⟨49340710528384000000, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                            have qq1461 := Cash.Proof.both _ _ _ _ _ _ _ qq1457 qq1458 (@Cash.Proof.aj ℝ qq5 qq1459 qq1460)
                                                                            have qq1462 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq1459 qq1460) qq567
                                                                            have qq1463 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ qq1452 (Cash.Proof.hmul _ _ _ _ _ qq628 qq1453 qq1456)
                                                                              (Cash.Proof.left0 _ _ _ _ _ qq1461 qq1462)
                                                                            let qq1464 := Cash.Proof.node qq1440 qq1460
                                                                            have qq1465 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq1440 qq1460) (@Cash.Proof.aj ℝ qq5 qq1439 qq1464)
                                                                            let qq1466 := Cash.Proof.node qq1439 qq1464
                                                                            have qq1467 := Cash.Proof.right1 _ _ _ _ _ qq1465 (@Cash.Proof.aj ℝ qq5 qq1459 qq1466)
                                                                            let qq1468 := Cash.Proof.node qq567 qq1431
                                                                            have qq1469 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq1459 qq1466) qq1468
                                                                            have qq1470 := Cash.Proof.both _ _ _ _ _ _ _ qq1467 (@Cash.Proof.ajs ℝ qq5 qq1431 qq567) qq1469
                                                                            have qq1471 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ qq1443 qq1463 qq1470
                                                                            have qq1472 := @Cash.Proof.cLeaf ℝ qq5 qq399 (⟨327680, 0, 0⟩) (⟨0, 327680, 0⟩) rfl
                                                                            have qq1473 := @Cash.Proof.left1 ℝ _ qq1367 qq1371 qq1436 Cash.Proof.z qq1367 qq1472 (@Cash.Proof.azr ℝ qq5 qq1367)
                                                                            have qq1474 := @Cash.Proof.aLeaf ℝ qq5 qq88 (⟨1979520, 0, 0⟩) (⟨0, 10240, 0⟩) (⟨1969280, 0, 0⟩) rfl
                                                                            let qq1475 := Cash.Proof.leaf ⟨1969280, 0, 0⟩ qq88
                                                                            have qq1476 := Cash.Proof.left0 _ _ _ _ _ qq1474 (@Cash.Proof.aj ℝ qq5 qq1475 qq1386)
                                                                            let qq1477 := Cash.Proof.node qq1475 qq1386
                                                                            have qq1478 := Cash.Proof.both _ _ _ _ _ _ _ qq1473 qq1476 (@Cash.Proof.aj ℝ qq5 qq1367 qq1477)
                                                                            let qq1479 := Cash.Proof.node qq1367 qq1477
                                                                            have qq1480 := Cash.Proof.left1 _ _ _ _ _ qq1478 (@Cash.Proof.aj ℝ qq5 qq1358 qq1479)
                                                                            have qq1481 := @Cash.Proof.aLeaf ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 12000000, 0⟩)
                                                                              (⟨49340710528384000000, 0, 17856⟩) (⟨49340710314100000000, 0, 17856⟩) rfl
                                                                            have qq1482 := @Cash.Proof.aj ℝ qq5 qq1449 (Cash.Proof.leaf ⟨49340710314100000000, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                            let qq1483 := Cash.Proof.node qq1449 (Cash.Proof.leaf ⟨49340710314100000000, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                            have qq1484 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq1481 qq1482) (@Cash.Proof.aj ℝ qq5 qq1440 qq1483)
                                                                            let qq1485 := Cash.Proof.node qq1358 qq1479
                                                                            let qq1486 := Cash.Proof.node qq1440 qq1483
                                                                            have qq1487 := Cash.Proof.both _ _ _ _ _ _ _ qq1480 qq1484 (@Cash.Proof.aj ℝ qq5 qq1485 qq1486)
                                                                            let qq1488 := Cash.Proof.node qq635 qq1366
                                                                            let qq1489 := Cash.Proof.node qq1390 qq602
                                                                            have qq1490 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ qq5 qq1366 qq635) (@Cash.Proof.aj ℝ qq5 qq1390 qq602) (@Cash.Proof.aj ℝ qq5 qq1488 qq1489)
                                                                            let qq1491 := Cash.Proof.node qq1488 qq1489
                                                                            have qq1492 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.leaf ⟨0, 855009359048641988928, 446424⟩ Cash.Proof.eps) qq1491
                                                                            let qq1493 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 855009359048641988928, 446424⟩ Cash.Proof.eps) qq1491
                                                                            let qq1494 := Cash.Proof.node qq1485 qq1486
                                                                            have qq1495 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq1490 qq1492) qq1487 (@Cash.Proof.aj ℝ qq5 qq1493 qq1494)
                                                                            let qq1496 := Cash.Proof.node qq1468 qq1372
                                                                            have qq1497 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq5 qq1372 qq1468) (@Cash.Proof.aj ℝ qq5 qq1496 qq1420)
                                                                            have qq1498 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq1493 qq1494) (Cash.Proof.node qq1496 qq1420)
                                                                            have qq1499 := Cash.Proof.both _ _ _ _ _ _ _ qq1495 qq1497 qq1498
                                                                            have qq1500 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq1424 qq1471 qq1499
                                                                            have qq1501 := @Cash.Proof.aLeaf ℝ qq5 Cash.Proof.eps (⟨855009359048641542503, 0, 446424⟩) (⟨0, 855009359048641988928, 446424⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq1502 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq1262
                                                                            have qq1503 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨855009359048641542503, 0, 446424⟩ Cash.Proof.eps) qq1262 (Cash.Proof.leaf
                                                                              ⟨0, 855009359048641988928, 446424⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf
                                                                              ⟨0, 1, 0⟩ Cash.Proof.eps) qq1262) qq1501 qq1502
                                                                            have qq1504 := @Cash.Proof.cLeaf ℝ qq5 qq257 (⟨81920, 0, 0⟩) (⟨0, 81920, 0⟩) rfl
                                                                            let qq1505 := Cash.Proof.node qq1275 qq635
                                                                            have qq1506 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq1275 qq635) qq1504 (@Cash.Proof.azr ℝ qq5 qq1505)
                                                                            have qq1507 := @Cash.Proof.cLeaf ℝ qq5 qq277 (⟨320, 0, 0⟩) (⟨0, 320, 0⟩) rfl
                                                                            let qq1508 := Cash.Proof.node qq602 qq1310
                                                                            have qq1509 := Cash.Proof.both _ _ _ _ _ _ _ qq1507 (@Cash.Proof.ajs ℝ qq5 qq1310 qq602) (@Cash.Proof.azl ℝ qq5 qq1508)
                                                                            have qq1510 := Cash.Proof.both _ _ _ _ _ _ _ qq1506 qq1509 (@Cash.Proof.aj ℝ qq5 qq1505 qq1508)
                                                                            have qq1511 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq1262) (Cash.Proof.node qq1505 qq1508)
                                                                            have qq1512 := Cash.Proof.both _ _ _ _ _ _ _ qq1503 qq1510 qq1511
                                                                            have qq1513 := @Cash.Proof.aLeaf ℝ qq5 qq88 (⟨0, 2560, 0⟩) (⟨1969280, 0, 0⟩) (⟨1966720, 0, 0⟩) rfl
                                                                            have qq1514 := @Cash.Proof.cLeaf ℝ qq5 qq68 (⟨0, 160, 0⟩) (⟨160, 0, 0⟩) rfl
                                                                            let qq1515 := Cash.Proof.leaf ⟨1966720, 0, 0⟩ qq88
                                                                            have qq1516 := Cash.Proof.both _ _ _ _ _ _ _ qq1513 qq1514 (@Cash.Proof.azr ℝ qq5 qq1515)
                                                                            have qq1517 := Cash.Proof.right1 _ _ _ _ _ qq1516 (@Cash.Proof.aj ℝ qq5 qq1367 qq1515)
                                                                            have qq1518 := @Cash.Proof.aj ℝ qq5 qq1358 (Cash.Proof.node qq1367 qq1515)
                                                                            have qq1519 := @Cash.Proof.cLeaf ℝ qq5 qq254 (⟨0, 163840, 0⟩) (⟨163840, 0, 0⟩) rfl
                                                                            have qq1520 := @Cash.Proof.right1 ℝ _ qq1430 qq1437 qq1294 Cash.Proof.z qq1430 qq1519 (@Cash.Proof.azr ℝ qq5 qq1430)
                                                                            have qq1521 := @Cash.Proof.cLeaf ℝ qq5 qq290 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
                                                                            have qq1522 := @Cash.Proof.right1 ℝ _ qq568 qq1446 qq1304 Cash.Proof.z qq568 qq1521 (@Cash.Proof.azr ℝ qq5 qq568)
                                                                            have qq1523 := @Cash.Proof.aLeaf ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 49340709816548000000, 17856⟩)
                                                                              (⟨49340710314100000000, 0, 17856⟩) (⟨497552000000, 0, 17856⟩) rfl
                                                                            have qq1524 := @Cash.Proof.aj ℝ qq5 qq568 (Cash.Proof.leaf ⟨497552000000, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                            have qq1525 := Cash.Proof.both _ _ _ _ _ _ _ qq1522 qq1523 qq1524
                                                                            have qq1526 := @Cash.Proof.aj ℝ qq5 qq1430 (Cash.Proof.node qq568 (Cash.Proof.leaf ⟨497552000000, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                                                            have qq1527 := Cash.Proof.both _ _ _ _ _ _ _ qq1520 qq1525 qq1526
                                                                            have qq1528 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq1517 qq1518) qq1527 (@Cash.Proof.aj ℝ _ _ _)
                                                                            have qq1529 := Cash.Proof.both _ _ _ _ _ _ _ qq1512 qq1528 (@Cash.Proof.aj ℝ _ _ _)
                                                                            let qq1530 := Cash.Proof.node qq1372 qq1283
                                                                            have qq1531 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq5 qq1283 qq1372) (@Cash.Proof.aj ℝ qq5 qq1530 qq1330)
                                                                            let qq1532 := Cash.Proof.node qq1530 qq1330
                                                                            have qq1533 := Cash.Proof.right1 _ _ _ _ _ qq1531 (@Cash.Proof.aj ℝ qq5 qq1468 qq1532)
                                                                            have qq1534 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq1468 qq1532) (Cash.Proof.node qq1420 qq1324)
                                                                            have qq1535 := Cash.Proof.both _ _ _ _ _ _ _ qq1533 (@Cash.Proof.ajs ℝ qq5 qq1324 qq1420) qq1534
                                                                            have qq1536 := Cash.Proof.both _ _ _ _ _ _ _ qq1529 qq1535 (@Cash.Proof.aj ℝ _ _ _)
                                                                            have qq1537 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq1354 qq1500 qq1536
                                                                            have qq1538 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1310720, 0⟩) (⟨0, 1310720, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq88) rfl
                                                                            have qq1539 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1310720, 0⟩) (⟨655360, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq754) rfl
                                                                            have qq1540 := Cash.Proof.mulL _ _ _ _ _ _ qq1538 qq1539 (@Cash.Proof.aj ℝ _ _ _)
                                                                            let qq1541 := Cash.Proof.leaf ⟨0, 1310720, 0⟩ qq88
                                                                            let qq1542 := Cash.Proof.leaf ⟨655360, 0, 0⟩ qq754
                                                                            let qq1543 := Cash.Proof.node qq560 qq1542
                                                                            have qq1544 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq719 qq1541) qq1543
                                                                            have qq1545 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq719 qq1541) (@Cash.Proof.aj ℝ qq5 qq560 qq1542) qq1544
                                                                            have qq1547 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 20480, 0⟩) (⟨0, 20480, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq351) rfl
                                                                            have qq1548 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 20480, 0⟩) (⟨10240, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq476) rfl
                                                                            let qq1549 := Cash.Proof.leaf ⟨0, 20480, 0⟩ qq351
                                                                            let qq1550 := Cash.Proof.leaf ⟨10240, 0, 0⟩ qq476
                                                                            have qq1551 := Cash.Proof.mulL _ _ _ _ _ _ qq1547 qq1548 (@Cash.Proof.aj ℝ qq5 qq1549 qq1550)
                                                                            let qq1552 := Cash.Proof.node qq1549 qq1541
                                                                            have qq1553 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq5 qq1541 qq1549) (@Cash.Proof.aj ℝ qq5 qq719 qq1552)
                                                                            have qq1554 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq719 qq1552) (Cash.Proof.node qq1543 qq1550)
                                                                            have qq1555 := Cash.Proof.both _ _ _ _ _ _ _ qq1553 (@Cash.Proof.aj ℝ qq5 qq1543 qq1550) qq1554
                                                                            have qq1557 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 655360, 0⟩) (⟨0, 655360, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq88) rfl
                                                                            have qq1558 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 655360, 0⟩) (⟨0, 655360, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq754) rfl
                                                                            have qq1559 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 655360, 0⟩) (⟨655360, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq396) rfl
                                                                            let qq1560 := Cash.Proof.leaf ⟨0, 655360, 0⟩ qq754
                                                                            let qq1561 := Cash.Proof.leaf ⟨655360, 0, 0⟩ qq396
                                                                            have qq1562 := Cash.Proof.mulL _ _ _ _ _ _ qq1558 qq1559 (@Cash.Proof.aj ℝ qq5 qq1560 qq1561)
                                                                            let qq1563 := Cash.Proof.leaf ⟨0, 655360, 0⟩ qq88
                                                                            have qq1564 := @Cash.Proof.aj ℝ qq5 qq1563 (Cash.Proof.node qq1560 qq1561)
                                                                            have qq1565 := Cash.Proof.heqMul _ _ _ qq798 (Cash.Proof.mulL _ _ _ _ _ _ qq1557 qq1562 qq1564)
                                                                            have qq1566 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨20, 0, 0⟩) (⟨0, 20, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq308) rfl
                                                                            have qq1567 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) (⟨20, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq234) rfl
                                                                            have qq1568 := Cash.Proof.mulL _ _ _ _ _ _ qq1566 qq1567 (@Cash.Proof.aj ℝ _ _ _)
                                                                            have qq1569 := Cash.Proof.hmul _ _ _ _ _ qq874 (@Cash.Proof.hpos ℝ qq5 (⟨20, 0, 0⟩) rfl) qq1568
                                                                            have qq1570 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨640, 0, 0⟩) (⟨640, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq884) rfl
                                                                            have qq1571 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨640, 0, 0⟩) (⟨0, 1280, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq881) rfl
                                                                            let qq1572 := Cash.Proof.leaf ⟨640, 0, 0⟩ qq884
                                                                            let qq1573 := Cash.Proof.leaf ⟨0, 1280, 0⟩ qq881
                                                                            have qq1574 := Cash.Proof.mulL _ _ _ _ _ _ qq1570 qq1571 (@Cash.Proof.aj ℝ qq5 qq1572 qq1573)
                                                                            have qq1575 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq887)) qq1574
                                                                            let qq1576 := Cash.Proof.leaf ⟨20, 0, 0⟩ qq234
                                                                            let qq1577 := Cash.Proof.node qq1576 qq1572
                                                                            have qq1578 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq1576 qq1572) (@Cash.Proof.aj ℝ qq5 qq1577 qq1573)
                                                                            let qq1579 := Cash.Proof.leaf ⟨0, 20, 0⟩ qq308
                                                                            have qq1580 := @Cash.Proof.aj ℝ qq5 qq1579 (Cash.Proof.node qq1577 qq1573)
                                                                            have qq1581 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ qq1569 qq1575 (Cash.Proof.left1 _ _ _ _ _ qq1578 qq1580)
                                                                            let qq1582 := Cash.Proof.node qq1561 qq1577
                                                                            have qq1583 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq1561 qq1577) (@Cash.Proof.aj ℝ qq5 qq1560 qq1582)
                                                                            let qq1584 := Cash.Proof.node qq1560 qq1582
                                                                            have qq1585 := Cash.Proof.right0 _ _ _ _ _ qq1583 (@Cash.Proof.aj ℝ qq5 qq1584 qq1573)
                                                                            have qq1586 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq1579 qq1563) (Cash.Proof.node qq1584 qq1573)
                                                                            have qq1587 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ qq5 qq1563 qq1579) qq1585 qq1586
                                                                            have qq1588 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq1565 qq1581 qq1587
                                                                            have qq1589 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2560, 0, 0⟩) (⟨2560, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq91) rfl
                                                                            have qq1590 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2560, 0, 0⟩) (⟨0, 5120, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq906) rfl
                                                                            let qq1591 := Cash.Proof.leaf ⟨2560, 0, 0⟩ qq91
                                                                            let qq1592 := Cash.Proof.leaf ⟨0, 5120, 0⟩ qq906
                                                                            have qq1593 := Cash.Proof.mulL _ _ _ _ _ _ qq1589 qq1590 (@Cash.Proof.aj ℝ qq5 qq1591 qq1592)
                                                                            have qq1594 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq910)) qq1593
                                                                            let qq1595 := Cash.Proof.node qq1591 qq937
                                                                            let qq1596 := Cash.Proof.node qq938 qq1592
                                                                            have qq1597 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq1591 qq937) (@Cash.Proof.ajs ℝ qq5 qq1592 qq938) (@Cash.Proof.aj ℝ qq5 qq1595 qq1596)
                                                                            have qq1598 := @Cash.Proof.aj ℝ qq5 qq940 (Cash.Proof.node qq1595 qq1596)
                                                                            have qq1599 := Cash.Proof.hadd _ _ _ _ _ qq1594 qq942 (Cash.Proof.right1 _ _ _ _ _ qq1597 qq1598)
                                                                            let qq1600 := Cash.Proof.node qq940 qq1579
                                                                            have qq1601 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq5 qq1579 qq940) (@Cash.Proof.aj ℝ qq5 qq1600 qq1563)
                                                                            let qq1602 := Cash.Proof.node qq1582 qq1595
                                                                            have qq1603 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq1582 qq1595) (@Cash.Proof.aj ℝ qq5 qq1560 qq1602)
                                                                            let qq1604 := Cash.Proof.node qq1560 qq1602
                                                                            let qq1605 := Cash.Proof.node qq1573 qq1596
                                                                            have qq1606 := Cash.Proof.both _ _ _ _ _ _ _ qq1603 (@Cash.Proof.aj ℝ qq5 qq1573 qq1596) (@Cash.Proof.aj ℝ qq5 qq1604 qq1605)
                                                                            have qq1607 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq1600 qq1563) (Cash.Proof.node qq1604 qq1605)
                                                                            have qq1608 := Cash.Proof.both _ _ _ _ _ _ _ qq1601 qq1606 qq1607
                                                                            have qq1609 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ qq1588 qq1599 qq1608
                                                                            have qq1610 := @Cash.Proof.cLeaf ℝ qq5 qq754 (⟨655360, 0, 0⟩) (⟨0, 655360, 0⟩) rfl
                                                                            have qq1611 := Cash.Proof.left1 _ _ _ _ _ qq1610 (@Cash.Proof.azr ℝ qq5 qq560)
                                                                            let qq1612 := Cash.Proof.node qq560 qq1550
                                                                            have qq1613 := @Cash.Proof.left0 ℝ _ qq1543 qq1550 qq1560 qq560 qq1612 qq1611 (@Cash.Proof.aj ℝ qq5 qq560 qq1550)
                                                                            have qq1614 := Cash.Proof.right0 _ _ _ _ _ qq1613 (@Cash.Proof.aj ℝ qq5 qq1612 qq1602)
                                                                            let qq1615 := Cash.Proof.node qq1612 qq1602
                                                                            have qq1616 := Cash.Proof.right0 _ _ _ _ _ qq1614 (@Cash.Proof.aj ℝ qq5 qq1615 qq1605)
                                                                            let qq1617 := Cash.Proof.node qq719 qq1579
                                                                            have qq1618 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq719 qq1579) (@Cash.Proof.aj ℝ qq5 qq940 qq1617)
                                                                            have qq1619 := @Cash.Proof.aLeaf ℝ qq5 qq88 (⟨0, 1310720, 0⟩) (⟨0, 655360, 0⟩) (⟨0, 1966080, 0⟩) rfl
                                                                            let qq1620 := Cash.Proof.leaf ⟨0, 1966080, 0⟩ qq88
                                                                            have qq1621 := Cash.Proof.left1 _ _ _ _ _ qq1619 (@Cash.Proof.aj ℝ qq5 qq1549 qq1620)
                                                                            let qq1622 := Cash.Proof.node qq940 qq1617
                                                                            let qq1623 := Cash.Proof.node qq1549 qq1620
                                                                            have qq1624 := Cash.Proof.both _ _ _ _ _ _ _ qq1618 qq1621 (@Cash.Proof.aj ℝ qq5 qq1622 qq1623)
                                                                            have qq1625 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq1622 qq1623) (Cash.Proof.node qq1615 qq1605)
                                                                            have qq1626 := Cash.Proof.both _ _ _ _ _ _ _ qq1624 qq1616 qq1625
                                                                            have qq1628 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 10240, 0⟩) (⟨0, 10240, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq475) rfl
                                                                            have qq1629 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 10240, 0⟩) (⟨5120, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq906) rfl
                                                                            let qq1630 := Cash.Proof.leaf ⟨0, 10240, 0⟩ qq475
                                                                            let qq1631 := Cash.Proof.leaf ⟨5120, 0, 0⟩ qq906
                                                                            have qq1632 := Cash.Proof.mulL _ _ _ _ _ _ qq1628 qq1629 (@Cash.Proof.aj ℝ qq5 qq1630 qq1631)
                                                                            let qq1633 := Cash.Proof.node qq1630 qq558
                                                                            have qq1634 := @Cash.Proof.aj ℝ qq5 qq1633 (Cash.Proof.node qq1631 qq1028)
                                                                            have qq1635 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq1630 qq558) (@Cash.Proof.aj ℝ qq5 qq1631 qq1028) qq1634
                                                                            have qq1636 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq1020 qq1632) qq1034 qq1635
                                                                            have qq1637 := @Cash.Proof.right1 ℝ _ qq1631 qq1028 (Cash.Proof.leaf ⟨0, 2, 0⟩ qq992) Cash.Proof.z qq1631 qq1027 (@Cash.Proof.azr ℝ qq5 qq1631)
                                                                            have qq1638 := Cash.Proof.left1 _ _ _ _ _ qq1637 (@Cash.Proof.aj ℝ qq5 qq1005 qq1631)
                                                                            let qq1639 := Cash.Proof.node qq1005 qq1631
                                                                            have qq1640 := Cash.Proof.right1 _ _ _ _ _ qq1638 (@Cash.Proof.aj ℝ qq5 qq1633 qq1639)
                                                                            have qq1641 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ qq1007 qq1636 qq1640
                                                                            have qq1642 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2560, 0⟩) (⟨0, 2560, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq84) rfl
                                                                            have qq1643 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2560, 0⟩) (⟨1280, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq881) rfl
                                                                            let qq1644 := Cash.Proof.leaf ⟨0, 2560, 0⟩ qq84
                                                                            let qq1645 := Cash.Proof.leaf ⟨1280, 0, 0⟩ qq881
                                                                            have qq1646 := Cash.Proof.mulL _ _ _ _ _ _ qq1642 qq1643 (@Cash.Proof.aj ℝ qq5 qq1644 qq1645)
                                                                            let qq1647 := Cash.Proof.node qq1645 qq1639
                                                                            have qq1648 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq1644 qq1633) qq1647
                                                                            have qq1649 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq1644 qq1633) (@Cash.Proof.aj ℝ qq5 qq1645 qq1639) qq1648
                                                                            have qq1650 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ qq983 qq1646) qq1641 qq1649
                                                                            have qq1651 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 40960, 0⟩) (⟨0, 40960, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq377) rfl
                                                                            have qq1652 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 40960, 0⟩) (⟨20480, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq353) rfl
                                                                            have qq1653 := Cash.Proof.mulL _ _ _ _ _ _ qq1651 qq1652 (@Cash.Proof.aj ℝ _ _ _)
                                                                            have qq1654 := @Cash.Proof.hpos ℝ qq5 (⟨497552000000, 0, 17856⟩) rfl
                                                                            have qq1655 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨497552000000, 0, 17856⟩) (⟨0, 497552000000, 17856⟩) qq54 rfl
                                                                            have qq1656 := Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 248775⟩) (⟨497552000000, 0, 17856⟩) (⟨2000000, 0, 0⟩) qq417 rfl
                                                                            have qq1657 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.leaf ⟨0, 497552000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                            have qq1658 := Cash.Proof.hmul _ _ _ _ _ qq1073 qq1654 (Cash.Proof.mulL _ _ _ _ _ _ qq1655 qq1656 qq1657)
                                                                            let qq1659 := Cash.Proof.leaf ⟨0, 40960, 0⟩ qq377
                                                                            have qq1660 := @Cash.Proof.aj ℝ qq5 qq1659 (Cash.Proof.leaf ⟨0, 497552000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                            let qq1661 := Cash.Proof.leaf ⟨20480, 0, 0⟩ qq353
                                                                            have qq1662 := @Cash.Proof.aj ℝ qq5 qq1661 (Cash.Proof.leaf ⟨2000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                            let qq1663 := Cash.Proof.node qq1661 (Cash.Proof.leaf ⟨2000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                            have qq1664 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq1659 (Cash.Proof.leaf ⟨0, 497552000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) qq1663
                                                                            have qq1665 := Cash.Proof.both _ _ _ _ _ _ _ qq1660 qq1662 qq1664
                                                                            have qq1666 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ qq1053 qq1653) qq1658 qq1665
                                                                            have qq1667 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 640, 0⟩) (⟨0, 640, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq88) rfl
                                                                            have qq1668 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 640, 0⟩) (⟨0, 640, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq884) rfl
                                                                            have qq1669 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 640, 0⟩) (⟨640, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq274) rfl
                                                                            let qq1670 := Cash.Proof.leaf ⟨0, 640, 0⟩ qq884
                                                                            let qq1671 := Cash.Proof.leaf ⟨640, 0, 0⟩ qq274
                                                                            have qq1672 := Cash.Proof.mulL _ _ _ _ _ _ qq1668 qq1669 (@Cash.Proof.aj ℝ qq5 qq1670 qq1671)
                                                                            let qq1673 := Cash.Proof.leaf ⟨0, 640, 0⟩ qq88
                                                                            have qq1674 := @Cash.Proof.aj ℝ qq5 qq1673 (Cash.Proof.node qq1670 qq1671)
                                                                            have qq1675 := Cash.Proof.heqMul _ _ _ qq1133 (Cash.Proof.mulL _ _ _ _ _ _ qq1667 qq1672 qq1674)
                                                                            have qq1676 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 80, 0⟩) (⟨0, 80, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq71) rfl
                                                                            have qq1677 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 80, 0⟩) (⟨40, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq305) rfl
                                                                            let qq1678 := Cash.Proof.leaf ⟨0, 80, 0⟩ qq71
                                                                            let qq1679 := Cash.Proof.leaf ⟨40, 0, 0⟩ qq305
                                                                            have qq1680 := Cash.Proof.mulL _ _ _ _ _ _ qq1676 qq1677 (@Cash.Proof.aj ℝ qq5 qq1678 qq1679)
                                                                            let qq1681 := Cash.Proof.node qq1679 qq1671
                                                                            have qq1682 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq1679 qq1671) (@Cash.Proof.aj ℝ qq5 qq1670 qq1681)
                                                                            have qq1683 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq1678 qq1673) (Cash.Proof.node qq1670 qq1681)
                                                                            have qq1684 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq1678 qq1673) qq1682 qq1683
                                                                            have qq1685 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq1114 qq1680) qq1675 qq1684
                                                                            have qq1686 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ qq1094 qq1101) qq1685 (@Cash.Proof.both ℝ _ qq1100 qq1083 _ _ _ _ _
                                                                              (@Cash.Proof.right0 ℝ _ qq1678 qq1673 qq1100 _ _ (@Cash.Proof.ajs ℝ _ qq1100 qq1678) (@Cash.Proof.aj ℝ _ _ qq1673))
                                                                              (@Cash.Proof.right1 ℝ _ qq1670 qq1681 qq1083 _ _ (@Cash.Proof.aj ℝ _ qq1083 qq1681) (@Cash.Proof.aj ℝ _ qq1670 _)) (@Cash.Proof.aj ℝ _ _ _))
                                                                            let qq1687 := Cash.Proof.node qq1659 qq1673
                                                                            have qq1688 := @Cash.Proof.aj ℝ qq5 qq1687 (Cash.Proof.leaf ⟨0, 497552000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                            have qq1689 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq1659 qq1673) qq1688
                                                                            let qq1690 := Cash.Proof.node qq1678 qq1100
                                                                            let qq1691 := Cash.Proof.node qq1687 (Cash.Proof.leaf ⟨0, 497552000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                            have qq1692 := Cash.Proof.right1 _ _ _ _ _ qq1689 (@Cash.Proof.aj ℝ qq5 qq1690 qq1691)
                                                                            let qq1693 := Cash.Proof.node qq1083 qq1681
                                                                            let qq1694 := Cash.Proof.node qq1663 qq1693
                                                                            have qq1695 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq1663 qq1693) (@Cash.Proof.aj ℝ qq5 qq1670 qq1694)
                                                                            have qq1696 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq1690 qq1691) (Cash.Proof.node qq1670 qq1694)
                                                                            have qq1697 := Cash.Proof.both _ _ _ _ _ _ _ qq1692 qq1695 qq1696
                                                                            have qq1698 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ qq1666 qq1686 qq1697
                                                                            let qq1699 := Cash.Proof.node qq1644 qq1100
                                                                            have qq1700 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq1644 qq1100) (@Cash.Proof.aj ℝ qq5 qq1678 qq1699)
                                                                            have qq1701 := @Cash.Proof.aj ℝ qq5 qq558 (Cash.Proof.leaf ⟨0, 497552000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                            let qq1702 := Cash.Proof.node qq558 (Cash.Proof.leaf ⟨0, 497552000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                            have qq1703 := Cash.Proof.left1 _ _ _ _ _ qq1701 (@Cash.Proof.aj ℝ qq5 qq1630 qq1702)
                                                                            let qq1704 := Cash.Proof.node qq1630 qq1702
                                                                            have qq1705 := Cash.Proof.right1 _ _ _ _ _ qq1703 (@Cash.Proof.aj ℝ qq5 qq1687 qq1704)
                                                                            let qq1706 := Cash.Proof.node qq1678 qq1699
                                                                            let qq1707 := Cash.Proof.node qq1687 qq1704
                                                                            have qq1708 := Cash.Proof.both _ _ _ _ _ _ _ qq1700 qq1705 (@Cash.Proof.aj ℝ qq5 qq1706 qq1707)
                                                                            let qq1709 := Cash.Proof.node qq1647 qq1694
                                                                            have qq1710 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq1647 qq1694) (@Cash.Proof.aj ℝ qq5 qq1670 qq1709)
                                                                            have qq1711 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq1706 qq1707) (Cash.Proof.node qq1670 qq1709)
                                                                            have qq1712 := Cash.Proof.both _ _ _ _ _ _ _ qq1708 qq1710 qq1711
                                                                            have qq1713 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ qq1650 qq1698 qq1712
                                                                            let qq1714 := Cash.Proof.node qq555 qq1579
                                                                            have qq1715 := @Cash.Proof.left0 ℝ _ qq719 qq1579 qq1100 qq555 qq1714 qq1176 (@Cash.Proof.aj ℝ qq5 qq555 qq1579)
                                                                            let qq1716 := Cash.Proof.node qq1644 qq940
                                                                            have qq1717 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ qq5 qq940 qq1644) qq1715 (@Cash.Proof.aj ℝ qq5 qq1716 qq1714)
                                                                            have qq1718 := @Cash.Proof.aj ℝ qq5 qq1678 (Cash.Proof.node qq1716 qq1714)
                                                                            have qq1719 := @Cash.Proof.aLeaf ℝ qq5 qq88 (⟨0, 1966080, 0⟩) (⟨0, 640, 0⟩) (⟨0, 1966720, 0⟩) rfl
                                                                            let qq1720 := Cash.Proof.leaf ⟨0, 1966720, 0⟩ qq88
                                                                            have qq1721 := Cash.Proof.right1 _ _ _ _ _ qq1719 (@Cash.Proof.aj ℝ qq5 qq1659 qq1720)
                                                                            let qq1722 := Cash.Proof.node qq1659 qq1720
                                                                            have qq1723 := Cash.Proof.left1 _ _ _ _ _ qq1721 (@Cash.Proof.aj ℝ qq5 qq1549 qq1722)
                                                                            have qq1724 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq1549 qq1722) qq1704
                                                                            have qq1725 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq1717 qq1718) (Cash.Proof.right0 _ _ _ _ _ qq1723 qq1724) (@Cash.Proof.aj ℝ _ _ _)
                                                                            have qq1726 := @Cash.Proof.cLeaf ℝ qq5 qq884 (⟨640, 0, 0⟩) (⟨0, 640, 0⟩) rfl
                                                                            have qq1727 := @Cash.Proof.left1 ℝ _ qq1576 qq1572 qq1670 Cash.Proof.z qq1576 qq1726 (@Cash.Proof.azr ℝ qq5 qq1576)
                                                                            let qq1728 := Cash.Proof.node qq1561 qq1576
                                                                            have qq1729 := @Cash.Proof.left1 ℝ _ qq1561 qq1577 qq1670 qq1576 qq1728 qq1727 (@Cash.Proof.aj ℝ qq5 qq1561 qq1576)
                                                                            have qq1730 := Cash.Proof.left0 _ _ _ _ _ qq1729 (@Cash.Proof.aj ℝ qq5 qq1728 qq1595)
                                                                            have qq1731 := @Cash.Proof.aj ℝ qq5 qq1612 (Cash.Proof.node qq1728 qq1595)
                                                                            have qq1732 := @Cash.Proof.cLeaf ℝ qq5 qq881 (⟨0, 1280, 0⟩) (⟨1280, 0, 0⟩) rfl
                                                                            have qq1733 := @Cash.Proof.cLeaf ℝ qq5 qq906 (⟨0, 5120, 0⟩) (⟨5120, 0, 0⟩) rfl
                                                                            have qq1734 := @Cash.Proof.both ℝ _ qq938 qq1592 qq1005 qq1631 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1196 qq1733 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1735 := @Cash.Proof.both ℝ _ qq1573 qq1596 qq1645 qq1639 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1732 qq1734 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1736 := @Cash.Proof.right0 ℝ _ qq1647 qq1694 qq1605 Cash.Proof.z qq1694 qq1735 (@Cash.Proof.azl ℝ qq5 qq1694)
                                                                            have qq1737 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq1730 qq1731) qq1736 (@Cash.Proof.aj ℝ _ _ qq1694)
                                                                            have qq1738 := Cash.Proof.both _ _ _ _ _ _ _ qq1725 qq1737 (@Cash.Proof.aj ℝ _ _ _)
                                                                            have qq1740 := @Cash.Proof.cLeaf ℝ qq5 qq71 (⟨80, 0, 0⟩) (⟨0, 80, 0⟩) rfl
                                                                            have qq1741 := @Cash.Proof.left1 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq1262 qq1678 Cash.Proof.z (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq1740 qq1205
                                                                            have qq1742 := @Cash.Proof.cLeaf ℝ qq5 qq84 (⟨2560, 0, 0⟩) (⟨0, 2560, 0⟩) rfl
                                                                            have qq1743 := @Cash.Proof.both ℝ _ qq1275 qq635 qq1644 qq940 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1742 qq1208 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1744 := @Cash.Proof.cLeaf ℝ qq5 qq308 (⟨20, 0, 0⟩) (⟨0, 20, 0⟩) rfl
                                                                            have qq1745 := Cash.Proof.both _ _ _ _ _ _ _ qq1084 qq1744 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1746 := @Cash.Proof.both ℝ _ qq1505 qq1508 qq1716 qq1714 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1743 qq1745 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1747 := @Cash.Proof.both ℝ _ (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq1262) (Cash.Proof.node qq1505 qq1508) qq1678
                                                                              (Cash.Proof.node qq1716 qq1714) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) Cash.Proof.z (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq1741 qq1746 qq1205
                                                                            have qq1748 := @Cash.Proof.cLeaf ℝ qq5 qq351 (⟨20480, 0, 0⟩) (⟨0, 20480, 0⟩) rfl
                                                                            have qq1749 := @Cash.Proof.cLeaf ℝ qq5 qq377 (⟨40960, 0, 0⟩) (⟨0, 40960, 0⟩) rfl
                                                                            have qq1750 := @Cash.Proof.cLeaf ℝ qq5 qq88 (⟨1966720, 0, 0⟩) (⟨0, 1966720, 0⟩) rfl
                                                                            have qq1751 := Cash.Proof.both _ _ _ _ _ _ _ qq1749 qq1750 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1752 := @Cash.Proof.both ℝ _ qq1358 (Cash.Proof.node qq1367 qq1515) qq1549 qq1722 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1748 qq1751
                                                                              (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1753 := @Cash.Proof.cLeaf ℝ qq5 qq475 (⟨10240, 0, 0⟩) (⟨0, 10240, 0⟩) rfl
                                                                            have qq1754 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨497552000000, 0, 17856⟩)
                                                                              (⟨0, 497552000000, 17856⟩) rfl
                                                                            have qq1755 := Cash.Proof.both _ _ _ _ _ _ _ qq1221 qq1754 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1756 := Cash.Proof.both _ _ _ _ _ _ _ qq1753 qq1755 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1757 := Cash.Proof.both _ _ _ _ _ _ _ qq1752 qq1756 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1758 := Cash.Proof.both _ _ _ _ _ _ _ qq1747 qq1757 qq1205
                                                                            have qq1759 := @Cash.Proof.cLeaf ℝ qq5 qq476 (⟨0, 10240, 0⟩) (⟨10240, 0, 0⟩) rfl
                                                                            have qq1760 := Cash.Proof.both _ _ _ _ _ _ _ qq1228 qq1759 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1761 := @Cash.Proof.cLeaf ℝ qq5 qq396 (⟨0, 655360, 0⟩) (⟨655360, 0, 0⟩) rfl
                                                                            have qq1762 := @Cash.Proof.cLeaf ℝ qq5 qq234 (⟨0, 20, 0⟩) (⟨20, 0, 0⟩) rfl
                                                                            have qq1763 := @Cash.Proof.both ℝ _ qq1372 qq1283 qq1561 qq1576 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1761 qq1762 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1764 := @Cash.Proof.cLeaf ℝ qq5 qq91 (⟨0, 2560, 0⟩) (⟨2560, 0, 0⟩) rfl
                                                                            have qq1765 := @Cash.Proof.both ℝ _ qq1279 qq321 qq1591 qq937 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1764 qq1235 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1766 := @Cash.Proof.both ℝ _ qq1530 qq1330 qq1728 qq1595 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1763 qq1765 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1767 := @Cash.Proof.both ℝ _ qq1468 qq1532 qq1612 (Cash.Proof.node qq1728 qq1595) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1760 qq1766
                                                                              (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1768 := @Cash.Proof.cLeaf ℝ qq5 qq305 (⟨0, 40, 0⟩) (⟨40, 0, 0⟩) rfl
                                                                            have qq1769 := @Cash.Proof.cLeaf ℝ qq5 qq274 (⟨0, 640, 0⟩) (⟨640, 0, 0⟩) rfl
                                                                            have qq1770 := @Cash.Proof.both ℝ _ qq1311 qq1319 qq1679 qq1671 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1768 qq1769 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1771 := @Cash.Proof.right1 ℝ _ qq1083 qq1681 qq1324 Cash.Proof.z qq1083 qq1770 (@Cash.Proof.azr ℝ qq5 qq1083)
                                                                            have qq1772 := @Cash.Proof.cLeaf ℝ qq5 qq353 (⟨0, 20480, 0⟩) (⟨20480, 0, 0⟩) rfl
                                                                            have qq1773 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 2000000, 0⟩)
                                                                              (⟨2000000, 0, 0⟩) rfl
                                                                            have qq1774 := Cash.Proof.both _ _ _ _ _ _ _ qq1772 qq1773 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1775 := Cash.Proof.both _ _ _ _ _ _ _ qq1774 qq1771 (@Cash.Proof.azl ℝ qq5 qq1083)
                                                                            have qq1776 := Cash.Proof.both _ _ _ _ _ _ _ qq1767 qq1775 (@Cash.Proof.azl ℝ qq5 qq1083)
                                                                            have qq1777 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq1083
                                                                            have qq1778 := Cash.Proof.both _ _ _ _ _ _ _ qq1758 qq1776 qq1777
                                                                            have qq1781 := @Cash.Proof.ajs ℝ qq5 qq15 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                                                            have qq1782 := Cash.Proof.left0 _ _ _ _ _ qq1251 (@Cash.Proof.azl ℝ qq5 qq1083)
                                                                            have qq1783 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ qq23 qq525) qq1086 (@Cash.Proof.azr ℝ _ _)
                                                                            have qq1784 := Cash.Proof.both _ _ _ _ _ _ _ qq23 qq1086 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1785 := Cash.Proof.left0 _ _ _ _ _ qq1251 (@Cash.Proof.azl ℝ qq5 qq15)
                                                                            have qq1786 := @Cash.Proof.cLeaf ℝ qq5 qq10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            have qq1787 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq10) (Cash.Proof.leaf
                                                                              ⟨0, 1, 0⟩ Cash.Proof.eps) qq11 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq23 qq1786 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1788 := @Cash.L.topD ℝ qq5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq10))
                                                                            have qq1790 := fun (qq1 : (¬(1 + qq3 ^ 8) * Env.delta qq2 ≤ qq4 :)) => have qq736 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq735
                                                                              (@Cash.Proof.negLE ℝ _ _ qq4 qq1) :); have qq746 := (Cash.L.negD _ _ 2 qq745 (Cash.L.negD _ _ 1 qq741 (Cash.L.packD _ _ qq736)) :); have qq749 := (fun
                                                                              (qq714 : Cash.L.D qq720 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq721 qq564 qq747 qq722 _ 1 1 _ (@Cash.L.topD ℝ qq5 qq717) (Cash.L.packD _ _ qq576) qq746 qq714
                                                                              (@Eq.refl Bool true) :); have qq750 := (@Cash.L.unpackD ℝ qq5 qq720 Cash.Proof.Kind.gt (Cash.L.refute _ _ qq749) :);
                                                                              have qq768 := (Cash.Proof.hadd _ _ _ _ _ qq750 (Cash.Proof.heqMul _ _ _ qq764 qq767) (@Cash.Proof.both ℝ _ qq719 qq560 _ _ _ _ _ (@Cash.Proof.aj ℝ _ qq719 _)
                                                                              (@Cash.Proof.aj ℝ _ qq560 _) (@Cash.Proof.aj ℝ _ _ _)) :); have qq785 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ qq768 (Cash.Proof.heqMul _ _ _ qq779 qq784)
                                                                              (@Cash.Proof.both ℝ _ _ _ qq782 qq783 _ _ _ (@Cash.Proof.left1 ℝ _ qq719 _ qq782 _ _ (@Cash.Proof.ajs ℝ _ _ qq782) (@Cash.Proof.aj ℝ _ qq719 _))
                                                                              (@Cash.Proof.aj ℝ _ _ qq783) (@Cash.Proof.aj ℝ _ _ _)) :); have qq971 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq785 qq954
                                                                              (Cash.Proof.both _ _ _ _ _ _ _ qq969 qq961 qq970) :); have qq1203 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq971 qq1174 qq1202 :);
                                                                              have qq1249 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq713 qq1203 qq1248 :); have qq1255 := (Cash.L.negD _ _ 1 qq1254
                                                                              (Cash.L.packD _ Cash.Proof.Kind.gt qq1249) :); have qq1546 := (Cash.Proof.hadd _ _ _ _ _ qq750 (Cash.Proof.heqMul _ _ _ qq764 qq1540) qq1545 :);
                                                                              have qq1556 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ qq1546 (Cash.Proof.heqMul _ _ _ qq779 qq1551) qq1555 :);
                                                                              have qq1627 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq1556 qq1609 qq1626 :);
                                                                              have qq1739 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq1627 qq1713 qq1738 :);
                                                                              have qq1779 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq1537 qq1739 qq1778 :); have qq1780 := (Cash.L.negD _ _ 1
                                                                              (@Cash.Proof.both ℝ _ _ qq1083 _ _ _ _ _ qq1251 qq1250 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)) (Cash.L.packD _ Cash.Proof.Kind.gt qq1779) :);
                                                                              (Cash.L.Triangle.conflict _ _ _ _ _ _ _ _ _ _ _ qq1781 (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq22) (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq15)
                                                                                 (@Cash.L.linkOne ℝ qq5 Cash.L.Rules.realLaw) qq1782 qq1783 qq1784 qq1785 qq20 _ _ _ 2 2 7 (Cash.L.refute _ _ qq46) (@Cash.L.topD ℝ qq5 qq15) qq47 qq1255 qq1780
                                                                                 (Cash.L.negD _ _ _ qq1787 qq1788) (@Eq.refl Bool true) :)
                                                                            exact Classical.byContradiction qq1790))
