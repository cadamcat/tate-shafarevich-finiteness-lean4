-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.Arch.ImageTor
public import OAI.NumberTheory.ShaAV.SF.Arch.DescentStep

/- Modified from ShaFiniteness.Arch.Foil; see also credits in ShaFiniteness. -/

/-!
# The tapered comparator
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Arch

open OAI.NumberTheory.RankCircuits NSA OAI.NumberTheory.HeckeWeil.AR Stage Obj ParamV ProbabilityTheory Photon Jets

variable (u : ParamV)

def bevelV := (2*C0) / rowsV u

lemma bevel_posV : 0 < bevelV u := by (set_option backward.isDefEq.respectTransparency false in
                                       have q2 := HeckeWeil.Money.DB.rpPos _ (Nat.cast u.base.t) (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                       have q3 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u.base))
                                       have q4 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _)
                                         (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr _)))
                                       have q5 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ q3 q4) (Param.r_eq u.base)
                                       have q6 := HeckeWeil.Money.stepTL _ _ _ q2 (HeckeWeil.Money.flipEq _ _ q5)
                                       have q7 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (α := ℝ) (β := ℝ) (Nat.cast (Param.r u.base)) (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (X u) 100)
                                         (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ q3 (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat _ 99))
                                       have q8 := HeckeWeil.Money.Translate.r_le _ _ _ _ q7 (HeckeWeil.Money.NormLemma.rr (P u))
                                       have q9 := HeckeWeil.Money.Translate.yes _ _ q8 (@And.left _ _ (@P_bounds u))
                                       have q10 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 100 q6) q9
                                       have q11 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 44) (HeckeWeil.Money.NormLemma.qp_nat 1999)
                                       have q12 := HeckeWeil.Money.NormLemma.qp_mul 44 0 1999 0 89999 0 rfl
                                       have q13 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 45 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 45 A) (HeckeWeil.Money.NormLemma.tr _ _ _ q11 q12)
                                       have q14 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (P u)) q13
                                       have q15 := HeckeWeil.Money.NormLemma.tr _ _ _ q14 (HeckeWeil.Money.NormLemma.rpnat (P u) 89999)
                                       have q16 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (P u) (45 * A)) q15
                                       let q17 : ℝ := Nat.cast (rowsV u)
                                       have q18 := HeckeWeil.Money.Translate.r_le _ _ _ _ q16 (HeckeWeil.Money.NormLemma.rr q17)
                                       have q19 := HeckeWeil.Money.Translate.yes _ _ q18 (@And.left _ _ (@rows_boundsV u))
                                       have q20 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 90000 q10) q19
                                       let q22 := q17⁻¹
                                       have q26 := fun (q21 : q22 ≤ 0) => have q25 := (fun (q23 : 0 < q17) => have q24 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q17) q23 :); (HeckeWeil.Money.absurdLt _ _ q24 q21 :) :);
                                         (HeckeWeil.Money.refuteLt _ _ q25 :)
                                       have q31 := fun (q27 : HeckeWeil.Money.NormLemma.qp 199999999999999999999 0 * q22 ≤ 0) => have q30 := (fun (q28 : 0 < q22) => HeckeWeil.Money.absurdLt _ _ (@HeckeWeil.Money.DB.Same.pos q22 _
                                         (@HeckeWeil.Money.DB.scaleSame 199999999999999999999 0 q22) q28) q27 :); (HeckeWeil.Money.refuteLt _ _ q30 :)
                                       have q32 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                       have q33 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                       have q34 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 19)
                                       have q35 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 19
                                       have q36 := HeckeWeil.Money.NormLemma.qp_pow 9 0 20 99999999999999999999 0 rfl
                                       have q37 := HeckeWeil.Money.NormLemma.tr _ _ _ q34 (HeckeWeil.Money.NormLemma.tr _ _ _ q35 q36)
                                       have q38 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 20) q37
                                       have q39 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q38
                                       have q40 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)
                                       have q41 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 20) (HeckeWeil.Money.NormLemma.tr _ _ _ q39 q40)
                                       have q42 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) q41
                                       have q43 := HeckeWeil.Money.NormLemma.qp_mul 1 0 99999999999999999999 0 199999999999999999999 0 rfl
                                       have q44 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q42 q43) (HeckeWeil.Money.NormLemma.rr q22)
                                       have q45 := HeckeWeil.Money.NormLemma.tr _ (2 * OfScientific.ofScientific 1 false 20 * q22) _ (HeckeWeil.Money.Translate.rdiv (2 * C0) q17) q44
                                       have q46 := HeckeWeil.Money.Translate.r_lt _ (bevelV u) _ _ (HeckeWeil.Money.NormLemma.rr 0) q45
                                       have q49 := fun (q1 : ¬0 < bevelV u) => have q47 := (HeckeWeil.Money.refuteLt _ _ (HeckeWeil.Money.Translate.no _ _ q46 q1) :); have q48 := (HeckeWeil.Money.protectCut _ q26
                                         (HeckeWeil.Money.protectCut _ q31 q47) :); (HeckeWeil.Money.badPair _ _ q20 q48 :)
                                       exact Classical.byContradiction q49)

def ribbonV := Levels.uniform (rowsV u) (-C0) (bevelV u) (bevel_posV u)

lemma ribbon_loV : (ribbonV u).lo = -C0 := Levels.uniform_lo ..

lemma ribbon_hiV : (ribbonV u).hi = C0 := by
  rw [ribbonV, Levels.uniform_hi, bevelV]
  have : (rowsV u : ℝ) ≠ 0 := by (set_option backward.isDefEq.respectTransparency false in
                                  have q2 := HeckeWeil.Money.DB.rpPos _ (Nat.cast u.base.t) (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                  have q3 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u.base))
                                  have q4 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _)
                                    (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr _)))
                                  have q5 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ q3 q4) (Param.r_eq u.base)
                                  have q6 := HeckeWeil.Money.stepTL _ _ _ q2 (HeckeWeil.Money.flipEq _ _ q5)
                                  have q7 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (α := ℝ) (β := ℝ) (Nat.cast (Param.r u.base)) (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (X u) 100)
                                    (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ q3 (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat _ 99))
                                  have q8 := HeckeWeil.Money.Translate.r_le _ _ _ _ q7 (HeckeWeil.Money.NormLemma.rr (P u))
                                  have q9 := HeckeWeil.Money.Translate.yes _ _ q8 (@And.left _ _ (@P_bounds u))
                                  have q10 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 100 q6) q9
                                  have q11 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 44) (HeckeWeil.Money.NormLemma.qp_nat 1999)
                                  have q12 := HeckeWeil.Money.NormLemma.qp_mul 44 0 1999 0 89999 0 rfl
                                  have q13 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 45 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 45 A) (HeckeWeil.Money.NormLemma.tr _ _ _ q11 q12)
                                  have q14 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (P u)) q13
                                  have q15 := HeckeWeil.Money.NormLemma.tr _ _ _ q14 (HeckeWeil.Money.NormLemma.rpnat (P u) 89999)
                                  have q16 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (P u) (45 * A)) q15
                                  have q17 := HeckeWeil.Money.NormLemma.rr (Nat.cast (rowsV u))
                                  have q18 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.r_le _ _ _ _ q16 q17) (@And.left _ _ (@rows_boundsV u))
                                  have q19 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 90000 q10) q18
                                  have q21 := fun (q1 : @Not (@Ne ℝ (Nat.cast (rowsV u)) 0)) => have q20 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.Translate.nnpos _ q1) :); (HeckeWeil.Money.badPair _ _ q19 q20 :)
                                  exact Classical.byContradiction q21)
  field_simp
  ring

lemma ribbon_meshV : (ribbonV u).mesh ≤ bevelV u :=
  Levels.mesh_le _ (bevel_posV u).le fun _ => (Levels.uniform_jump ..).le

lemma ribbon_valV (i : Fin (ribbonV u).n) :
    ribbonV u i.succ = C0 - i.rev.val * bevelV u := by
  nth_rw 1 [← ribbon_hiV u]
  change -C0 + i.succ.val * bevelV u = -C0 + rowsV u * bevelV u - _
  have hi : i.rev.val + i.succ.val = rowsV u := by
    change _ = (ribbonV u).n
    rw [Fin.val_rev, Fin.val_succ]
    omega
  rw [show (rowsV u : ℝ) = i.rev.val + (i.succ.val : ℝ) by exact_mod_cast hi.symm]
  ring

namespace Canvas

variable {u} [FlagTheory.{1}]
    {D : ActDataV u} {S : Square D.script}
    {t : Tape S} [t.Valid] {m : Meter (F t.Cut)} (hm : t.Calibrated m)
    {s : ℝ} (c : Canvas t (cellsV u) (widthV u s)) {M : Type}

def stripCutV (m : Meter (F t.Cut)) (l : LayoutV u M) (i : Fin (ribbonV u).n) :=
  c.taper (rowsV u) i.rev.val (cut (c.photoV m l) (ribbonV u i.succ))

def foilV (m : Meter (F t.Cut)) (l : LayoutV u M) :=
  (ribbonV u).flagF (c.stripCutV m l)

variable (l : LayoutV u M)

lemma ribbon_supportsV : (ribbonV u).Supports (c.foilV m l) :=
  (ribbonV u).supports_flag _

lemma cap_foilV : InCap (-C0) C0 (c.foilV m l) := by
  simpa only [ribbon_loV,ribbon_hiV] using (c.ribbon_supportsV l (m := m)).cap

include hm

lemma stripCut_antiV : Antitone (c.stripCutV m l) := by
  intro i j hij
  refine c.taper_mono (antitone_cut _ ((ribbonV u).strictMono.monotone
    (Fin.succ_le_succ_iff.mpr hij))) (by rw [Fin.val_rev,Fin.val_rev]; omega) ?_
  exact c.back_imageV hm (orbit_centerV l) _ _

lemma cut_foilV (i) :
    cut (c.foilV m l) (ribbonV u i.succ) = c.stripCutV m l i :=
  (ribbonV u).cut_flag (c.stripCut_antiV hm l) i

lemma stable_foilV {f : D.script.R} (hf : f.Good D.n) (hz : f.cost D.n ≤ 0)
    (h : ∀ r, t.Stable f (cut (c.photoV m l) r)) :
    ∀ r, t.Stable f (cut (c.foilV m l) r) := by
  refine (c.ribbon_supportsV l).cases_cut (t.stable_top _) (t.stable_bot _) ?_
  intro i
  rw [c.cut_foilV hm]
  exact c.stable_taper hf hz (i.rev.isLt.le.trans (rows_leV u)) (h _)

lemma symmetric_foilV : Symmetric t l.y.bits (c.foilV m l) where
  gate _ hg := c.stable_foilV hm l (Op.good_gate _) (Op.cost_gate ..).le
    (c.gate_imageV hm (orbit_centerV l) (center_depV ..) hg)
  pure _ hf hz hp := c.stable_foilV hm l hf hz (c.pure_imageV hm (orbit_centerV l) hf hp hz)

lemma taper_cutV {r : ℝ} (h : -C0 < r) (h' : r ≤ C0) :
    ∃ (a : ℝ) (p : ℕ), cut (c.foilV m l) r =
        c.taper (rowsV u) p (cut (c.photoV m l) a) ∧
      p ≤ rowsV u ∧ a = C0 - p * bevelV u ∧ r ≤ a ∧ a ≤ r + bevelV u := by
  obtain ⟨i,hil,hir⟩ := (ribbonV u).exists_Ioc (by rwa [ribbon_loV]) (by rwa [ribbon_hiV])
    (t := r)
  rw [(c.ribbon_supportsV l).gap i hil hir,c.cut_foilV hm]
  refine ⟨_,_,rfl,i.rev.isLt.le,ribbon_valV u i,hir,?_⟩
  linarith only [hil,(show _ - _ ≤ _ from ((ribbonV u).jump_le i).trans (ribbon_meshV u))]

set_option maxHeartbeats 4000000 in
lemma dist_foilV : dist (c.foilV m l) (clip (c.photoV m l) (-C0) C0) ≤ seedErrV u := by
  have hl : -C0 ≤ C0 := neg_le_self (by (set_option backward.isDefEq.respectTransparency false in
                                         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                         have q3 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 19)
                                         have q4 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 19
                                         have q5 := HeckeWeil.Money.NormLemma.qp_pow 9 0 20 99999999999999999999 0 rfl
                                         have q6 := HeckeWeil.Money.NormLemma.tr _ _ _ q3 (HeckeWeil.Money.NormLemma.tr _ _ _ q4 q5)
                                         have q7 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 20) q6
                                         have q8 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q7
                                         have q9 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)
                                         have q10 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 20) (HeckeWeil.Money.NormLemma.tr _ _ _ q8 q9)
                                         have q11 := HeckeWeil.Money.Translate.r_le _ C0 _ _ (HeckeWeil.Money.NormLemma.rr 0) q10
                                         have q13 := HeckeWeil.Money.NormLemma.qp_pos 99999999999999999999 0
                                         have q15 := fun (q1 : ¬0 ≤ C0) => have q12 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q11 q1) :); (HeckeWeil.Money.badPair _ _ q12 (HeckeWeil.Money.relax _ _ q13) :)
                                         exact Classical.byContradiction q15))
  refine (dist_of_cuts hl (c.cap_foilV l) (inCap_clip _ hl)
    (ε := rowsV u / (cellsV u : ℝ) + bevelV u) ?_).trans ?_
  · intro r hr
    obtain ⟨a,p,e,hp,-,ha,h'⟩ := c.taper_cutV hm l hr.1 hr.2
    rw [e,cut_clip,if_neg hr.1.not_ge, if_pos hr.2]
    refine (dist_triangle _ (cut (c.photoV m l) a) _).trans (add_le_add
      (c.dist_taper (rows_leV u) hp (c.back_imageV hm (orbit_centerV l) ..)) ?_)
    rw [dist_comm]
    exact (gaussian_cut_lip (v := 2) (by norm_num) (c.law_imageV hm (orbit_centerV l))
      ha).trans (by linarith only [h'])
  · (set_option backward.isDefEq.respectTransparency false in
     have q1 := @sub_neg_eq_add ℝ AddCommGroup.toDivisionAddCommMonoid.toSubtractionMonoid C0 C0
     let q2 : ℝ := Nat.cast (rowsV u)
     let q3 : ℝ := Nat.cast (cellsV u)
     have q4 := @congrArg _ Prop _ _ (fun _a => √(_a * (_a * (q2 / q3 + bevelV u))) ≤ seedErrV u) q1
     let q6 := √((C0 + C0) * ((C0 + C0) * (q2 / q3 + bevelV u)))
     let q7 := q3⁻¹ * q2
     let q8 := Real.log q7
     let q9 := HeckeWeil.Money.scale 30000030000 q8
     let q10 := Real.log q2
     let q11 := q9 + HeckeWeil.Money.scale 30000030000 q10
     let q12 := q2⁻¹
     let q13 := HeckeWeil.Money.NormLemma.qp 199999999999999999999 0 * q12
     let q14 := q7 + q13
     let q15 := HeckeWeil.Money.NormLemma.qp 39999999999999999999999999999999999999999 0 * q14
     let q16 := Real.log q15
     let q17 := HeckeWeil.Money.scale 30000030000 q16
     let q18 := q17 + HeckeWeil.Money.scale 30000030000 (Real.log (HeckeWeil.Money.NormLemma.qp 39999999999999999999999999999999999999999 0))
     let q19 := q11 + q18
     let q20 := Real.log q3⁻¹
     let q21 : ℝ := Nat.cast (Param.r u.base)
     let q22 := Real.log q21
     let q23 := HeckeWeil.Money.NormLemma.qp 99 0 * q22
     let q24 := q23 ^ HeckeWeil.Money.NormLemma.qp 0 2
     let q25 := Real.log q24⁻¹
     let q26 := Real.log q24
     have q27 := HeckeWeil.Money.payLeaf 60000060000 60000060000 q26
     have q28 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 60000060000 q25) _ q27
     have q29 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 30000030000 q20 + HeckeWeil.Money.scale 30000030000 (Real.log q3)) _ q28
     let q30 := Real.log q22
     let q31 := HeckeWeil.Money.scale 2080000600000 q30
     let q32 := HeckeWeil.Money.scale 2680001200000 (Real.log 1) + q31
     let q33 := Real.log q23
     let q34 := HeckeWeil.Money.scale 2100002100000 q33 + HeckeWeil.Money.scale 600000600000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
     let q35 := q32 + q34
     let q36 := HeckeWeil.Money.scale 144185641592000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022245149198105732 1 + (HeckeWeil.Money.scale 2080000600000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 208000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032100601060210000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q35
     have q37 := HeckeWeil.Money.payRight _ _ _ q36 _ (HeckeWeil.Money.payLeft _ _ _ q19 _ q29)
     let q38 := Real.log q14
     let q39 := HeckeWeil.Money.scale 30000030000 q38
     let q40 := Real.log √q15
     let q41 := HeckeWeil.Money.scale 60000060000 q40
     let q42 := q23 ^ 70
     let q43 := Real.log q42
     let q44 := HeckeWeil.Money.scale 30000030000 q43
     let q45 := q41 + q44
     let q46 := q39 + q45
     let q47 := Real.log (q42 * q2)
     let q48 := HeckeWeil.Money.scale 30000030000 q47
     let q49 : ℝ := Nat.cast u.base.t
     let q50 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q49
     let q51 := Real.log q50
     let q52 := Real.log q49
     let q53 := HeckeWeil.Money.scale 2080000600000 q51 + HeckeWeil.Money.scale 2080000600000 q52
     let q54 := q48 + HeckeWeil.Money.scale 2080000600000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q53
     let q55 := Real.log (P u)
     let q56 := Real.log (q23 ^ HeckeWeil.Money.NormLemma.qp 1000000 999999)
     let q57 := HeckeWeil.Money.scale 1480000000000 q56
     let q58 := HeckeWeil.Money.scale 1480000000000 (Real.log q55) + q57
     let q59 := q58 + (HeckeWeil.Money.scale 2080000600000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 30000030000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0))) + (HeckeWeil.Money.scale 60000060000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 30000030000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 600000600000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 600000600000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
     let q60 := q46 + q54 + q59
     have q61 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q60 _ q37)
     have q62 := HeckeWeil.Money.payLeaf 60000060000 60000060000 q25
     have q63 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 120000120000 q26) _ q62
     have q64 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 30000030000 q20 + HeckeWeil.Money.scale 30000030000 (Real.log q3)) _ q63
     have q65 := HeckeWeil.Money.payRight _ _ _ q36 _ (HeckeWeil.Money.payLeft _ _ _ q19 _ q64)
     have q66 := HeckeWeil.Money.payLe _ _ _ _ _ _ q61 (HeckeWeil.Money.payLeft _ _ _ q60 _ q65) (@HeckeWeil.Money.flipEq q25 _ (@Real.log_inv q24))
     let q67 := HeckeWeil.Money.scale 120000120000 q25
     have q68 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 30000030000 (Real.log q3)) _ (HeckeWeil.Money.payLeaf 0 30000030000 q20)
     have q69 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 120000120000 q26 + q67) _ q68
     have q70 := HeckeWeil.Money.payRight _ _ _ q36 _ (HeckeWeil.Money.payLeft _ _ _ q19 _ q69)
     have q71 := HeckeWeil.Money.payLeaf 0 30000030000 (Real.log q3)
     have q72 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q20) _ q71
     have q73 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 120000120000 q26 + q67) _ q72
     have q74 := HeckeWeil.Money.payRight _ _ _ q36 _ (HeckeWeil.Money.payLeft _ _ _ q19 _ q73)
     have q75 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q60 _ q74)
     have q76 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q60 _ q70) q75 (HeckeWeil.Money.weakenEq _ _ (Real.log_inv q3))
     have q77 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 144185641592000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022245149198105732 1 + (HeckeWeil.Money.scale 2080000600000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 208000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032100601060210000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@HeckeWeil.Money.payRight 2100002100000 _ q34 q32 q33 (@HeckeWeil.Money.payLeft 2100002100000 _ _ _ q33 (@HeckeWeil.Money.payLeaf 0 2100002100000 q33)))
     let q78 := HeckeWeil.Money.scale 0 q20 + HeckeWeil.Money.scale 0 (Real.log q3)
     let q79 := HeckeWeil.Money.scale 120000120000 q26 + q67 + q78
     let q80 := q79 + q19
     have q81 := HeckeWeil.Money.payLeft _ _ _ q60 _ (HeckeWeil.Money.payLeft _ _ _ q80 _ q77)
     let q82 := HeckeWeil.Money.scale 0 q33
     let q83 := q82 + HeckeWeil.Money.scale 600000600000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
     let q84 := q32 + q83
     let q85 := HeckeWeil.Money.scale 144185641592000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022245149198105732 1 + (HeckeWeil.Money.scale 2080000600000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 208000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032100601060210000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q84 + q80
     have q86 := HeckeWeil.Money.payScale 30000030000 70 (q85 + q60) (q36 + q80 + q60) q33 q81
     have q87 := HeckeWeil.Money.payLeft _ _ _ q54 _ (@HeckeWeil.Money.payRight 30000030000 q45 _ q39 q43 (@HeckeWeil.Money.payRight 30000030000 q44 _ q41 q43 (@HeckeWeil.Money.payLeaf 30000030000 30000030000 q43)))
     have q88 := HeckeWeil.Money.payRight _ _ _ q85 _ (HeckeWeil.Money.payLeft _ _ _ q59 _ q87)
     have q89 := HeckeWeil.Money.payLe _ _ _ _ _ _ q86 q88 (@HeckeWeil.Money.flipEq q43 _ (@HeckeWeil.Money.DB.powLog q23 70))
     have q90 := HeckeWeil.Money.stepLL _ _ _ q66 (HeckeWeil.Money.stepLL _ _ _ q76 q89)
     have q91 := HeckeWeil.Money.payLeaf 144164841586000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022245149198105732 20800006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
     have q92 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2080000600000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 208000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032100601060210000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q91
     have q93 := HeckeWeil.Money.payLeft _ _ _ q80 _ (HeckeWeil.Money.payLeft _ _ _ q84 _ q92)
     let q94 := HeckeWeil.Money.scale 60000060000 q43
     let q95 := q39 + (q41 + q94) + q54
     let q96 := q95 + q59
     let q97 := HeckeWeil.Money.scale 144164841586000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022245149198105732 1 + (HeckeWeil.Money.scale 2080000600000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 208000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032100601060210000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q84 + q80
     let q98 := q97 + q96
     have q99 := HeckeWeil.Money.payScale 2080000600000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q98 (q85 + q96) 1 (HeckeWeil.Money.payLeft _ _ _ q96 _ q93)
     have q100 := HeckeWeil.Money.payLeaf 2080000600000 2080000600000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     have q101 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 208000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032100601060210000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))) _ q100
     have q102 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 144164841586000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022245149198105732 1) _ q101
     have q103 := HeckeWeil.Money.payLeft _ _ _ q80 _ (HeckeWeil.Money.payLeft _ _ _ q84 _ q102)
     have q104 := HeckeWeil.Money.payScale 2080000600000 1 q98
       (HeckeWeil.Money.scale 144164841586000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022245149198105732 1 + (HeckeWeil.Money.scale 4160001200000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 208000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032100601060210000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q84 + q80 + q96) (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
       (HeckeWeil.Money.payLeft _ _ _ q96 _ q103)
     have q105 := HeckeWeil.Money.payLe _ _ _ _ _ _ q99 q104 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
     have q106 := HeckeWeil.Money.payLeaf 2080000600000 2080000600000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     have q107 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 30000030000 (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0))) _ q106
     have q108 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 60000060000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 30000030000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 600000600000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 600000600000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _
       (HeckeWeil.Money.payRight _ _ _ q58 _ q107)
     have q109 := HeckeWeil.Money.payRight _ _ _ q97 _ (HeckeWeil.Money.payRight _ _ _ q95 _ q108)
     have q110 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q96 _ q103) q109 (@HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
     have q111 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 144164841586000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022245149198105732 1 + (HeckeWeil.Money.scale 2080000600000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 208000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032100601060210000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@HeckeWeil.Money.payLeft 2560001080000 q32 _ q83 _ (@HeckeWeil.Money.payLeft 2560001080000 _ _ q31 _ (@HeckeWeil.Money.payLeaf 2680001200000 2560001080000 _)))
     let q112 := q58 + (HeckeWeil.Money.scale 4160001200000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 30000030000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)))
     let q113 := q112 + (HeckeWeil.Money.scale 60000060000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 30000030000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 600000600000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 600000600000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
     let q114 := q95 + q113
     have q115 := HeckeWeil.Money.payLeft _ _ _ q114 _ (HeckeWeil.Money.payLeft _ _ _ q80 _ q111)
     have q116 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 2560001080000 _) q115 (HeckeWeil.Money.flipEq _ _ Real.log_one)
     have q117 := HeckeWeil.Money.payRight _ _ _ q79 _ (@HeckeWeil.Money.payRight 30000030000 _ q18 q11 _ (@HeckeWeil.Money.payRight 30000030000 _ _ q17 _ (@HeckeWeil.Money.payLeaf 0 30000030000 _)))
     let q118 := HeckeWeil.Money.scale 5240002280000 (Real.log 1) + q31 + q83
     let q119 := HeckeWeil.Money.scale 144164841586000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022245149198105732 1 + (HeckeWeil.Money.scale 2080000600000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 208000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032100601060210000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q118
     have q120 := HeckeWeil.Money.payLeft _ _ _ q114 _ (HeckeWeil.Money.payRight _ _ _ q119 _ q117)
     have q121 := HeckeWeil.Money.payLeaf 30000030000 30000030000 (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0))
     have q122 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4160001200000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q121
     have q123 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 60000060000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 30000030000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 600000600000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 600000600000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _
       (HeckeWeil.Money.payRight _ _ _ q58 _ q122)
     let q124 := q79 + (q11 + (q17 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 39999999999999999999999999999999999999999 0))))
     let q125 := q119 + q124
     have q126 := HeckeWeil.Money.payRight _ _ _ q125 _ (HeckeWeil.Money.payRight _ _ _ q95 _ q123)
     let q127 := q58 + (HeckeWeil.Money.scale 4160001200000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 60000060000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)))
     let q128 := q95 + (q127 + (HeckeWeil.Money.scale 60000060000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 30000030000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 600000600000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 600000600000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     let q129 := q125 + q128
     have q130 := HeckeWeil.Money.payScale 30000030000 1 (q125 + q114) q129 (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) q126
     have q131 := HeckeWeil.Money.payLeaf 30000030000 30000030000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0))
     have q132 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 60000060000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) _ q131
     have q133 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 600000600000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 600000600000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q132
     have q134 := HeckeWeil.Money.payRight _ _ _ q95 _ (HeckeWeil.Money.payRight _ _ _ q127 _ q133)
     have q135 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q130 (HeckeWeil.Money.payRight _ _ _ q125 _ q134)
     have q136 := HeckeWeil.Money.payLe _ _ _ _ _ _ q120 q135 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 39999999999999999999999999999999999999999 9094947017729282379150390624 1 4398046511103 rfl))
     have q137 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q105 q110) (HeckeWeil.Money.stepLL _ _ _ q116 q136)
     have q138 := HeckeWeil.Money.payLeaf 208000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032100601060210000 1260001260000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q139 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2080000600000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q138
     have q140 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 144164841586000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022245149198105732 1) _ q139
     have q141 := HeckeWeil.Money.payLeft _ _ _ q124 _ (HeckeWeil.Money.payLeft _ _ _ q118 _ q140)
     have q142 := HeckeWeil.Money.payScale 30000030000 42 q129
       (HeckeWeil.Money.scale 144164841586000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022245149198105732 1 + (HeckeWeil.Money.scale 2080000600000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 208000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032101861061470000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q118 + q124 + q128) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q128 _ q141)
     have q143 := HeckeWeil.Money.payLeaf 5240002280000 30000030000 (Real.log 1)
     have q144 := HeckeWeil.Money.payLeft _ _ _ q83 _ (HeckeWeil.Money.payLeft _ _ _ q31 _ q143)
     have q145 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 144164841586000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022245149198105732 1 + (HeckeWeil.Money.scale 2080000600000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 208000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032101861061470000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q144
     have q146 := HeckeWeil.Money.payLeft _ _ _ q128 _ (HeckeWeil.Money.payLeft _ _ _ q124 _ q145)
     have q147 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q125 _ q134) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q142 q146) (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 4398046511103 1 42 0 rfl))
     have q148 := HeckeWeil.Money.payLeaf 60000060000 60000060000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))
     have q149 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 30000030000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0))) _ q148
     have q150 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 600000600000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 600000600000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q149
     have q151 := HeckeWeil.Money.payRight _ _ _ q95 _ (HeckeWeil.Money.payRight _ _ _ q112 _ q150)
     let q152 := HeckeWeil.Money.scale 144164841586000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022245149198105732 1 + (HeckeWeil.Money.scale 2080000600000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 208000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032101861061470000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5270002310000 (Real.log 1) + q31 + q83) + q124
     let q153 := q95 + (q112 + (HeckeWeil.Money.scale 120000120000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 30000030000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 600000600000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 600000600000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     have q154 := HeckeWeil.Money.payScale 30000030000 2 (q152 + q114) (q152 + q153) (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) (HeckeWeil.Money.payRight _ _ _ q152 _ q151)
     have q155 := HeckeWeil.Money.payLeaf 5270002310000 30000030000 (Real.log 1)
     have q156 := HeckeWeil.Money.payLeft _ _ _ q83 _ (HeckeWeil.Money.payLeft _ _ _ q31 _ q155)
     have q157 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 144164841586000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022245149198105732 1 + (HeckeWeil.Money.scale 2080000600000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 208000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032101861061470000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q156
     have q158 := HeckeWeil.Money.payLeft _ _ _ q153 _ (HeckeWeil.Money.payLeft _ _ _ q124 _ q157)
     have q159 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 30000030000 q114 q128 _ _ (HeckeWeil.Money.payRight _ _ _ q95 _ q123)) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q154 q158) (@HeckeWeil.Money.weakenEq _ _
       (@HeckeWeil.Money.LogConst.splitLog 9094947017729282379150390624 95367431640624 2 0 rfl))
     have q160 := HeckeWeil.Money.payLeaf 600000600000 600000600000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
     have q161 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 600000600000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q160
     have q162 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 60000060000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 30000030000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4398046511103 0))) _ q161
     have q163 := HeckeWeil.Money.payRight _ _ _ q95 _ (HeckeWeil.Money.payRight _ _ _ q112 _ q162)
     let q164 := HeckeWeil.Money.scale 144164841586000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022245149198105732 1 + (HeckeWeil.Money.scale 2080000600000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 208000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032101861061470000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5300002340000 (Real.log 1) + q31 + q83) + q124
     let q165 := q95 + (q112 + (HeckeWeil.Money.scale 60000060000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 30000030000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 1200001200000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 600000600000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     have q166 := HeckeWeil.Money.payScale 60000060000 10 (q164 + q114) (q164 + q165) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q164 _ q163)
     have q167 := HeckeWeil.Money.payLeaf 5300002340000 60000060000 (Real.log 1)
     have q168 := HeckeWeil.Money.payLeft _ _ _ q83 _ (HeckeWeil.Money.payLeft _ _ _ q31 _ q167)
     have q169 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 144164841586000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022245149198105732 1 + (HeckeWeil.Money.scale 2080000600000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 208000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032101861061470000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q168
     have q170 := HeckeWeil.Money.payLeft _ _ _ q165 _ (HeckeWeil.Money.payLeft _ _ _ q124 _ q169)
     have q171 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 60000060000 q114 q153 _ _ q151) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q166 q170) (@HeckeWeil.Money.weakenEq _ _
       (@HeckeWeil.Money.LogConst.splitLog 95367431640624 24 10 0 rfl))
     have q172 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q160
     have q173 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 60000060000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 30000030000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4398046511103 0))) _ q172
     have q174 := HeckeWeil.Money.payRight _ _ _ q95 _ (HeckeWeil.Money.payRight _ _ _ q112 _ q173)
     let q175 := HeckeWeil.Money.scale 144164841586000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022245149198105732 1 + (HeckeWeil.Money.scale 2080000600000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 208000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032101861061470000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5360002400000 (Real.log 1) + q31 + q83) + q124
     let q176 := q95 + (q112 + (HeckeWeil.Money.scale 60000060000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 30000030000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 600000600000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     have q177 := HeckeWeil.Money.payScale 600000600000 1 (q175 + q176) (q175 + (q95 + (q112 + (HeckeWeil.Money.scale 60000060000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 30000030000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 1200001200000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q175 _ q174)
     have q178 := HeckeWeil.Money.payLeaf 0 600000600000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
     have q179 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1200001200000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q178
     have q180 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 60000060000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 30000030000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4398046511103 0))) _ q179
     have q181 := HeckeWeil.Money.payRight _ _ _ q95 _ (HeckeWeil.Money.payRight _ _ _ q112 _ q180)
     have q182 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q177 (HeckeWeil.Money.payRight _ _ _ q175 _ q181)
     have q183 := HeckeWeil.Money.payLeaf 600000600000 600000600000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
     have q184 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5360002400000 (Real.log 1) + q31) _ (HeckeWeil.Money.payRight _ _ _ q82 _ q183)
     have q185 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 144164841586000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022245149198105732 1 + (HeckeWeil.Money.scale 2080000600000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 208000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032101861061470000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q184
     have q186 := HeckeWeil.Money.payLeft _ _ _ q176 _ (HeckeWeil.Money.payLeft _ _ _ q124 _ q185)
     have q187 := HeckeWeil.Money.payLe _ _ _ _ _ _ q182 q186 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl))
     have q188 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q147 q159) (HeckeWeil.Money.stepLL _ _ _ q171 q187)
     let q189 := HeckeWeil.Money.scale 4760001800000 (Real.log 1) + q31
     let q190 := q189 + (q82 + HeckeWeil.Money.scale 1200001200000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))
     have q191 := HeckeWeil.Money.payLeaf 208000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032100661060270000 1200001200000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q192 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2080000600000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q191
     have q193 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 144164841586000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022245149198105732 1) _ q192
     have q194 := HeckeWeil.Money.payLeft _ _ _ q124 _ (HeckeWeil.Money.payLeft _ _ _ q190 _ q193)
     let q195 := HeckeWeil.Money.scale 144164841586000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022245149198105732 1 + (HeckeWeil.Money.scale 2080000600000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 208000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032100661060270000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q190
     let q196 := q195 + q124
     have q197 := HeckeWeil.Money.payScale 600000600000 2 (q196 + q176)
       (HeckeWeil.Money.scale 144164841586000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022245149198105732 1 + (HeckeWeil.Money.scale 2080000600000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 208000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032101861061470000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q190 + q124 + q176) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q176 _ q194)
     have q198 := HeckeWeil.Money.payLeaf 4760001800000 600000600000 (Real.log 1)
     have q199 := HeckeWeil.Money.payLeft _ _ _ (q82 + HeckeWeil.Money.scale 1200001200000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeft _ _ _ q31 _ q198)
     have q200 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 144164841586000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022245149198105732 1 + (HeckeWeil.Money.scale 2080000600000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 208000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032101861061470000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q199
     have q201 := HeckeWeil.Money.payLeft _ _ _ q176 _ (HeckeWeil.Money.payLeft _ _ _ q124 _ q200)
     have q202 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 600000600000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q178
     have q203 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 60000060000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 30000030000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4398046511103 0))) _ q202
     have q204 := HeckeWeil.Money.payRight _ _ _ q95 _ (HeckeWeil.Money.payRight _ _ _ q112 _ q203)
     have q205 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q197 q201) (HeckeWeil.Money.payRight _ _ _ q196 _ q204) (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl))
     have q206 := HeckeWeil.Money.payLeft _ _ _ q54 _ (@HeckeWeil.Money.payRight 60000060000 _ _ q39 q40 (@HeckeWeil.Money.payLeft 60000060000 _ q41 q94 q40 (@HeckeWeil.Money.payLeaf 0 60000060000 q40)))
     have q207 := HeckeWeil.Money.payRight _ _ _ q196 _ (HeckeWeil.Money.payLeft _ _ _ q113 _ q206)
     let q208 := HeckeWeil.Money.scale 0 q40
     let q209 := q208 + q94
     let q210 := q39 + q209 + q54 + q113
     have q211 := HeckeWeil.Money.payScale 30000030000 2 (q196 + q210) (q196 + q114) q40 q207
     have q212 := HeckeWeil.Money.payLeaf 30000030000 30000030000 q16
     have q213 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 39999999999999999999999999999999999999999 0))) _ q212
     have q214 := HeckeWeil.Money.payRight _ _ _ q79 _ (HeckeWeil.Money.payRight _ _ _ q11 _ q213)
     have q215 := HeckeWeil.Money.payLeft _ _ _ q210 _ (HeckeWeil.Money.payRight _ _ _ q195 _ q214)
     have q216 := HeckeWeil.Money.DB.scaleSame 39999999999999999999999999999999999999999 0 q14
     have q217 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q3)
     have q218 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q3) q217
     have q219 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q2)
     have q220 := HeckeWeil.Money.DB.scaleSame 199999999999999999999 0 q12
     have q221 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q2) q219
     have q222 := HeckeWeil.Money.DB.addNN _ _ (HeckeWeil.Money.DB.mulNN _ _ q218 q219) (HeckeWeil.Money.DB.Same.nn q220 q221)
     have q223 := HeckeWeil.Money.DB.sqrtLog _ (HeckeWeil.Money.DB.Same.nn q216 q222)
     have q224 := HeckeWeil.Money.payLe _ _ _ _ _ _ q211 q215 (HeckeWeil.Money.weakenEq _ _ q223)
     have q225 := HeckeWeil.Money.payLeft _ _ _ q113 _ (@HeckeWeil.Money.payLeft 30000030000 _ _ q54 q38 (@HeckeWeil.Money.payLeft 30000030000 q39 _ q209 q38 (@HeckeWeil.Money.payLeaf 30000030000 30000030000 q38)))
     let q226 := q195 + q80
     have q227 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 30000030000 q196 _ q210 _ (@HeckeWeil.Money.payRight 30000030000 q124 q80 q195 _ q117)) (HeckeWeil.Money.payRight _ _ _ q226 _ q225)
     have q228 := HeckeWeil.Money.DB.rpPos _ q49 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
     have q229 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q49 q49
       (@HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr q49)))
     have q230 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q21) q229
     have q231 := HeckeWeil.Money.Translate.yes _ _ q230 (Param.r_eq u.base)
     have q232 := HeckeWeil.Money.stepTL _ _ _ q228 (HeckeWeil.Money.flipEq _ _ q231)
     have q233 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q21 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (X u) 100) (@HeckeWeil.Money.NormLemma.tr _ _ _
       (@HeckeWeil.Money.NormLemma.co₂ _ q21 q21 _ _ (HeckeWeil.Money.NormLemma.rr q21) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat q21 99))
     have q234 := HeckeWeil.Money.Translate.r_le _ _ _ _ q233 (HeckeWeil.Money.NormLemma.rr (P u))
     have q235 := HeckeWeil.Money.Translate.yes _ _ q234 (@And.left _ _ (@P_bounds u))
     have q236 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 100 q232) q235
     have q237 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 44) (HeckeWeil.Money.NormLemma.qp_nat 1999)
     have q238 := HeckeWeil.Money.NormLemma.qp_mul 44 0 1999 0 89999 0 rfl
     have q239 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 45 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 45 A) (HeckeWeil.Money.NormLemma.tr _ _ _ q237 q238)
     have q240 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (P u)) q239
     have q241 := HeckeWeil.Money.NormLemma.tr _ _ _ q240 (HeckeWeil.Money.NormLemma.rpnat (P u) 89999)
     have q242 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (P u) (45 * A)) q241
     have q243 := HeckeWeil.Money.Translate.r_le _ _ _ _ q242 (HeckeWeil.Money.NormLemma.rr q2)
     have q244 := HeckeWeil.Money.Translate.yes _ _ q243 (@And.left _ _ (@rows_boundsV u))
     have q245 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 90000 q236) q244
     have q246 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q2) q245
     have q247 := HeckeWeil.Money.DB.addNP _ _ (HeckeWeil.Money.DB.mulNN _ _ q218 q219) (HeckeWeil.Money.DB.Same.pos q220 q246)
     have q248 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.Same.pos q216 q247)
     have q249 := HeckeWeil.Money.payLe _ _ _ _ _ _ q215 q227 (HeckeWeil.Money.weakenEq _ _ q248)
     let q250 := HeckeWeil.Money.scale 60000060000 q38
     let q251 := q250 + q209
     have q252 := HeckeWeil.Money.payLeaf 0 2080000600000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     have q253 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2080000600000 q51 + HeckeWeil.Money.scale 0 q52) _ (HeckeWeil.Money.payRight _ _ _ q48 _ q252)
     have q254 := HeckeWeil.Money.payLeft _ _ _ q113 _ (HeckeWeil.Money.payRight _ _ _ q251 _ q253)
     have q255 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2080000600000 q51) _ (HeckeWeil.Money.payLeaf 0 2080000600000 q52)
     have q256 := HeckeWeil.Money.payRight _ _ _ (q48 + HeckeWeil.Money.scale 2080000600000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q255
     have q257 := HeckeWeil.Money.payLeft _ _ _ q113 _ (HeckeWeil.Money.payRight _ _ _ q251 _ q256)
     have q258 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q226 _ q254) (HeckeWeil.Money.payRight _ _ _ q226 _ q257)
     let q259 := q48 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     have q260 := HeckeWeil.Money.payLeaf 2080000600000 2080000600000 q51
     have q261 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q52) _ q260
     have q262 := HeckeWeil.Money.payRight _ _ _ q251 _ (HeckeWeil.Money.payRight _ _ _ q259 _ q261)
     have q263 := HeckeWeil.Money.payRight _ _ _ q226 _ (HeckeWeil.Money.payLeft _ _ _ q113 _ q262)
     have q272 := fun (q264 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q265 : HeckeWeil.Money.scale 10000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q267 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
       (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q264 :);
       have q268 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _
       (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) q265 :); have q271 := (fun (q266 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q269 := (HeckeWeil.Money.stepTL _ _ _ q268
       (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q266) :); (HeckeWeil.Money.crash _
       (HeckeWeil.Money.stepTT _ _ _ q267 q269) :) :); (HeckeWeil.Money.refuteLe _ _ q271 :)
     have q273 := HeckeWeil.Money.protectCut _ q272 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
     have q274 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have q275 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
       (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
       (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
     have q276 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q275
     have q277 := HeckeWeil.Money.NormLemma.tr _ _ _ q276 (@HeckeWeil.Money.NormLemma.ti1' _)
     have q278 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q277
     have q279 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q278) (HeckeWeil.Money.NormLemma.rr q49)
     have q280 := HeckeWeil.Money.Translate.yes _ _ q279 (Param.t_big u.base)
     have q281 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q280
     have q282 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q273 q281)
     have q283 := HeckeWeil.Money.payLe _ _ _ _ _ _ q258 q263 (HeckeWeil.Money.flipEq _ _ q282)
     have q284 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q205 q224) (HeckeWeil.Money.stepLL _ _ _ q249 q283)
     have q285 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q90 q137) (HeckeWeil.Money.stepLL _ _ _ q188 q284)
     let q286 := HeckeWeil.Money.scale 4160001200000 q51
     let q287 := q286 + HeckeWeil.Money.scale 0 q52
     let q288 := q259 + q287
     let q289 := q251 + q288
     let q290 := q289 + q113
     let q291 := HeckeWeil.Money.scale 4760001800000 (Real.log 1) + HeckeWeil.Money.scale 1480000000000 q30
     have q292 := HeckeWeil.Money.payRight _ _ _ q291 _ (HeckeWeil.Money.payRight _ _ _ q82 _ q183)
     have q293 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 144164841586000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022245149198105732 1 + (HeckeWeil.Money.scale 2080000600000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 208000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032100661060270000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q292
     have q294 := HeckeWeil.Money.payLeft _ _ _ q290 _ (HeckeWeil.Money.payLeft _ _ _ q80 _ q293)
     have q295 := HeckeWeil.Money.payLeaf 1480000000000 600000600000 q30
     have q296 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4760001800000 (Real.log 1)) _ q295
     have q297 := HeckeWeil.Money.payLeft _ _ _ (q82 + HeckeWeil.Money.scale 1200001200000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ q296
     have q298 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 144164841586000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022245149198105732 1 + (HeckeWeil.Money.scale 2080000600000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 208000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032100661060270000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q297
     have q299 := HeckeWeil.Money.payLeft _ _ _ q290 _ (HeckeWeil.Money.payLeft _ _ _ q80 _ q298)
     have q300 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 144164841586000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022245149198105732 1 + (HeckeWeil.Money.scale 2080000600000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 208000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032100661060270000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@HeckeWeil.Money.payRight 600000600000 q83 _ q291 q33 (@HeckeWeil.Money.payLeft 600000600000 q82 _ _ q33 (@HeckeWeil.Money.payLeaf 0 600000600000 q33)))
     have q301 := HeckeWeil.Money.payLeft _ _ _ q290 _ (HeckeWeil.Money.payLeft _ _ _ q80 _ q300)
     let q303 := HeckeWeil.Money.scale 1 q23
     let q304 := HeckeWeil.Money.scale 100 q22
     let q306 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q49)
     let q310 := HeckeWeil.Money.scale 0 q22
     let q311 := HeckeWeil.Money.scale 100 q50 + HeckeWeil.Money.scale 100 q306
     let q312 := q310 + q303 + q311
     have q313 := HeckeWeil.Money.payScale 1 100 q312 (q304 + q303 + q311) q22 (@HeckeWeil.Money.payLeft 100 _ _ _ q22 (@HeckeWeil.Money.payLeft 100 _ q304 q303 q22 (@HeckeWeil.Money.payLeaf 0 100 q22)))
     have q314 := HeckeWeil.Money.payScale 1 1 q312 (q310 + HeckeWeil.Money.scale 2 q23 + q311) q23 (@HeckeWeil.Money.payLeft 1 _ _ q311 q23 (@HeckeWeil.Money.payRight 1 q303 _ q310 q23 (@HeckeWeil.Money.payLeaf 1 1 q23)))
     have q316 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 100 q306) _ (HeckeWeil.Money.payLeaf 0 100 q50)
     have q317 := HeckeWeil.Money.payRight _ _ _ (q310 + HeckeWeil.Money.scale 2 q23) _ q316
     have q318 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q50) _ (HeckeWeil.Money.payLeaf 100 100 q306)
     have q319 := HeckeWeil.Money.payRight _ _ _ (q310 + HeckeWeil.Money.scale 2 q23) _ q318
     have q326 := fun (q302 : q303 = q304) (q305 : q306 = q50) (q307 : q306 ≤ q22) (q308 : 0 < q50) => have q315 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q313 q314 (HeckeWeil.Money.flipEq _ _ q302) :);
       have q320 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q317 q319 (HeckeWeil.Money.flipEq _ _ q305) :); have q321 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q319 (@HeckeWeil.Money.payLeft 100 _ _ _ q22
       (@HeckeWeil.Money.payLeft 100 q310 q304 _ q22 (@HeckeWeil.Money.payLeaf 0 100 q22))) q307 :); have q325 := (fun (q309 : q23 ≤ 0) => have q322 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ q311 q23
       (@HeckeWeil.Money.payRight 1 q303 _ q304 q23 (@HeckeWeil.Money.payLeaf 1 1 q23))) (@HeckeWeil.Money.payZero 1 _) q309 :); have q323 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 99 _ _ _ _ q50
       (@HeckeWeil.Money.payZero 100 _) (@HeckeWeil.Money.payRight 100 _ q311 _ q50 q316) q308) q322 :); have q324 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q315 q320) (HeckeWeil.Money.stepLT _ _ _ q321 q323) :);
       (HeckeWeil.Money.crash _ q324 :) :); (HeckeWeil.Money.refuteLe _ _ q325 :)
     have q327 := HeckeWeil.Money.NormLemma.ticomm q49 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q328 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
     have q329 := HeckeWeil.Money.DB.logPosLe _ _ q228 (HeckeWeil.Money.flipEq _ _ q231)
     have q330 := HeckeWeil.Money.protectCut _ q326 (HeckeWeil.Money.DB.mulScale 99 0 q22) (HeckeWeil.Money.DB.rpLog _ _ _ q327 q328) q329 (HeckeWeil.Money.DB.mulPP _ _ q273 q281)
     have q331 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q330)
     have q332 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q294 q299) q301 q331
     let q333 := HeckeWeil.Money.scale 144164841586000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022245149198105732 1 + (HeckeWeil.Money.scale 2080000600000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 208000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032100661060270000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (q291 + (HeckeWeil.Money.scale 600000600000 q33 + HeckeWeil.Money.scale 600000600000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))))
     have q334 := HeckeWeil.Money.payRight _ _ _ q333 _ (@HeckeWeil.Money.payLeft 60000060000 _ q79 q19 q26 (@HeckeWeil.Money.payLeft 60000060000 _ _ q78 q26 (@HeckeWeil.Money.payLeft 60000060000 _ _ q67 q26 q27)))
     let q335 := HeckeWeil.Money.scale 60000060000 q26
     let q336 := q335 + q67
     let q337 := q336 + q78
     let q338 := q337 + q19
     let q339 := q333 + q338 + q290
     have q340 := HeckeWeil.Money.payScale 20000020000 3 q339 (q333 + q80 + q290) q26 (HeckeWeil.Money.payLeft _ _ _ q290 _ q334)
     have q341 := HeckeWeil.Money.payLeaf 600000600000 20000020000 q33
     have q342 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 600000600000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ q341
     have q343 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 144164841586000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022245149198105732 1 + (HeckeWeil.Money.scale 2080000600000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 208000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032100661060270000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payRight _ _ _ q291 _ q342)
     have q344 := HeckeWeil.Money.payLeft _ _ _ q290 _ (HeckeWeil.Money.payLeft _ _ _ q338 _ q343)
     let q345 := HeckeWeil.Money.scale 144164841586000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022245149198105732 1 + (HeckeWeil.Money.scale 2080000600000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 208000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032100661060270000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (q291 + (HeckeWeil.Money.scale 620000620000 q33 + HeckeWeil.Money.scale 600000600000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + q338
     let q346 := q345 + q290
     have q347 := HeckeWeil.Money.payScale 20000020000 1 q339 q346 q33 q344
     have q348 := HeckeWeil.Money.payLe _ _ _ _ _ _ q340 q347 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.DB.rpQ q23 0 2 (@HeckeWeil.Money.relax _ q23 q330)))
     have q349 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1480000000000 (Real.log q55)) _ (HeckeWeil.Money.payLeaf 0 1480000000000 q56)
     have q350 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4160001200000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 30000030000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0))) _ q349
     have q351 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 60000060000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 30000030000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 600000600000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 600000600000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q350
     have q352 := HeckeWeil.Money.payRight _ _ _ q345 _ (HeckeWeil.Money.payRight _ _ _ q289 _ q351)
     let q353 := HeckeWeil.Money.scale 1480000000000 (Real.log q55) + HeckeWeil.Money.scale 0 q56
     let q354 := q353 + (HeckeWeil.Money.scale 4160001200000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 30000030000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0))) + (HeckeWeil.Money.scale 60000060000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 30000030000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 600000600000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 600000600000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
     let q355 := q289 + q354
     let q356 := q345 + q355
     have q357 := HeckeWeil.Money.payScale 1480000 1000000 q356 q346 q56 q352
     have q358 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 144164841586000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022245149198105732 1 + (HeckeWeil.Money.scale 2080000600000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 208000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032100661060270000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@HeckeWeil.Money.payRight 1480001480000 _ q34 q291 q33 (@HeckeWeil.Money.payLeft 1480001480000 _ _ _ q33 (@HeckeWeil.Money.payLeaf 620000620000 1480001480000 q33)))
     have q359 := HeckeWeil.Money.payLeft _ _ _ q355 _ (HeckeWeil.Money.payLeft _ _ _ q338 _ q358)
     let q360 := q291 + q34
     let q361 := HeckeWeil.Money.scale 144164841586000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022245149198105732 1 + (HeckeWeil.Money.scale 2080000600000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 208000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032100661060270000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q360
     have q362 := HeckeWeil.Money.payScale 1480000 1000001 q356 (q361 + q338 + q355) q33 q359
     have q363 := HeckeWeil.Money.payLe _ _ _ _ _ _ q357 q362 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.DB.rpQ q23 1000000 999999 (@HeckeWeil.Money.relax _ q23 q330)))
     have q364 := HeckeWeil.Money.stepLL _ _ _ q332 (HeckeWeil.Money.stepLL _ _ _ q348 q363)
     have q365 := HeckeWeil.Money.payLeft _ _ _ q288 _ (@HeckeWeil.Money.payRight 30000030000 _ q209 q250 q43 (@HeckeWeil.Money.payRight 30000030000 q44 q94 q208 q43 (@HeckeWeil.Money.payLeaf 30000030000 30000030000 q43)))
     let q366 := HeckeWeil.Money.scale 0 q10
     let q367 := q361 + (q337 + (q9 + q366 + q18))
     have q368 := HeckeWeil.Money.payRight _ _ _ q367 _ (HeckeWeil.Money.payLeft _ _ _ q354 _ q365)
     have q369 := HeckeWeil.Money.payRight _ _ _ q337 _ (@HeckeWeil.Money.payLeft 30000030000 _ q11 q18 q10 (@HeckeWeil.Money.payRight 30000030000 q366 _ q9 q10 (@HeckeWeil.Money.payLeaf 0 30000030000 q10)))
     have q370 := HeckeWeil.Money.payLeft _ _ _ q355 _ (HeckeWeil.Money.payRight _ _ _ q361 _ q369)
     let q371 := q250 + (q208 + q44)
     have q372 := HeckeWeil.Money.payRight _ _ _ q371 _ (@HeckeWeil.Money.payLeft 30000030000 q259 _ q287 q47 (@HeckeWeil.Money.payLeft 30000030000 q48 _ _ q47 (@HeckeWeil.Money.payLeaf 30000030000 30000030000 q47)))
     have q373 := HeckeWeil.Money.payRight _ _ _ q367 _ (HeckeWeil.Money.payLeft _ _ _ q354 _ q372)
     have q374 := HeckeWeil.Money.DB.mulPP _ _ (HeckeWeil.Money.DB.evenPos _ 70 q330) q245
     have q375 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q374)
     have q376 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q368 q370) q373 q375
     have q377 := HeckeWeil.Money.payRight _ _ _ q337 _ (@HeckeWeil.Money.payLeft 30000030000 _ _ q18 q8 (@HeckeWeil.Money.payLeft 30000030000 _ q9 q366 q8 (@HeckeWeil.Money.payLeaf 0 30000030000 q8)))
     let q378 := HeckeWeil.Money.scale 60000060000 q47 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     let q379 := q371 + (q378 + q287)
     let q380 := q379 + q354
     have q381 := HeckeWeil.Money.payLeft _ _ _ q380 _ (HeckeWeil.Money.payRight _ _ _ q361 _ q377)
     let q382 := HeckeWeil.Money.scale 0 q8
     have q383 := HeckeWeil.Money.payLeft _ _ _ (q382 + q366 + q18) _ (@HeckeWeil.Money.payRight 30000030000 q78 _ q336 q20 (@HeckeWeil.Money.payLeft 30000030000 _ _ _ q20 (HeckeWeil.Money.payLeaf 0 30000030000 q20)))
     have q384 := HeckeWeil.Money.payLeft _ _ _ q380 _ (HeckeWeil.Money.payRight _ _ _ q361 _ q383)
     let q385 := HeckeWeil.Money.scale 30000030000 q20 + HeckeWeil.Money.scale 0 (Real.log q3)
     let q386 := q336 + q385
     have q387 := HeckeWeil.Money.payRight _ _ _ q386 _ (@HeckeWeil.Money.payLeft 30000030000 _ _ q18 q10 (@HeckeWeil.Money.payRight 30000030000 q366 _ q382 q10 (@HeckeWeil.Money.payLeaf 0 30000030000 q10)))
     have q388 := HeckeWeil.Money.payLeft _ _ _ q380 _ (HeckeWeil.Money.payRight _ _ _ q361 _ q387)
     have q389 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q23 (@HeckeWeil.Money.NormLemma.co₂ _ q22 q22 _ _ (@HeckeWeil.Money.NormLemma.rr q22) (@HeckeWeil.Money.NormLemma.qp_nat 99))
       (@HeckeWeil.Money.NormLemma.ticomm q22 _)) (HeckeWeil.Money.NormLemma.qp_nat 69)
     have q390 := HeckeWeil.Money.NormLemma.tr _ _ _ q389 (HeckeWeil.Money.NormLemma.rpnat q23 69)
     have q391 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (q22 * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 70)))) _ (HeckeWeil.Money.Translate.rpowN (L u) 70) q390
     have q392 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) q391
     have q393 := HeckeWeil.Money.NormLemma.tr _ _ _ q392 (HeckeWeil.Money.NormLemma.ticomm q2 q42)
     have q394 := HeckeWeil.Money.Translate.r_le _ _ _ _ q393 (HeckeWeil.Money.NormLemma.rr q3)
     have q395 := HeckeWeil.Money.Translate.yes _ _ q394 (@And.left _ _ (@cells_boundsV u))
     have q396 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q3) (HeckeWeil.Money.stepTL _ _ _ q374 q395)
     have q397 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q396 q245)
     have q398 := HeckeWeil.Money.payLe _ _ _ _ _ _ q381 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q384 q388) (HeckeWeil.Money.weakenEq _ _ q397)
     let q399 := q382 + HeckeWeil.Money.scale 30000030000 q10 + q18
     let q400 := q386 + q399
     have q401 := HeckeWeil.Money.payLeaf 0 144164841586000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022245149198105732 1
     have q402 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2080000600000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 208000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032100661060270000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q401
     have q403 := HeckeWeil.Money.payLeft _ _ _ q400 _ (HeckeWeil.Money.payLeft _ _ _ q360 _ q402)
     let q404 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 2080000600000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 208000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032100661060270000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q360 + q400 + q380
     have q405 := HeckeWeil.Money.payScale 20800006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003209515105772 6931 q404 (q361 + q400 + q380) 1 (HeckeWeil.Money.payLeft _ _ _ q380 _ q403)
     have q406 := HeckeWeil.Money.payLeaf 208000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032100661060270000 208000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032095151057720000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q407 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2080000600000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q406
     have q408 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q407
     have q409 := HeckeWeil.Money.payLeft _ _ _ q400 _ (HeckeWeil.Money.payLeft _ _ _ q360 _ q408)
     let q410 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 2080000600000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 416000120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000064195812117990000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q360 + q400 + q380
     have q411 := HeckeWeil.Money.payScale 20800006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003209515105772 10000 q404 q410 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
       (HeckeWeil.Money.payLeft _ _ _ q380 _ q409)
     have q412 := HeckeWeil.Money.payLt _ _ _ _ _ _ q405 q411 HeckeWeil.Money.LogConst.lower
     have q413 := HeckeWeil.Money.payLeaf 208000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032105291058980000 208000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032090521059010000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q414 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2080000600000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q413
     have q415 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q414
     have q416 := HeckeWeil.Money.payLeft _ _ _ q400 _ (HeckeWeil.Money.payLeft _ _ _ q360 _ q415)
     let q417 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 2080000600000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 208000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032105291058980000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q360 + q400 + q380
     have q418 := HeckeWeil.Money.payScale 20800006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003209052105901 10000 q417 q410 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
       (HeckeWeil.Money.payLeft _ _ _ q380 _ q416)
     have q419 := HeckeWeil.Money.payLeaf 0 144185641592000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022245149198105732 1
     have q420 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2080000600000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 208000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032105291058980000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q419
     have q421 := HeckeWeil.Money.payLeft _ _ _ q400 _ (HeckeWeil.Money.payLeft _ _ _ q360 _ q420)
     let q422 := HeckeWeil.Money.scale 144185641592000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022245149198105732 1 + (HeckeWeil.Money.scale 2080000600000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 208000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032105291058980000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q360
     let q423 := q422 + q400
     have q424 := HeckeWeil.Money.payScale 20800006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003209052105901 6932 q417 (q423 + q380) 1 (HeckeWeil.Money.payLeft _ _ _ q380 _ q421)
     have q425 := HeckeWeil.Money.payLt _ _ _ _ _ _ q418 q424 HeckeWeil.Money.LogConst.upper
     have q426 := HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q376 q398) (HeckeWeil.Money.stepTT _ _ _ q412 q425)
     have q427 := HeckeWeil.Money.payRight _ _ _ q423 _ (@HeckeWeil.Money.payRight 2080000600000 _ q354 q379 _ (@HeckeWeil.Money.payLeft 2080000600000 _ _ _ _ (@HeckeWeil.Money.payRight 2080000600000 _ _ q353 _ q107)))
     let q428 := q353 + (HeckeWeil.Money.scale 2080000600000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 30000030000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0))) + (HeckeWeil.Money.scale 60000060000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 30000030000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 600000600000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 600000600000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
     have q429 := HeckeWeil.Money.payLeft _ _ _ q428 _ (@HeckeWeil.Money.payRight 2080000600000 _ _ q371 q52 (@HeckeWeil.Money.payRight 2080000600000 q287 _ q378 q52 (@HeckeWeil.Money.payRight 2080000600000 _ _ q286 q52
       (HeckeWeil.Money.payLeaf 0 2080000600000 q52))))
     have q430 := HeckeWeil.Money.payLe _ _ _ _ _ _ q427 (HeckeWeil.Money.payRight _ _ _ q423 _ q429) (@HeckeWeil.Money.DB.logPosLe _ q49 (@Real.exp_pos _) q280)
     have q431 := HeckeWeil.Money.payRight _ _ _ q422 _ (@HeckeWeil.Money.payLeft 60000060000 _ q386 q399 q25 (@HeckeWeil.Money.payLeft 60000060000 _ q336 q385 q25 (@HeckeWeil.Money.payRight 60000060000 _ q67 q335 q25 q62)))
     let q432 := q286 + HeckeWeil.Money.scale 2080000600000 q52
     let q433 := q378 + q432
     have q434 := HeckeWeil.Money.payLeft _ _ _ (q371 + q433 + q428) _ q431
     have q435 := HeckeWeil.Money.payLeft _ _ _ q433 _ (@HeckeWeil.Money.payRight 60000060000 _ q45 q250 q40 (@HeckeWeil.Money.payLeft 60000060000 q208 q41 q44 q40 (@HeckeWeil.Money.payLeaf 0 60000060000 q40)))
     let q436 := q335 + HeckeWeil.Money.scale 60000060000 q25
     let q437 := q422 + (q436 + q385 + q399)
     have q438 := HeckeWeil.Money.payRight _ _ _ q437 _ (HeckeWeil.Money.payLeft _ _ _ q428 _ q435)
     have q439 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 19)
     have q440 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 19
     have q441 := HeckeWeil.Money.NormLemma.qp_pow 9 0 20 99999999999999999999 0 rfl
     have q442 := HeckeWeil.Money.NormLemma.tr _ _ _ q439 (HeckeWeil.Money.NormLemma.tr _ _ _ q440 q441)
     have q443 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 20) q442
     have q444 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q443
     have q445 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)
     have q446 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 20) (HeckeWeil.Money.NormLemma.tr _ _ _ q444 q445)
     have q447 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q446 q446
     have q448 := HeckeWeil.Money.NormLemma.qp_add 99999999999999999999 0 99999999999999999999 0 199999999999999999999 0 rfl
     have q449 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q450 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 1) q446)
       (@HeckeWeil.Money.NormLemma.qp_mul 1 0 99999999999999999999 0 199999999999999999999 0 rfl)) (HeckeWeil.Money.NormLemma.rr q12)
     have q451 := HeckeWeil.Money.NormLemma.tr _ (2 * OfScientific.ofScientific 1 false 20 * q12) _ (HeckeWeil.Money.Translate.rdiv (2 * C0) q2) q450
     have q452 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q7 (@HeckeWeil.Money.Translate.rdiv q2 q3) (@HeckeWeil.Money.NormLemma.ticomm q2 _)) q451
     have q453 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q447 q448) q452
     have q454 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q447 q448) q453
     have q455 := HeckeWeil.Money.NormLemma.tr _ _ _ q454 (@HeckeWeil.Money.NormLemma.tr _ _ q15 (@HeckeWeil.Money.NormLemma.tiass' _ _ q14) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q14 q14
       (@HeckeWeil.Money.NormLemma.qp_mul 199999999999999999999 0 199999999999999999999 0 39999999999999999999999999999999999999999 0 rfl) (@HeckeWeil.Money.NormLemma.rr q14)))
     have q456 := HeckeWeil.Money.Translate.rdiv 1 (@HPow.hPow ℝ ℝ ℝ _ (L u) (1 / 3))
     have q457 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (HeckeWeil.Money.NormLemma.qp_nat 2)
     have q458 := HeckeWeil.Money.NormLemma.tr _ _ _ q457 (HeckeWeil.Money.NormLemma.qp_inv 2 0)
     have q459 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) q458
     have q460 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 2)
     have q461 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 1 3) (HeckeWeil.Money.NormLemma.tr _ _ _ q459 q460)
     have q462 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q23 (@HeckeWeil.Money.NormLemma.co₂ _ q22 q22 _ _ (@HeckeWeil.Money.NormLemma.rr q22) (@HeckeWeil.Money.NormLemma.qp_nat 99))
       (@HeckeWeil.Money.NormLemma.ticomm q22 _)) q461
     have q463 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q462)
     have q464 := HeckeWeil.Money.NormLemma.tr _ _ _ q463 (@HeckeWeil.Money.NormLemma.ti1' _)
     have q465 := HeckeWeil.Money.NormLemma.tr _ (@HMul.hMul ℝ ℝ ℝ _ 1 (@Inv.inv ℝ _ (@HPow.hPow ℝ ℝ ℝ _ (q22 * 100) (1 / 3)))) _ q456 q464
     have q466 := HeckeWeil.Money.Translate.r_le q6 (seedErrV u) _ _ (HeckeWeil.Money.NormLemma.co Real.sqrt _ _ q455) q465
     have q470 := HeckeWeil.Money.payLeaf 30000030000 30000030000 q47
     have q471 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q470
     let q472 := q250 + q45
     have q473 := HeckeWeil.Money.payRight _ _ _ q472 _ (HeckeWeil.Money.payLeft _ _ _ q432 _ q471)
     have q474 := HeckeWeil.Money.payRight _ _ _ q437 _ (HeckeWeil.Money.payLeft _ _ _ q428 _ q473)
     have q475 := HeckeWeil.Money.payRight _ _ _ q422 _ (@HeckeWeil.Money.payLeft 30000030000 _ _ q399 _ (@HeckeWeil.Money.payRight 30000030000 q385 _ q436 _ (@HeckeWeil.Money.payRight 30000030000 _ _ _ _ q71)))
     let q476 := q472 + (q259 + q432)
     have q477 := HeckeWeil.Money.payLeft _ _ _ (q476 + q428) _ q475
     have q478 := HeckeWeil.Money.payLe _ _ _ _ _ _ q474 q477 (@HeckeWeil.Money.DB.logPosLe _ q3 q374 q395)
     have q479 := HeckeWeil.Money.payLeaf 0 1480000000000 (Real.log q55)
     have q480 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q56) _ q479
     have q481 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2080000600000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 30000030000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0))) _ q480
     have q482 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 60000060000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 30000030000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 600000600000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 600000600000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q481
     let q483 := q436 + (HeckeWeil.Money.scale 30000030000 q20 + HeckeWeil.Money.scale 30000030000 (Real.log q3))
     let q484 := q483 + q399
     let q485 := q422 + q484
     have q486 := HeckeWeil.Money.payRight _ _ _ q485 _ (HeckeWeil.Money.payRight _ _ _ q476 _ q482)
     have q487 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log q55)) _ (HeckeWeil.Money.payLeaf 0 1480000000000 q56)
     have q488 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2080000600000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 30000030000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0))) _ q487
     have q489 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 60000060000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 30000030000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 600000600000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 600000600000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q488
     have q490 := HeckeWeil.Money.payRight _ _ _ q485 _ (HeckeWeil.Money.payRight _ _ _ q476 _ q489)
     have q495 := fun (q491 : 0 < q23) => have q494 := (fun (q492 : q22 ≤ 0) => have q493 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 99 0 q22) q492 :); (HeckeWeil.Money.absurdLe _ _ q493 q491 :) :);
       (HeckeWeil.Money.refuteLe _ _ q494 :)
     let q497 := Real.log (q21 ^ 100)
     let q503 := HeckeWeil.Money.scale 1 q55
     let q504 := q310 + q503
     let q505 := HeckeWeil.Money.scale 1 q497
     let q506 := HeckeWeil.Money.scale 68 q50 + (HeckeWeil.Money.scale 68 q306 + q505)
     let q507 := q304 + q503
     let q508 := q507 + q506
     have q509 := HeckeWeil.Money.payScale 1 100 (q504 + q506) q508 q22 (@HeckeWeil.Money.payLeft 100 _ _ _ q22 (@HeckeWeil.Money.payLeft 100 q310 q304 _ q22 (@HeckeWeil.Money.payLeaf 0 100 q22)))
     have q510 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 68 q306) _ (HeckeWeil.Money.payLeaf 1 1 q497)
     have q511 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 68 q50) _ q510
     have q513 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2 q497) _ (HeckeWeil.Money.payLeaf 68 68 q306)
     have q514 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q50) _ q513
     let q518 := HeckeWeil.Money.scale 68 q22 + q503
     have q519 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q50) _ q510
     have q520 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 68 q22) _ (HeckeWeil.Money.payLeaf 1 1 q55)
     have q521 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q50 + (HeckeWeil.Money.scale 68 q306 + q505)) _ q520
     have q523 := HeckeWeil.Money.payZero 68 (HeckeWeil.Money.scale 68 q22 + HeckeWeil.Money.scale 2 q55 + (HeckeWeil.Money.scale 0 q50 + (HeckeWeil.Money.scale 68 q306 + q505)))
     have q524 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 68 q306 + q505) _ (HeckeWeil.Money.payLeaf 0 68 q50)
     have q525 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 68 q22 + HeckeWeil.Money.scale 2 q55) _ q524
     have q526 := HeckeWeil.Money.payLeft _ _ _ q503 _ (HeckeWeil.Money.payLeaf 68 32 q22)
     have q527 := HeckeWeil.Money.payScale 1 32 (q518 + q506) q508 q22 (HeckeWeil.Money.payLeft _ _ _ q506 _ q526)
     have q532 := fun (q496 : q497 = q304) (q498 : q306 = q50) (q499 : q306 ≤ q22) (q500 : q497 ≤ q55) (q501 : 0 < q50) => have q512 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q509 (HeckeWeil.Money.payRight _ _ _ q504 _ q511)
       (HeckeWeil.Money.flipEq _ _ q496) :); have q515 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 68 _ _ q504 q50 (@HeckeWeil.Money.payLeft 68 _ _ _ q50 (@HeckeWeil.Money.payLeaf 0 68 q50)))
       (HeckeWeil.Money.payRight _ _ _ q504 _ q514) (HeckeWeil.Money.flipEq _ _ q498) :); have q516 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q504 _ q514) (@HeckeWeil.Money.payLeft 68 q504 _ _ q22
       (@HeckeWeil.Money.payLeft 68 q310 _ q503 q22 (@HeckeWeil.Money.payLeaf 0 68 q22))) q499 :); have q517 := (HeckeWeil.Money.stepLL _ _ _ q512 (HeckeWeil.Money.stepLL _ _ _ q515 q516) :); have q522 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (HeckeWeil.Money.payRight _ _ _ q518 _ q519) q521 q500 :); have q531 := (fun (q502 : q55 < HeckeWeil.Money.scale 32 q22) => have q528 := (HeckeWeil.Money.payLt _ _ _ _ _ _
       (@HeckeWeil.Money.payLeft 1 q518 _ q506 q55 q520) q527 q502 :); have q529 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q523 q525 q501) q528 :); have q530 := (HeckeWeil.Money.stepLT _ _ _ q517
       (HeckeWeil.Money.stepLT _ _ _ q522 q529) :); (HeckeWeil.Money.crash _ q530 :) :); (HeckeWeil.Money.refuteLt _ _ q531 :)
     have q533 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.DB.evenPos _ 100 q232) q235
     have q534 := HeckeWeil.Money.protectCut _ q532 (HeckeWeil.Money.DB.powLog q21 100) (HeckeWeil.Money.DB.rpLog _ _ _ q327 q328) q329 q533 (HeckeWeil.Money.DB.mulPP _ _ q273 q281)
     have q535 := HeckeWeil.Money.Bridge.pay _ (HeckeWeil.Money.scale 32 q22) _ (@HeckeWeil.Money.Bridge.dyadic _ q22 q30 (@HeckeWeil.Money.Bridge.right q22) 5) _ _ _ (HeckeWeil.Money.Bridge.right q55)
       (HeckeWeil.Money.protectCut _ q495 q330) q534
     have q536 := HeckeWeil.Money.Translate.rdiv (Nat.cast 1000001) ((10 ^ 6 : ℝ) :)
     have q537 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 5)
     have q538 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 5
     have q539 := HeckeWeil.Money.NormLemma.qp_pow 9 0 6 999999 0 rfl
     have q540 := HeckeWeil.Money.NormLemma.tr _ _ _ q537 (HeckeWeil.Money.NormLemma.tr _ _ _ q538 q539)
     have q541 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 6) q540
     have q542 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q541) (HeckeWeil.Money.NormLemma.qp_inv 999999 0)
     have q543 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1000000) q542
     have q544 := HeckeWeil.Money.NormLemma.qp_mul 1000000 0 0 999999 1000000 999999 rfl
     have q545 := HeckeWeil.Money.NormLemma.tr _ _ _ q536 (HeckeWeil.Money.NormLemma.tr _ _ _ q543 q544)
     have q546 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1000001 6) q545
     have q547 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q23 (@HeckeWeil.Money.NormLemma.co₂ _ q22 q22 _ _ (@HeckeWeil.Money.NormLemma.rr q22) (@HeckeWeil.Money.NormLemma.qp_nat 99))
       (@HeckeWeil.Money.NormLemma.ticomm q22 _)) q546
     have q548 := HeckeWeil.Money.Translate.r_le _ (@HPow.hPow ℝ ℝ ℝ _ (L u) 1.000001) _ _ (HeckeWeil.Money.NormLemma.rr q55) q547
     have q549 := HeckeWeil.Money.Translate.yes _ _ q548 (@And.right _ _ (@P_bounds u))
     have q550 := HeckeWeil.Money.payLe _ _ _ _ _ _ q486 q490 (HeckeWeil.Money.DB.logPosLe _ _ q535 q549)
     let q552 := HeckeWeil.Money.scale 4760001800000 (Real.log 1) + HeckeWeil.Money.scale 0 q30 + q34
     have q553 := HeckeWeil.Money.payLeaf 208000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032096411058980000 8880000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q554 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2080000600000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q553
     have q555 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 144185641592000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022245149198105732 1) _ q554
     have q556 := HeckeWeil.Money.payLeft _ _ _ q484 _ (HeckeWeil.Money.payLeft _ _ _ q552 _ q555)
     let q557 := q476 + (HeckeWeil.Money.scale 0 (Real.log q55) + q57 + (HeckeWeil.Money.scale 2080000600000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 30000030000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0))) + (HeckeWeil.Money.scale 60000060000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 30000030000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 600000600000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 600000600000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     let q558 := HeckeWeil.Money.scale 144185641592000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022245149198105732 1 + (HeckeWeil.Money.scale 2080000600000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 208000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032096411058980000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q552 + q484
     have q559 := HeckeWeil.Money.payScale 1480000000000 6 (q558 + q557)
       (HeckeWeil.Money.scale 144185641592000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022245149198105732 1 + (HeckeWeil.Money.scale 2080000600000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 208000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032105291058980000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q552 + q484 + q557) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q557 _ q556)
     have q560 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 144185641592000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022245149198105732 1 + (HeckeWeil.Money.scale 2080000600000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 208000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032105291058980000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@HeckeWeil.Money.payLeft 1480000000000 _ q291 q34 q30 (@HeckeWeil.Money.payRight 1480000000000 _ _ _ q30 (@HeckeWeil.Money.payLeaf 0 1480000000000 q30)))
     have q561 := HeckeWeil.Money.payLeft _ _ _ q557 _ (HeckeWeil.Money.payLeft _ _ _ q484 _ q560)
     have q562 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2080000600000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 30000030000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0))) _ (HeckeWeil.Money.payLeft _ _ _ q57 _ q479)
     have q563 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 60000060000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 30000030000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 600000600000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 600000600000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q562
     have q564 := HeckeWeil.Money.payRight _ _ _ q558 _ (HeckeWeil.Money.payRight _ _ _ q476 _ q563)
     let q571 := HeckeWeil.Money.scale 36 q50 + (HeckeWeil.Money.scale 36 q306 + q505)
     let q572 := q507 + q571
     have q573 := HeckeWeil.Money.payScale 1 100 (q504 + q571) q572 q22 (@HeckeWeil.Money.payLeft 100 q504 q507 _ q22 (@HeckeWeil.Money.payLeft 100 q310 q304 q503 q22 (@HeckeWeil.Money.payLeaf 0 100 q22)))
     have q575 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2 q497) _ (HeckeWeil.Money.payLeaf 36 36 q306)
     have q576 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q50) _ q575
     let q580 := HeckeWeil.Money.scale 36 q22 + q503
     have q581 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 36 q306) _ (HeckeWeil.Money.payLeaf 1 1 q497)
     have q582 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q50) _ q581
     have q583 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 36 q22) _ (HeckeWeil.Money.payLeaf 1 1 q55)
     have q584 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q50 + (HeckeWeil.Money.scale 36 q306 + q505)) _ q583
     have q586 := HeckeWeil.Money.payZero 36 (HeckeWeil.Money.scale 36 q22 + HeckeWeil.Money.scale 2 q55 + (HeckeWeil.Money.scale 0 q50 + (HeckeWeil.Money.scale 36 q306 + q505)))
     have q587 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 36 q306 + q505) _ (HeckeWeil.Money.payLeaf 0 36 q50)
     have q588 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 36 q22 + HeckeWeil.Money.scale 2 q55) _ q587
     have q589 := HeckeWeil.Money.payLeft _ _ _ q503 _ (HeckeWeil.Money.payLeaf 36 64 q22)
     have q590 := HeckeWeil.Money.payScale 1 64 (q580 + q571) q572 q22 (HeckeWeil.Money.payLeft _ _ _ q571 _ q589)
     have q595 := fun (q565 : q497 = q304) (q566 : q306 = q50) (q567 : q306 ≤ q22) (q568 : q497 ≤ q55) (q569 : 0 < q50) => have q574 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q573 (@HeckeWeil.Money.payRight 1 q571 _ q504 q497
       (@HeckeWeil.Money.payRight 1 _ _ _ q497 (@HeckeWeil.Money.payRight 1 q505 _ _ q497 (HeckeWeil.Money.payLeaf 1 1 q497)))) (HeckeWeil.Money.flipEq _ _ q565) :); have q577 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (@HeckeWeil.Money.payRight 36 _ _ q504 q50 (@HeckeWeil.Money.payLeft 36 _ _ _ q50 (@HeckeWeil.Money.payLeaf 0 36 q50))) (HeckeWeil.Money.payRight _ _ _ q504 _ q576) (HeckeWeil.Money.flipEq _ _ q566) :);
       have q578 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q504 _ q576) (@HeckeWeil.Money.payLeft 36 q504 _ _ q22 (@HeckeWeil.Money.payLeft 36 q310 _ q503 q22 (@HeckeWeil.Money.payLeaf 0 36 q22))) q567 :);
       have q579 := (HeckeWeil.Money.stepLL _ _ _ q574 (HeckeWeil.Money.stepLL _ _ _ q577 q578) :); have q585 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q580 _ q582) q584 q568 :); have q594 := (fun
       (q570 : q55 ≤ HeckeWeil.Money.scale 64 q22) => have q591 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 q580 _ q571 q55 q583) q590 q570 :); have q592 := (HeckeWeil.Money.stepTL _ _ _
       (HeckeWeil.Money.payLt _ _ _ _ _ _ q586 q588 q569) q591 :); have q593 := (HeckeWeil.Money.stepLT _ _ _ q579 (HeckeWeil.Money.stepLT _ _ _ q585 q592) :); (HeckeWeil.Money.crash _ q593 :) :); (HeckeWeil.Money.refuteLe _ _ q594 :)
     have q596 := HeckeWeil.Money.protectCut _ q595 (HeckeWeil.Money.DB.powLog q21 100) (HeckeWeil.Money.DB.rpLog _ _ _ q327 q328) q329 q533 (HeckeWeil.Money.DB.mulPP _ _ q273 q281)
     have q597 := HeckeWeil.Money.Bridge.cmpLt _ (HeckeWeil.Money.scale 64 q22) _ (@HeckeWeil.Money.Bridge.dyadic _ q22 q30 (@HeckeWeil.Money.Bridge.right q22) 6) _ _ _ (HeckeWeil.Money.Bridge.right q55)
       (HeckeWeil.Money.protectCut _ q495 q330) q596
     have q598 := HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q559 q561) q564 q597
     have q599 := HeckeWeil.Money.payLeft _ _ _ q59 _ (@HeckeWeil.Money.payRight 2080000600000 _ _ q472 q51 (@HeckeWeil.Money.payRight 2080000600000 q53 q432 q259 q51 (@HeckeWeil.Money.payLeft 2080000600000 _ q286 _ q51 q260)))
     have q600 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 144185641592000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022245149198105732 1 + (HeckeWeil.Money.scale 2080000600000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 208000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032096411058980000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@HeckeWeil.Money.payLeft 2080000600000 _ q189 q34 q30 (@HeckeWeil.Money.payRight 2080000600000 _ q31 _ q30 (@HeckeWeil.Money.payLeaf 0 2080000600000 q30)))
     let q601 := q259 + q53
     have q602 := HeckeWeil.Money.payLeft _ _ _ (q472 + q601 + q59) _ (HeckeWeil.Money.payLeft _ _ _ q484 _ q600)
     have q606 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q306) _ (HeckeWeil.Money.payLeaf 0 1 q50)
     have q607 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q22) _ q606
     have q608 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q50) _ (HeckeWeil.Money.payLeaf 1 1 q306)
     have q609 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q22) _ q608
     have q614 := fun (q603 : q306 = q50) (q604 : q306 ≤ q22) => have q610 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q607 q609 (HeckeWeil.Money.flipEq _ _ q603) :); have q613 := (fun (q605 : q22 < q50) =>
       have q611 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q306 q22 q609 (@HeckeWeil.Money.payLeft 1 _ _ _ q22 (@HeckeWeil.Money.payLeaf 1 1 q22)) q604) (@HeckeWeil.Money.payLt 0 _ _ _ q22 q50
       (@HeckeWeil.Money.payLeft 1 _ _ _ q22 (@HeckeWeil.Money.payLeaf 1 1 q22)) q607 q605) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q610 q611) :) :); (HeckeWeil.Money.refuteLt _ _ q613 :)
     have q615 := HeckeWeil.Money.protectCut _ q614 (HeckeWeil.Money.DB.rpLog _ _ _ q327 q328) q329
     have q616 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q50) _ _ _ (HeckeWeil.Money.Bridge.right q22) (HeckeWeil.Money.DB.mulPP _ _ q273 q281) q615
     have q617 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q558 _ q599) q602 q616
     have q618 := HeckeWeil.Money.payLeaf 30000030000 30000030000 q38
     have q619 := HeckeWeil.Money.payLeft _ _ _ q601 _ (HeckeWeil.Money.payLeft _ _ _ q45 _ q618)
     let q620 := q189 + q34
     let q621 := HeckeWeil.Money.scale 144185641592000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022245149198105732 1 + (HeckeWeil.Money.scale 2080000600000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 208000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032096411058980000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q620 + q484
     have q622 := HeckeWeil.Money.payRight _ _ _ q621 _ (HeckeWeil.Money.payLeft _ _ _ q59 _ q619)
     have q623 := HeckeWeil.Money.payLeaf 208000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032096411058980000 30000030000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q624 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2080000600000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q623
     have q625 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 144185641592000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022245149198105732 1) _ q624
     have q626 := HeckeWeil.Money.payLeft _ _ _ q484 _ (HeckeWeil.Money.payLeft _ _ _ q620 _ q625)
     let q627 := q46 + q601 + q59
     let q628 := HeckeWeil.Money.scale 144185641592000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022245149198105732 1 + (HeckeWeil.Money.scale 2080000600000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 208000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032096441059010000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q620
     have q629 := HeckeWeil.Money.payScale 30000030000 1 (q621 + q627) (q628 + q484 + q627) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q627 _ q626)
     have q630 := HeckeWeil.Money.payRight _ _ _ q483 _ (@HeckeWeil.Money.payLeft 30000030000 _ q11 q18 q8 (@HeckeWeil.Money.payLeft 30000030000 q382 q9 _ q8 (@HeckeWeil.Money.payLeaf 0 30000030000 q8)))
     have q631 := HeckeWeil.Money.payLeft _ _ _ q627 _ (HeckeWeil.Money.payRight _ _ _ q628 _ q630)
     let q634 := HeckeWeil.Money.scale 2 q13
     let q636 := HeckeWeil.Money.scale 2 q7
     let q637 := HeckeWeil.Money.scale 0 q14
     have q638 := HeckeWeil.Money.payLeft _ _ _ (q634 + q637) _ (HeckeWeil.Money.payLeaf 2 2 q7)
     let q639 := HeckeWeil.Money.scale 4 q7
     have q640 := HeckeWeil.Money.payRight _ _ _ q639 _ (@HeckeWeil.Money.payLeft 2 q634 _ q637 q13 (@HeckeWeil.Money.payLeaf 2 2 q13))
     have q646 := fun (q632 : q14 = q14) (q633 : q634 ≤ q14) => have q641 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2 _ _ q636 q14 (@HeckeWeil.Money.payRight 2 _ _ q634 q14 (@HeckeWeil.Money.payLeaf 0 2 q14)))
       (HeckeWeil.Money.payPlus _ _ _ _ _ _ q638 q640) (HeckeWeil.Money.weakenEq _ _ q632) :); have q642 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 2 _ _ q13 q640) (@HeckeWeil.Money.payRight 1 _ _ q639 q14
       (@HeckeWeil.Money.payRight 1 q637 _ q634 q14 (@HeckeWeil.Money.payLeaf 0 1 q14))) q633 :); have q645 := (fun (q635 : q636 < q14) => have q643 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 2 _ _ q7
       (@HeckeWeil.Money.payLeft 2 q636 q639 _ q7 (HeckeWeil.Money.payLeaf 2 2 q7))) (@HeckeWeil.Money.payRight 1 _ _ q636 q14 (@HeckeWeil.Money.payRight 1 _ _ q634 q14 (@HeckeWeil.Money.payLeaf 1 1 q14))) q635 :);
       have q644 := (HeckeWeil.Money.stepLT _ _ _ q641 (HeckeWeil.Money.stepLT _ _ _ q642 q643) :); (HeckeWeil.Money.crash _ q644 :) :); (HeckeWeil.Money.refuteLt _ _ q645 :)
     let q648 := Real.log q13
     let q649 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q648
     have q654 := fun (q647 : q649 ≤ q38) (q650 : 0 < q14) => have q653 := (fun (q651 : q14 < q634) => HeckeWeil.Money.absurdLt _ _ (@HeckeWeil.Money.Bridge.cmpLt _ q14 q38 (HeckeWeil.Money.Bridge.right q14) _ q634 q649
       (@HeckeWeil.Money.Bridge.dyadic _ q13 q648 (@HeckeWeil.Money.Bridge.right q13) 1) q650 q651) q647 :); (HeckeWeil.Money.refuteLt _ _ q653 :)
     let q657 := q30 + 1 + -HeckeWeil.Money.scale 128 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     let q667 := Real.log q12
     let q669 := Real.log (P u ^ 90000)
     let q693 := HeckeWeil.Money.scale 5323776 q10 + HeckeWeil.Money.scale 5323776 q667
     let q694 := HeckeWeil.Money.scale 5323776 q648
     let q695 := q694 + HeckeWeil.Money.scale 5323776 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0))
     let q696 := q693 + q695
     let q697 := HeckeWeil.Money.scale 3549184 q33
     let q698 := q697 + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
     have q699 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10647552 q25) _ (HeckeWeil.Money.payLeaf 10647552 10647552 q26)
     have q700 := HeckeWeil.Money.payLeft _ _ _ q696 _ (HeckeWeil.Money.payRight _ _ _ q698 _ q699)
     let q701 := HeckeWeil.Money.scale 47913984000000 q22 + HeckeWeil.Money.scale 479139840000 q55
     let q702 := HeckeWeil.Money.scale 16304283884131974803368715526492023175411400704000000 q30
     let q703 := HeckeWeil.Money.scale 235203172015752665945884528656838187758387199948799999999999999999999999999999999999999999999999997936571980032682491763392865474704852323179428781982070 (Real.log 1) + q702
     let q704 := HeckeWeil.Money.scale 16304283884131974803368715526492023175411400700450816
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 235203172015752665945884528656838187758387199948800000000000000000000000000000000000000000000000000023520317201575266594588452865683818775838720000000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q703
     let q705 := HeckeWeil.Money.scale 163042838841319748033687155264920231754114007004508160000000000000000000000000000000000000000000000016304283884131974803368715526492023175411400704000000 1 + q701 + q704
     let q706 := HeckeWeil.Money.scale 5323776 q16
     let q707 := q706 + HeckeWeil.Money.scale 5323776 (Real.log (HeckeWeil.Money.NormLemma.qp 39999999999999999999999999999999999999999 0))
     let q708 := HeckeWeil.Money.scale 5323776 q38
     let q709 := q708 + HeckeWeil.Money.scale 10647552 q40
     let q710 := q707 + q709
     let q711 := HeckeWeil.Money.scale 5323776 q669
     let q712 := HeckeWeil.Money.scale 16304283884131974803368715526492023175411400700450816 q52
     let q713 := HeckeWeil.Money.scale 16304283884131974803368715526492023175411400700450816 q51 + q712
     let q714 := HeckeWeil.Money.scale 479139840000 q497 + HeckeWeil.Money.scale 16304283884131974803368715526492023175411400700450816 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 5323776 (Real.log
       (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 15971328 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 5323776 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + HeckeWeil.Money.scale 5323776 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 163262464 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
     let q715 := q710 + (q711 + HeckeWeil.Money.scale 235203172015752665945884528656838187758387199948799999999999999999999999999999999999999999999999997936571980032682491763392865474704852323179428781982070 (Real.log (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))) + q713) + q714
     have q716 := HeckeWeil.Money.payLeft _ _ _ q715 _ (HeckeWeil.Money.payRight _ _ _ q705 _ q700)
     have q717 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 21295104 q26) _ (HeckeWeil.Money.payLeaf 10647552 10647552 q25)
     have q718 := HeckeWeil.Money.payLeft _ _ _ q696 _ (HeckeWeil.Money.payRight _ _ _ q698 _ q717)
     have q719 := HeckeWeil.Money.payLeft _ _ _ q715 _ (HeckeWeil.Money.payRight _ _ _ q705 _ q718)
     let q721 := HeckeWeil.Money.scale 21295104 q25
     let q722 := HeckeWeil.Money.scale 21295104 q26 + q721
     let q723 := q698 + q722
     have q724 := HeckeWeil.Money.payRight _ _ _ q723 _ (@HeckeWeil.Money.payLeft 5323776 _ q693 q695 q667 (@HeckeWeil.Money.payRight 5323776 _ _ _ q667 (@HeckeWeil.Money.payLeaf 0 5323776 q667)))
     have q725 := HeckeWeil.Money.payLeft _ _ _ q715 _ (HeckeWeil.Money.payRight _ _ _ q705 _ q724)
     have q726 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q667) _ (HeckeWeil.Money.payLeaf 0 5323776 q10)
     have q727 := HeckeWeil.Money.payRight _ _ _ q723 _ (HeckeWeil.Money.payLeft _ _ _ q695 _ q726)
     have q728 := HeckeWeil.Money.payLeft _ _ _ q715 _ (HeckeWeil.Money.payRight _ _ _ q705 _ q727)
     have q730 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 47913984000000 q22) _ (HeckeWeil.Money.payLeaf 0 479139840000 q55)
     have q731 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 163042838841319748033687155264920231754114007004508160000000000000000000000000000000000000000000000016304283884131974803368715526492023175411400704000000 1) _ q730
     let q732 := q366 + HeckeWeil.Money.scale 0 q667
     let q733 := q723 + (q732 + q695)
     have q734 := HeckeWeil.Money.payLeft _ _ _ q733 _ (HeckeWeil.Money.payLeft _ _ _ q704 _ q731)
     let q735 := HeckeWeil.Money.scale 163042838841319748033687155264920231754114007004508160000000000000000000000000000000000000000000000016304283884131974803368715526492023175411400704000000 1 + (HeckeWeil.Money.scale 47913984000000 q22 + HeckeWeil.Money.scale 0 q55) + q704 + q733
     have q736 := HeckeWeil.Money.payScale 5323776 90000 (q735 + q715) (q705 + q733 + q715) q55 (HeckeWeil.Money.payLeft _ _ _ q715 _ q734)
     have q737 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 235203172015752665945884528656838187758387199948799999999999999999999999999999999999999999999999997936571980032682491763392865474704852323179428781982070 (Real.log
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeaf 5323776 5323776 q669)
     have q738 := HeckeWeil.Money.payRight _ _ _ q710 _ (HeckeWeil.Money.payLeft _ _ _ q713 _ q737)
     have q739 := HeckeWeil.Money.payRight _ _ _ q735 _ (HeckeWeil.Money.payLeft _ _ _ q714 _ q738)
     have q741 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q55) _ (HeckeWeil.Money.payLeaf 0 47913984000000 q22)
     have q742 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 163042838841319748033687155264920231754114007004508160000000000000000000000000000000000000000000000016304283884131974803368715526492023175411400704000000 1) _ q741
     have q743 := HeckeWeil.Money.payLeft _ _ _ q733 _ (HeckeWeil.Money.payLeft _ _ _ q704 _ q742)
     let q744 := HeckeWeil.Money.scale 10647552 q669 + HeckeWeil.Money.scale 235203172015752665945884528656838187758387199948799999999999999999999999999999999999999999999999997936571980032682491763392865474704852323179428781982070 (Real.log
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q713
     let q745 := q710 + q744
     let q746 := q745 + q714
     let q747 := q310 + HeckeWeil.Money.scale 0 q55
     let q748 := HeckeWeil.Money.scale 163042838841319748033687155264920231754114007004508160000000000000000000000000000000000000000000000016304283884131974803368715526492023175411400704000000 1 + q747 + q704 + q733
     have q749 := HeckeWeil.Money.payScale 479139840000 100 (q748 + q746) (q735 + q746) q22 (HeckeWeil.Money.payLeft _ _ _ q746 _ q743)
     have q750 := HeckeWeil.Money.payLeaf 479139840000 479139840000 q497
     have q751 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 16304283884131974803368715526492023175411400700450816 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q750
     have q752 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 5323776 (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 15971328 (Real.log
       (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) _ q751
     have q753 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 5323776 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + HeckeWeil.Money.scale 5323776 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 163262464 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q752
     have q754 := HeckeWeil.Money.payRight _ _ _ q748 _ (HeckeWeil.Money.payRight _ _ _ q745 _ q753)
     have q757 := HeckeWeil.Money.payLeaf 16304283884131974803368715526492023175411400704000000 163042838841319748033687155264920231754114007004508160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
     have q758 := HeckeWeil.Money.payLeft _ _ _ q704 _ (HeckeWeil.Money.payLeft _ _ _ q747 _ q757)
     let q759 := HeckeWeil.Money.scale 958279680000 q497
     let q760 := q759 + HeckeWeil.Money.scale 16304283884131974803368715526492023175411400700450816 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 5323776 (Real.log
       (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 15971328 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 5323776 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + HeckeWeil.Money.scale 5323776 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 163262464 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
     let q761 := q745 + q760
     have q762 := HeckeWeil.Money.payLeft _ _ _ q761 _ (HeckeWeil.Money.payLeft _ _ _ q733 _ q758)
     let q763 := HeckeWeil.Money.scale 16304283884131974803368715526492023175411400704000000 1 + q747
     let q764 := q763 + q704 + q733
     let q765 := q764 + q761
     have q766 := HeckeWeil.Money.payScale 16304283884131974803368715526492023175411400700450816 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q765 (q748 + q761) 1 q762
     have q767 := HeckeWeil.Money.payLeaf 16304283884131974803368715526492023175411400700450816 16304283884131974803368715526492023175411400700450816
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     have q768 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 235203172015752665945884528656838187758387199948800000000000000000000000000000000000000000000000000023520317201575266594588452865683818775838720000000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))) _ q767
     have q769 := HeckeWeil.Money.payRight _ _ _ q763 _ (HeckeWeil.Money.payLeft _ _ _ q703 _ q768)
     have q770 := HeckeWeil.Money.payLeft _ _ _ q761 _ (HeckeWeil.Money.payLeft _ _ _ q733 _ q769)
     have q771 := HeckeWeil.Money.payScale 16304283884131974803368715526492023175411400700450816 1 q765 (q763 + (HeckeWeil.Money.scale 32608567768263949606737431052984046350822801400901632
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 235203172015752665945884528656838187758387199948800000000000000000000000000000000000000000000000000023520317201575266594588452865683818775838720000000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q703) + q733 + q761) (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q770
     have q773 := HeckeWeil.Money.payLeaf 16304283884131974803368715526492023175411400700450816 16304283884131974803368715526492023175411400700450816 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     have q774 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 5323776 (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 15971328 (Real.log
       (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) _ (HeckeWeil.Money.payRight _ _ _ q759 _ q773)
     have q775 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 5323776 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + HeckeWeil.Money.scale 5323776 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 163262464 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q774
     have q776 := HeckeWeil.Money.payRight _ _ _ q764 _ (HeckeWeil.Money.payRight _ _ _ q745 _ q775)
     have q778 := HeckeWeil.Money.payLeaf 235203172015752665945884528656838187758387199948799999999999999999999999999999999999999999999999997936571980032682491763392865474704852323179428781982070 16304283884131974803368715526492023175411400664958976
       (Real.log 1)
     have q779 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16304283884131974803368715526492023175411400700450816
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 235203172015752665945884528656838187758387199948800000000000000000000000000000000000000000000000000023520317201575266594588452865683818775838720000000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q702 _ q778)
     have q780 := HeckeWeil.Money.payLeft _ _ _ q733 _ (HeckeWeil.Money.payRight _ _ _ q763 _ q779)
     let q781 := q759 + HeckeWeil.Money.scale 32608567768263949606737431052984046350822801400901632 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     let q782 := q781 + (HeckeWeil.Money.scale 5323776 (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 15971328 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)))
     let q783 := q782 + (HeckeWeil.Money.scale 5323776 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + HeckeWeil.Money.scale 5323776 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 163262464
       (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
     have q784 := HeckeWeil.Money.payLeft _ _ _ (q745 + q783) _ q780
     have q786 := HeckeWeil.Money.payLeft _ _ _ q744 _ (@HeckeWeil.Money.payLeft 5323776 _ q707 q709 _ (@HeckeWeil.Money.payRight 5323776 _ _ q706 _ (@HeckeWeil.Money.payLeaf 0 5323776 _)))
     let q787 := HeckeWeil.Money.scale 235203172015752665945884528656838187758387199948799999999999999999999999999999999999999999999999997952876263916814466566761581001196875498590829446941046 (Real.log 1) + q702
     let q788 := q763 + (HeckeWeil.Money.scale 16304283884131974803368715526492023175411400700450816
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 235203172015752665945884528656838187758387199948800000000000000000000000000000000000000000000000000023520317201575266594588452865683818775838720000000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q787) + q733
     have q789 := HeckeWeil.Money.payRight _ _ _ q788 _ (HeckeWeil.Money.payLeft _ _ _ q783 _ q786)
     have q790 := HeckeWeil.Money.payLeaf 5323776 5323776 (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0))
     have q791 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 15971328 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) _ q790
     have q792 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 5323776 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + HeckeWeil.Money.scale 5323776 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 163262464 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _
       (HeckeWeil.Money.payRight _ _ _ q781 _ q791)
     let q793 := q706 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 39999999999999999999999999999999999999999 0))
     let q794 := q793 + q709 + q744
     have q795 := HeckeWeil.Money.payRight _ _ _ q788 _ (HeckeWeil.Money.payRight _ _ _ q794 _ q792)
     let q796 := q794 + q783
     let q797 := q781 + (HeckeWeil.Money.scale 10647552 (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 15971328 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)))
     let q798 := q794 + (q797 + (HeckeWeil.Money.scale 5323776 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + HeckeWeil.Money.scale 5323776 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 163262464
       (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     let q799 := q788 + q798
     have q800 := HeckeWeil.Money.payScale 5323776 1 (q788 + q796) q799 (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) q795
     have q801 := HeckeWeil.Money.payLeaf 5323776 5323776 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0))
     have q802 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 5323776 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))) _ q801
     have q803 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 163262464 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q802
     have q804 := HeckeWeil.Money.payRight _ _ _ q794 _ (HeckeWeil.Money.payRight _ _ _ q797 _ q803)
     have q805 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q800 (HeckeWeil.Money.payRight _ _ _ q788 _ q804)
     have q808 := HeckeWeil.Money.payLeaf 235203172015752665945884528656838187758387199948800000000000000000000000000000000000000000000000000023520317201575266594588452865683818775838720000000000 223598592 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))
     have q809 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16304283884131974803368715526492023175411400700450816
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q808
     have q810 := HeckeWeil.Money.payRight _ _ _ q763 _ (HeckeWeil.Money.payLeft _ _ _ q787 _ q809)
     have q811 := HeckeWeil.Money.payLeft _ _ _ q798 _ (HeckeWeil.Money.payLeft _ _ _ q733 _ q810)
     have q812 := HeckeWeil.Money.payScale 5323776 42 q799 (q763 + (HeckeWeil.Money.scale 16304283884131974803368715526492023175411400700450816
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 235203172015752665945884528656838187758387199948800000000000000000000000000000000000000000000000000023520317201575266594588452865683818775838720223598592
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q787) + q733 + q798) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q811
     have q813 := HeckeWeil.Money.payLeaf 235203172015752665945884528656838187758387199948799999999999999999999999999999999999999999999999997952876263916814466566761581001196875498590829446941046 5323776 (Real.log 1)
     have q814 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16304283884131974803368715526492023175411400700450816
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 235203172015752665945884528656838187758387199948800000000000000000000000000000000000000000000000000023520317201575266594588452865683818775838720223598592
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q702 _ q813)
     have q815 := HeckeWeil.Money.payLeft _ _ _ q733 _ (HeckeWeil.Money.payRight _ _ _ q763 _ q814)
     have q816 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q812 (HeckeWeil.Money.payLeft _ _ _ q798 _ q815)
     have q818 := HeckeWeil.Money.payLeaf 15971328 10647552 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))
     have q819 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5323776 (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0))) _ q818
     have q820 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 5323776 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + HeckeWeil.Money.scale 5323776 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 163262464 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _
       (HeckeWeil.Money.payRight _ _ _ q781 _ q819)
     let q821 := q763 + (HeckeWeil.Money.scale 16304283884131974803368715526492023175411400700450816
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 235203172015752665945884528656838187758387199948800000000000000000000000000000000000000000000000000023520317201575266594588452865683818775838720223598592
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 235203172015752665945884528656838187758387199948799999999999999999999999999999999999999999999999997952876263916814466566761581001196875498590829452264822
       (Real.log 1) + q702)) + q733
     have q822 := HeckeWeil.Money.payRight _ _ _ q821 _ (HeckeWeil.Money.payRight _ _ _ q794 _ q820)
     let q823 := q794 + (q781 + (HeckeWeil.Money.scale 5323776 (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 26618880 (Real.log
       (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 5323776 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + HeckeWeil.Money.scale 5323776 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 163262464 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     have q824 := HeckeWeil.Money.payScale 5323776 2 (q821 + q796) (q821 + q823) (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) q822
     have q825 := HeckeWeil.Money.payLeaf 235203172015752665945884528656838187758387199948799999999999999999999999999999999999999999999999997952876263916814466566761581001196875498590829452264822 5323776 (Real.log 1)
     have q826 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16304283884131974803368715526492023175411400700450816
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 235203172015752665945884528656838187758387199948800000000000000000000000000000000000000000000000000023520317201575266594588452865683818775838720223598592
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q702 _ q825)
     have q827 := HeckeWeil.Money.payLeft _ _ _ q733 _ (HeckeWeil.Money.payRight _ _ _ q763 _ q826)
     have q828 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q824 (HeckeWeil.Money.payLeft _ _ _ q823 _ q827)
     have q830 := HeckeWeil.Money.payRight _ _ _ q723 _ (@HeckeWeil.Money.payRight 5323776 _ q695 q732 _ (@HeckeWeil.Money.payRight 5323776 _ _ q694 _ (@HeckeWeil.Money.payLeaf 0 5323776 _)))
     let q831 := HeckeWeil.Money.scale 235203172015752665945884528656838187758387199948799999999999999999999999999999999999999999999999997952876263916814466566761581001196875498590829457588598 (Real.log 1) + q702
     let q832 := q763 + (HeckeWeil.Money.scale 16304283884131974803368715526492023175411400700450816
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 235203172015752665945884528656838187758387199948800000000000000000000000000000000000000000000000000023520317201575266594588452865683818775838720223598592
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q831)
     have q833 := HeckeWeil.Money.payLeft _ _ _ q823 _ (HeckeWeil.Money.payRight _ _ _ q832 _ q830)
     have q834 := HeckeWeil.Money.payLeaf 26618880 5323776 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))
     have q835 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5323776 (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0))) _ q834
     have q836 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 5323776 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + HeckeWeil.Money.scale 5323776 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 163262464 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _
       (HeckeWeil.Money.payRight _ _ _ q781 _ q835)
     let q837 := q732 + (q694 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)))
     let q838 := q723 + q837
     let q839 := q832 + q838
     have q840 := HeckeWeil.Money.payRight _ _ _ q839 _ (HeckeWeil.Money.payRight _ _ _ q794 _ q836)
     let q841 := q781 + (HeckeWeil.Money.scale 5323776 (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 31942656 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)))
     let q842 := q794 + (q841 + (HeckeWeil.Money.scale 5323776 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + HeckeWeil.Money.scale 5323776 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 163262464
       (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     let q843 := q839 + q842
     have q844 := HeckeWeil.Money.payScale 5323776 1 (q839 + q823) q843 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) q840
     have q845 := HeckeWeil.Money.payLeaf 5323776 5323776 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))
     have q846 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5323776 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0))) _ q845
     have q847 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 163262464 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q846
     have q848 := HeckeWeil.Money.payRight _ _ _ q794 _ (HeckeWeil.Money.payRight _ _ _ q841 _ q847)
     have q849 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q844 (HeckeWeil.Money.payRight _ _ _ q839 _ q848)
     have q851 := HeckeWeil.Money.payLeaf 235203172015752665945884528656838187758387199948800000000000000000000000000000000000000000000000000023520317201575266594588452865683818775838720223598592 111799296 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))
     have q852 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16304283884131974803368715526492023175411400700450816
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q851
     have q853 := HeckeWeil.Money.payRight _ _ _ q763 _ (HeckeWeil.Money.payLeft _ _ _ q831 _ q852)
     have q854 := HeckeWeil.Money.payLeft _ _ _ q842 _ (HeckeWeil.Money.payLeft _ _ _ q838 _ q853)
     have q855 := HeckeWeil.Money.payScale 5323776 21 q843 (q763 + (HeckeWeil.Money.scale 16304283884131974803368715526492023175411400700450816
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 235203172015752665945884528656838187758387199948800000000000000000000000000000000000000000000000000023520317201575266594588452865683818775838720335397888
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q831) + q838 + q842) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q854
     have q856 := HeckeWeil.Money.payLeaf 235203172015752665945884528656838187758387199948799999999999999999999999999999999999999999999999997952876263916814466566761581001196875498590829457588598 5323776 (Real.log 1)
     have q857 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16304283884131974803368715526492023175411400700450816
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 235203172015752665945884528656838187758387199948800000000000000000000000000000000000000000000000000023520317201575266594588452865683818775838720335397888
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q702 _ q856)
     have q858 := HeckeWeil.Money.payLeft _ _ _ q838 _ (HeckeWeil.Money.payRight _ _ _ q763 _ q857)
     have q859 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q855 (HeckeWeil.Money.payLeft _ _ _ q842 _ q858)
     have q862 := HeckeWeil.Money.payLeaf 15971328 15971328 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))
     have q863 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5323776 (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0))) _ q862
     have q864 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 5323776 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + HeckeWeil.Money.scale 5323776 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 163262464 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _
       (HeckeWeil.Money.payRight _ _ _ q781 _ q863)
     let q865 := q763 + (HeckeWeil.Money.scale 16304283884131974803368715526492023175411400700450816
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 235203172015752665945884528656838187758387199948800000000000000000000000000000000000000000000000000023520317201575266594588452865683818775838720335397888
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 235203172015752665945884528656838187758387199948799999999999999999999999999999999999999999999999997952876263916814466566761581001196875498590829462912374
       (Real.log 1) + q702)) + q838
     have q866 := HeckeWeil.Money.payRight _ _ _ q865 _ (HeckeWeil.Money.payRight _ _ _ q794 _ q864)
     have q867 := HeckeWeil.Money.payLeaf 163262464 159713280 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
     have q868 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q867
     have q869 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5323776 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + HeckeWeil.Money.scale 5323776 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))) _ q868
     have q870 := HeckeWeil.Money.payRight _ _ _ q794 _ (HeckeWeil.Money.payRight _ _ _ q782 _ q869)
     let q871 := q794 + (q782 + (HeckeWeil.Money.scale 5323776 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + HeckeWeil.Money.scale 5323776 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 322975744
       (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     have q872 := HeckeWeil.Money.payScale 15971328 10 (q865 + q796) (q865 + q871) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q865 _ q870)
     have q873 := HeckeWeil.Money.payLeaf 235203172015752665945884528656838187758387199948799999999999999999999999999999999999999999999999997952876263916814466566761581001196875498590829462912374 15971328 (Real.log 1)
     have q874 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16304283884131974803368715526492023175411400700450816
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 235203172015752665945884528656838187758387199948800000000000000000000000000000000000000000000000000023520317201575266594588452865683818775838720335397888
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q702 _ q873)
     have q875 := HeckeWeil.Money.payLeft _ _ _ q838 _ (HeckeWeil.Money.payRight _ _ _ q763 _ q874)
     have q876 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q872 (HeckeWeil.Money.payLeft _ _ _ q871 _ q875)
     have q878 := HeckeWeil.Money.payLeft _ _ _ q837 _ (@HeckeWeil.Money.payLeft 3549184 _ q698 q722 _ (@HeckeWeil.Money.payRight 3549184 _ _ q697 _ (@HeckeWeil.Money.payLeaf 0 3549184 _)))
     let q879 := HeckeWeil.Money.scale 235203172015752665945884528656838187758387199948799999999999999999999999999999999999999999999999997952876263916814466566761581001196875498590829478883702 (Real.log 1) + q702
     let q880 := q763 + (HeckeWeil.Money.scale 16304283884131974803368715526492023175411400700450816
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 235203172015752665945884528656838187758387199948800000000000000000000000000000000000000000000000000023520317201575266594588452865683818775838720335397888
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q879)
     have q881 := HeckeWeil.Money.payLeft _ _ _ q871 _ (HeckeWeil.Money.payRight _ _ _ q880 _ q878)
     have q882 := HeckeWeil.Money.payLeaf 322975744 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
     have q883 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q882
     have q884 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5323776 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + HeckeWeil.Money.scale 5323776 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))) _ q883
     have q885 := HeckeWeil.Money.payRight _ _ _ q794 _ (HeckeWeil.Money.payRight _ _ _ q782 _ q884)
     let q886 := q697 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q722
     let q887 := q886 + q837
     let q888 := q880 + q887
     let q889 := q782 + (HeckeWeil.Money.scale 5323776 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + HeckeWeil.Money.scale 5323776 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 326524928
       (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
     let q890 := q794 + q889
     let q891 := q888 + q890
     have q892 := HeckeWeil.Money.payScale 3549184 1 (q888 + q871) q891 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q888 _ q885)
     have q893 := HeckeWeil.Money.payLeaf 3549184 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
     have q894 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 326524928 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q893
     have q895 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5323776 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + HeckeWeil.Money.scale 5323776 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))) _ q894
     have q896 := HeckeWeil.Money.payRight _ _ _ q794 _ (HeckeWeil.Money.payRight _ _ _ q782 _ q895)
     have q897 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q892 (HeckeWeil.Money.payRight _ _ _ q888 _ q896)
     have q899 := HeckeWeil.Money.payLeaf 235203172015752665945884528656838187758387199948800000000000000000000000000000000000000000000000000023520317201575266594588452865683818775838720335397888 7098368 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))
     have q900 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16304283884131974803368715526492023175411400700450816
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q899
     have q901 := HeckeWeil.Money.payRight _ _ _ q763 _ (HeckeWeil.Money.payLeft _ _ _ q879 _ q900)
     have q902 := HeckeWeil.Money.payLeft _ _ _ q890 _ (HeckeWeil.Money.payLeft _ _ _ q887 _ q901)
     have q903 := HeckeWeil.Money.payScale 3549184 2 q891 (q763 + (HeckeWeil.Money.scale 16304283884131974803368715526492023175411400700450816
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 235203172015752665945884528656838187758387199948800000000000000000000000000000000000000000000000000023520317201575266594588452865683818775838720342496256
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q879) + q887 + q890) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q902
     have q904 := HeckeWeil.Money.payLeaf 235203172015752665945884528656838187758387199948799999999999999999999999999999999999999999999999997952876263916814466566761581001196875498590829478883702 3549184 (Real.log 1)
     have q905 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16304283884131974803368715526492023175411400700450816
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 235203172015752665945884528656838187758387199948800000000000000000000000000000000000000000000000000023520317201575266594588452865683818775838720342496256
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q702 _ q904)
     have q906 := HeckeWeil.Money.payLeft _ _ _ q887 _ (HeckeWeil.Money.payRight _ _ _ q763 _ q905)
     have q907 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q903 (HeckeWeil.Money.payLeft _ _ _ q890 _ q906)
     have q909 := HeckeWeil.Money.payLeft _ _ _ q744 _ (@HeckeWeil.Money.payRight 10647552 _ q709 q793 q40 (@HeckeWeil.Money.payRight 10647552 q208 _ q708 q40 (@HeckeWeil.Money.payLeaf 0 10647552 q40)))
     let q910 := q763 + (HeckeWeil.Money.scale 16304283884131974803368715526492023175411400700450816
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 235203172015752665945884528656838187758387199948800000000000000000000000000000000000000000000000000023520317201575266594588452865683818775838720342496256
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 235203172015752665945884528656838187758387199948799999999999999999999999999999999999999999999999997952876263916814466566761581001196875498590829482432886
       (Real.log 1) + q702))
     let q911 := q910 + q887
     have q912 := HeckeWeil.Money.payRight _ _ _ q911 _ (HeckeWeil.Money.payLeft _ _ _ q889 _ q909)
     let q913 := q708 + q208
     have q914 := HeckeWeil.Money.payScale 5323776 2 (q911 + (q793 + q913 + q744 + q889)) (q911 + q890) q40 q912
     have q915 := HeckeWeil.Money.payLeft _ _ _ q744 _ (@HeckeWeil.Money.payLeft 5323776 q793 _ q913 q16 (@HeckeWeil.Money.payLeft 5323776 q706 _ _ q16 (@HeckeWeil.Money.payLeaf 5323776 5323776 q16)))
     have q916 := HeckeWeil.Money.payRight _ _ _ q911 _ (HeckeWeil.Money.payLeft _ _ _ q889 _ q915)
     have q920 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0))) _ (HeckeWeil.Money.payLeaf 0 5323776 q648)
     have q921 := HeckeWeil.Money.payRight _ _ _ q886 _ (HeckeWeil.Money.payRight _ _ _ q732 _ q920)
     let q922 := HeckeWeil.Money.scale 10647552 q16 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 39999999999999999999999999999999999999999 0)) + q913 + q744 + q889
     have q923 := HeckeWeil.Money.payLeft _ _ _ q922 _ (HeckeWeil.Money.payRight _ _ _ q910 _ q921)
     have q924 := HeckeWeil.Money.payLeaf 0 5323776 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0))
     have q925 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q648) _ q924
     have q926 := HeckeWeil.Money.payRight _ _ _ q886 _ (HeckeWeil.Money.payRight _ _ _ q732 _ q925)
     have q927 := HeckeWeil.Money.payLeft _ _ _ q922 _ (HeckeWeil.Money.payRight _ _ _ q910 _ q926)
     have q928 := HeckeWeil.Money.payRight _ _ _ q366 _ (HeckeWeil.Money.payLeaf 0 5323776 q667)
     let q929 := HeckeWeil.Money.scale 0 q648 + HeckeWeil.Money.scale 5323776 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0))
     have q930 := HeckeWeil.Money.payRight _ _ _ q886 _ (HeckeWeil.Money.payLeft _ _ _ q929 _ q928)
     have q931 := HeckeWeil.Money.payLeft _ _ _ q922 _ (HeckeWeil.Money.payRight _ _ _ q910 _ q930)
     have q933 := HeckeWeil.Money.payLeft _ _ _ q744 _ (@HeckeWeil.Money.payLeft 5323776 q793 q707 q913 _ (@HeckeWeil.Money.payRight 5323776 _ _ q706 _ (@HeckeWeil.Money.payLeaf 0 5323776 _)))
     let q934 := q366 + HeckeWeil.Money.scale 5323776 q667 + q929
     let q935 := q910 + (q886 + q934)
     have q936 := HeckeWeil.Money.payRight _ _ _ q935 _ (HeckeWeil.Money.payLeft _ _ _ q889 _ q933)
     have q937 := HeckeWeil.Money.payLeft _ _ _ q744 _ (@HeckeWeil.Money.payRight 5323776 q913 _ q707 q38 (@HeckeWeil.Money.payLeft 5323776 q708 _ q208 q38 (@HeckeWeil.Money.payLeaf 5323776 5323776 q38)))
     have q938 := HeckeWeil.Money.payRight _ _ _ q935 _ (HeckeWeil.Money.payLeft _ _ _ q889 _ q937)
     let q940 := q707 + (HeckeWeil.Money.scale 10647552 q38 + q208)
     have q941 := HeckeWeil.Money.payLeaf 235203172015752665945884528656838187758387199948799999999999999999999999999999999999999999999999997920267696148550516960024149948212829147768028081531254 16304283884131974803368715526492023175411400700450816
       (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     have q942 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10647552 q669) _ q941
     have q943 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 16304283884131974803368715526492023175411400700450816 q51 + HeckeWeil.Money.scale 0 q52) _ q942
     have q944 := HeckeWeil.Money.payLeft _ _ _ q889 _ (HeckeWeil.Money.payRight _ _ _ q940 _ q943)
     have q945 := HeckeWeil.Money.payLeaf 0 16304283884131974803368715526492023175411400700450816 q52
     have q946 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16304283884131974803368715526492023175411400700450816 q51) _ q945
     have q947 := HeckeWeil.Money.payRight _ _ _
       (HeckeWeil.Money.scale 10647552 q669 + HeckeWeil.Money.scale 235203172015752665945884528656838187758387199948799999999999999999999999999999999999999999999999997936571980032682491763392865474704852323179428781982070 (Real.log
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q946
     have q948 := HeckeWeil.Money.payLeft _ _ _ q889 _ (HeckeWeil.Money.payRight _ _ _ q940 _ q947)
     have q949 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q935 _ q944) (HeckeWeil.Money.payRight _ _ _ q935 _ q948)
     let q950 := HeckeWeil.Money.scale 10647552 q669 + HeckeWeil.Money.scale 235203172015752665945884528656838187758387199948799999999999999999999999999999999999999999999999997920267696148550516960024149948212829147768028081531254 (Real.log
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     have q951 := HeckeWeil.Money.payLeaf 16304283884131974803368715526492023175411400700450816 16304283884131974803368715526492023175411400700450816 q51
     have q952 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q52) _ q951
     have q953 := HeckeWeil.Money.payRight _ _ _ q940 _ (HeckeWeil.Money.payRight _ _ _ q950 _ q952)
     have q954 := HeckeWeil.Money.payRight _ _ _ q935 _ (HeckeWeil.Money.payLeft _ _ _ q889 _ q953)
     have q956 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 0 3549184 q33)
     have q957 := HeckeWeil.Money.payLeft _ _ _ q934 _ (HeckeWeil.Money.payLeft _ _ _ q722 _ q956)
     let q958 := HeckeWeil.Money.scale 32608567768263949606737431052984046350822801400901632 q51
     let q959 := q940 + (q950 + (q958 + HeckeWeil.Money.scale 0 q52))
     let q960 := q959 + q889
     have q961 := HeckeWeil.Money.payLeft _ _ _ q960 _ (HeckeWeil.Money.payRight _ _ _ q910 _ q957)
     have q962 := HeckeWeil.Money.payLeaf 0 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
     have q963 := HeckeWeil.Money.payLeft _ _ _ q722 _ (HeckeWeil.Money.payRight _ _ _ q82 _ q962)
     have q964 := HeckeWeil.Money.payRight _ _ _ q910 _ (HeckeWeil.Money.payLeft _ _ _ q934 _ q963)
     have q965 := HeckeWeil.Money.payLeaf 16304283884131974803368715526492023175411400704000000 3549184 q30
     have q966 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 235203172015752665945884528656838187758387199948799999999999999999999999999999999999999999999999997952876263916814466566761581001196875498590829482432886
       (Real.log 1)) _ q965
     have q967 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16304283884131974803368715526492023175411400700450816
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 235203172015752665945884528656838187758387199948800000000000000000000000000000000000000000000000000023520317201575266594588452865683818775838720342496256
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q966
     let q968 := q82 + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
     let q969 := q968 + q722 + q934
     have q970 := HeckeWeil.Money.payLeft _ _ _ q969 _ (HeckeWeil.Money.payRight _ _ _ q763 _ q967)
     have q971 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q960 _ q964) (HeckeWeil.Money.payLeft _ _ _ q960 _ q970)
     let q974 := HeckeWeil.Money.scale 16304283884131974803368715526492023175411400707549184 q30
     let q975 := HeckeWeil.Money.scale 235203172015752665945884528656838187758387199948799999999999999999999999999999999999999999999999997952876263916814466566761581001196875498590829482432886 (Real.log 1) + q974
     let q976 := q763 + (HeckeWeil.Money.scale 16304283884131974803368715526492023175411400700450816
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 235203172015752665945884528656838187758387199948800000000000000000000000000000000000000000000000000023520317201575266594588452865683818775838720342496256
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q975)
     have q977 := HeckeWeil.Money.payRight _ _ _ q976 _ (@HeckeWeil.Money.payLeft 10647552 _ _ q934 q26 (@HeckeWeil.Money.payRight 10647552 _ q722 q968 q26 (@HeckeWeil.Money.payLeft 10647552 _ _ q721 q26
       (HeckeWeil.Money.payLeaf 10647552 10647552 q26))))
     let q978 := HeckeWeil.Money.scale 10647552 q26
     let q979 := q978 + q721
     let q980 := q976 + (q968 + q979 + q934) + q960
     have q981 := HeckeWeil.Money.payScale 3549184 3 q980 (q976 + q969 + q960) q26 (HeckeWeil.Money.payLeft _ _ _ q960 _ q977)
     have q982 := HeckeWeil.Money.payRight _ _ _ q976 _ (@HeckeWeil.Money.payLeft 3549184 _ _ q934 q33 (@HeckeWeil.Money.payLeft 3549184 q968 q698 q979 q33 (@HeckeWeil.Money.payLeft 3549184 q82 q697 _ q33
       (HeckeWeil.Money.payLeaf 0 3549184 q33))))
     let q983 := q698 + q979
     let q984 := q983 + q934
     let q985 := q976 + q984
     let q986 := q985 + q960
     have q987 := HeckeWeil.Money.payScale 3549184 1 q980 q986 q33 (HeckeWeil.Money.payLeft _ _ _ q960 _ q982)
     have q989 := HeckeWeil.Money.payLeaf 163262464 163262464 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
     have q990 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q989
     have q991 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5323776 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + HeckeWeil.Money.scale 5323776 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))) _ q990
     have q992 := HeckeWeil.Money.payRight _ _ _ q959 _ (HeckeWeil.Money.payRight _ _ _ q782 _ q991)
     let q993 := q959 + q783
     let q994 := q985 + q993
     have q995 := HeckeWeil.Money.payScale 39859 4096 q994 q986 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q985 _ q992)
     have q996 := HeckeWeil.Money.payLeaf 235203172015752665945884528656838187758387199948800000000000000000000000000000000000000000000000000023520317201575266594588452865683818775838720342496256 758197898 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))
     have q997 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16304283884131974803368715526492023175411400700450816
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q996
     have q998 := HeckeWeil.Money.payRight _ _ _ q763 _ (HeckeWeil.Money.payLeft _ _ _ q975 _ q997)
     have q999 := HeckeWeil.Money.payLeft _ _ _ q993 _ (HeckeWeil.Money.payLeft _ _ _ q984 _ q998)
     let q1000 := HeckeWeil.Money.scale 16304283884131974803368715526492023175411400700450816
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 235203172015752665945884528656838187758387199948800000000000000000000000000000000000000000000000000023520317201575266594588452865683818775838721100694154
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q975
     let q1001 := q763 + q1000 + q984
     have q1002 := HeckeWeil.Money.payScale 39859 19022 q994 (q1001 + q993) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q999
     have q1004 := HeckeWeil.Money.payLeft _ _ _ q760 _ (@HeckeWeil.Money.payRight 16304283884131974803368715526492023175411400700450816 _ _ q940 q52
       (@HeckeWeil.Money.payRight 16304283884131974803368715526492023175411400700450816 _ _ q950 q52 (@HeckeWeil.Money.payRight 16304283884131974803368715526492023175411400700450816 _ q712 q958 q52 q945)))
     have q1006 := HeckeWeil.Money.payLeft _ _ _ q984 _ (@HeckeWeil.Money.payLeft 479139840000 q763 _ q1000 q55 (@HeckeWeil.Money.payRight 479139840000 q747 _ _ q55 (@HeckeWeil.Money.payRight 479139840000 _ _ q310 q55
       (HeckeWeil.Money.payLeaf 0 479139840000 q55))))
     let q1007 := q958 + q712
     have q1008 := HeckeWeil.Money.payLeft _ _ _ (q940 + (q950 + q1007) + q714) _ q1006
     have q1011 := HeckeWeil.Money.payLeft _ _ _ q714 _ (@HeckeWeil.Money.payRight 5323776 _ _ q940 q669 (@HeckeWeil.Money.payLeft 5323776 _ q950 q1007 q669 (@HeckeWeil.Money.payLeft 5323776 q711 _ _ q669
       (HeckeWeil.Money.payLeaf 5323776 5323776 q669))))
     let q1012 := q310 + HeckeWeil.Money.scale 479139840000 q55
     let q1013 := HeckeWeil.Money.scale 16304283884131974803368715526492023175411400704000000 1 + q1012
     let q1014 := q1013 + q1000
     have q1015 := HeckeWeil.Money.payRight _ _ _ (q1014 + q984) _ q1011
     have q1016 := HeckeWeil.Money.payRight _ _ _ q1014 _ (@HeckeWeil.Money.payRight 5323776 q934 _ q983 q10 (@HeckeWeil.Money.payLeft 5323776 _ q693 q929 q10 (@HeckeWeil.Money.payLeft 5323776 q366 _ _ q10
       (HeckeWeil.Money.payLeaf 0 5323776 q10))))
     let q1017 := q711 + HeckeWeil.Money.scale 235203172015752665945884528656838187758387199948799999999999999999999999999999999999999999999999997920267696148550516960024149948212829147768028081531254 (Real.log (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))) + q1007
     let q1018 := q940 + q1017 + q714
     let q1020 := q693 + q929
     have q1021 := HeckeWeil.Money.payLeft _ _ _ q1020 _ (@HeckeWeil.Money.payRight 10647552 _ q979 q698 q25 (@HeckeWeil.Money.payRight 10647552 _ q721 q978 q25 (HeckeWeil.Money.payLeaf 10647552 10647552 q25)))
     have q1022 := HeckeWeil.Money.payLeft _ _ _ q1018 _ (HeckeWeil.Money.payRight _ _ _ q1014 _ q1021)
     have q1023 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10647552 q38) _ (HeckeWeil.Money.payLeaf 0 10647552 q40)
     have q1024 := HeckeWeil.Money.payLeft _ _ _ q1017 _ (HeckeWeil.Money.payRight _ _ _ q707 _ q1023)
     let q1025 := q698 + (q978 + HeckeWeil.Money.scale 10647552 q25)
     let q1026 := q1025 + q1020
     let q1027 := q1014 + q1026
     have q1028 := HeckeWeil.Money.payRight _ _ _ q1027 _ (HeckeWeil.Money.payLeft _ _ _ q714 _ q1024)
     have q1030 := HeckeWeil.Money.payLeft _ _ _ q1017 _ (@HeckeWeil.Money.payRight 5323776 q709 _ q707 q38 (@HeckeWeil.Money.payLeft 5323776 q708 _ _ q38 (@HeckeWeil.Money.payLeaf 5323776 5323776 q38)))
     have q1031 := HeckeWeil.Money.payRight _ _ _ q1027 _ (HeckeWeil.Money.payLeft _ _ _ q714 _ q1030)
     have q1032 := HeckeWeil.Money.payLeaf 235203172015752665945884528656838187758387199948800000000000000000000000000000000000000000000000000023520317201575266594588452865683818775838721100694154 5323776 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))
     have q1033 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16304283884131974803368715526492023175411400700450816
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1032
     have q1034 := HeckeWeil.Money.payRight _ _ _ q1013 _ (HeckeWeil.Money.payLeft _ _ _ q975 _ q1033)
     let q1035 := q710 + q1017 + q714
     have q1036 := HeckeWeil.Money.payLeft _ _ _ q1035 _ (HeckeWeil.Money.payLeft _ _ _ q1026 _ q1034)
     let q1037 := q1013 + (HeckeWeil.Money.scale 16304283884131974803368715526492023175411400700450816
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 235203172015752665945884528656838187758387199948800000000000000000000000000000000000000000000000000023520317201575266594588452865683818775838721106017930
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q975)
     have q1038 := HeckeWeil.Money.payScale 5323776 1 (q1027 + q1035) (q1037 + q1026 + q1035) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1036
     have q1039 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 5323776 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0))) _ (HeckeWeil.Money.payLeaf 0 5323776 q648)
     have q1040 := HeckeWeil.Money.payRight _ _ _ q1025 _ (HeckeWeil.Money.payRight _ _ _ q693 _ q1039)
     have q1041 := HeckeWeil.Money.payLeft _ _ _ q1035 _ (HeckeWeil.Money.payRight _ _ _ q1037 _ q1040)
     have q1043 := HeckeWeil.Money.payLeaf 0 235203172015752665945884528656838187758387199948799999999999999999999999999999999999999999999999997920267696148550516960024149948212829147768028081531254 (Real.log (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)))
     have q1044 := HeckeWeil.Money.payLeft _ _ _ q1007 _ (HeckeWeil.Money.payRight _ _ _ q711 _ q1043)
     have q1045 := HeckeWeil.Money.payLeft _ _ _ q714 _ (HeckeWeil.Money.payRight _ _ _ q710 _ q1044)
     let q1046 := q1025 + q696
     have q1047 := HeckeWeil.Money.payRight _ _ _ (q1037 + q1046) _ q1045
     have q1048 := HeckeWeil.Money.payLeaf 235203172015752665945884528656838187758387199948799999999999999999999999999999999999999999999999997952876263916814466566761581001196875498590829482432886 235203172015752665945884528656838187758387199948799999999999999999999999999999999999999999999999997920267696148550516960024149948212829147768028081531254
       (Real.log 1)
     have q1049 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16304283884131974803368715526492023175411400700450816
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 235203172015752665945884528656838187758387199948800000000000000000000000000000000000000000000000000023520317201575266594588452865683818775838721106017930
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q974 _ q1048)
     have q1050 := HeckeWeil.Money.payLeft _ _ _ q1046 _ (HeckeWeil.Money.payRight _ _ _ q1013 _ q1049)
     let q1051 := q711 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     have q1052 := HeckeWeil.Money.payLeft _ _ _ (q710 + (q1051 + q1007) + q714) _ q1050
     have q1055 := HeckeWeil.Money.payLeft _ _ _ q714 _ (@HeckeWeil.Money.payRight 16304283884131974803368715526492023175411400700450816 _ _ q710 q51
       (@HeckeWeil.Money.payRight 16304283884131974803368715526492023175411400700450816 q713 q1007 q1051 q51 (@HeckeWeil.Money.payLeft 16304283884131974803368715526492023175411400700450816 _ q958 q712 q51 q951)))
     have q1056 := HeckeWeil.Money.payRight _ _ _ (q1013 + (HeckeWeil.Money.scale 16304283884131974803368715526492023175411400700450816
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 235203172015752665945884528656838187758387199948800000000000000000000000000000000000000000000000000023520317201575266594588452865683818775838721106017930
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 470406344031505331891769057313676375516774399897599999999999999999999999999999999999999999999999995873143960065364983526785730949409704646358857563964140
       (Real.log 1) + q974)) + q1046) _ q1055
     have q1057 := HeckeWeil.Money.payLeaf 16304283884131974803368715526492023175411400707549184 16304283884131974803368715526492023175411400700450816 q30
     have q1058 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 470406344031505331891769057313676375516774399897599999999999999999999999999999999999999999999999995873143960065364983526785730949409704646358857563964140
       (Real.log 1)) _ q1057
     have q1059 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16304283884131974803368715526492023175411400700450816
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 235203172015752665945884528656838187758387199948800000000000000000000000000000000000000000000000000023520317201575266594588452865683818775838721106017930
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q1058
     have q1060 := HeckeWeil.Money.payLeft _ _ _ q1046 _ (HeckeWeil.Money.payRight _ _ _ q1013 _ q1059)
     let q1061 := q710 + (q1051 + q713) + q714
     have q1063 := HeckeWeil.Money.payLeaf 235203172015752665945884528656838187758387199948799999999999999999999999999999999999999999999999997936571980032682491763392865474704852323179428781982070 235203172015752665945884528656838187758387199948799999999999999999999999999999999999999999999999997936571980032682491763392865474704852323179428781982070
       (Real.log 1)
     have q1064 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 32608567768263949606737431052984046350822801408000000 q30) _ q1063
     have q1065 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16304283884131974803368715526492023175411400700450816
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 235203172015752665945884528656838187758387199948800000000000000000000000000000000000000000000000000023520317201575266594588452865683818775838721106017930
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q1064
     have q1066 := HeckeWeil.Money.payLeft _ _ _ q1046 _ (HeckeWeil.Money.payRight _ _ _ q1013 _ q1065)
     let q1067 := HeckeWeil.Money.scale 235203172015752665945884528656838187758387199948799999999999999999999999999999999999999999999999997936571980032682491763392865474704852323179428781982070
       (Real.log 1) + HeckeWeil.Money.scale 32608567768263949606737431052984046350822801408000000 q30
     have q1068 := HeckeWeil.Money.payLeaf 235203172015752665945884528656838187758387199948800000000000000000000000000000000000000000000000000023520317201575266594588452865683818775838721106017930 235203172015752665945884528656838187758387199948799999999999999999999999999999999999999999999999997936571980032682491763392865474704852323179428781982070
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q1069 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16304283884131974803368715526492023175411400700450816
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1068
     have q1070 := HeckeWeil.Money.payRight _ _ _ q1013 _ (HeckeWeil.Money.payLeft _ _ _ q1067 _ q1069)
     have q1071 := HeckeWeil.Money.payLeft _ _ _ q1061 _ (HeckeWeil.Money.payLeft _ _ _ q1046 _ q1070)
     let q1072 := q1013 + (HeckeWeil.Money.scale 16304283884131974803368715526492023175411400700450816
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 470406344031505331891769057313676375516774399897599999999999999999999999999999999999999999999999997960092297234257758357981318340388671099018149888000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1067) + q1046
     have q1073 := HeckeWeil.Money.payScale 235203172015752665945884528656838187758387199948799999999999999999999999999999999999999999999999997936571980032682491763392865474704852323179428781982070 1
       (q1013 + (HeckeWeil.Money.scale 16304283884131974803368715526492023175411400700450816
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 235203172015752665945884528656838187758387199948800000000000000000000000000000000000000000000000000023520317201575266594588452865683818775838721106017930
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1067) + q1046 + q1061) (q1072 + q1061) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1071
     have q1074 := HeckeWeil.Money.payRight _ _ _ q710 _
       (@HeckeWeil.Money.payLeft 235203172015752665945884528656838187758387199948799999999999999999999999999999999999999999999999997936571980032682491763392865474704852323179428781982070 q1051 _ q713 _
       (@HeckeWeil.Money.payRight 235203172015752665945884528656838187758387199948799999999999999999999999999999999999999999999999997936571980032682491763392865474704852323179428781982070 _ _ q711 _
       (@HeckeWeil.Money.payLeaf 0 235203172015752665945884528656838187758387199948799999999999999999999999999999999999999999999999997936571980032682491763392865474704852323179428781982070 _)))
     have q1075 := HeckeWeil.Money.payRight _ _ _ q1072 _ (HeckeWeil.Money.payLeft _ _ _ q714 _ q1074)
     have q1076 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     let q1079 := HeckeWeil.Money.scale 0 1 + q1012
     have q1080 := HeckeWeil.Money.payLeaf 16304283884131974803368715526492023175411400704000000 16304283884131974803368715526492023175411400704000000 q30
     have q1081 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 235203172015752665945884528656838187758387199948799999999999999999999999999999999999999999999999997936571980032682491763392865474704852323179428781982070
       (Real.log 1)) _ q1080
     have q1082 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16304283884131974803368715526492023175411400700450816
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 470406344031505331891769057313676375516774399897600000000000000000000000000000000000000000000000000047040634403150533189176905731367637551677440000000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q1081
     have q1083 := HeckeWeil.Money.payLeft _ _ _ q1046 _ (HeckeWeil.Money.payRight _ _ _ q1079 _ q1082)
     have q1084 := HeckeWeil.Money.payLeaf 0 16304283884131974803368715526492023175411400704000000 1
     have q1085 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 16304283884131974803368715526492023175411400700450816
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 470406344031505331891769057313676375516774399897600000000000000000000000000000000000000000000000000047040634403150533189176905731367637551677440000000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1067) _ (HeckeWeil.Money.payLeft _ _ _ q1012 _ q1084)
     have q1086 := HeckeWeil.Money.payLeft _ _ _ q715 _ (HeckeWeil.Money.payLeft _ _ _ q1046 _ q1085)
     have q1087 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q715 _ q1083) q1086
     have q1088 := HeckeWeil.Money.payLeaf 470406344031505331891769057313676375516774399897599999999999999999999999999999999999999999999999997960092297234257758357981318340388671099018149888000000 2086948337168892774831195587390978966452659290112000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q1089 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16304283884131974803368715526492023175411400700450816
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1088
     have q1090 := HeckeWeil.Money.payRight _ _ _ q1013 _ (HeckeWeil.Money.payLeft _ _ _ q1067 _ q1089)
     have q1091 := HeckeWeil.Money.payLeft _ _ _ q715 _ (HeckeWeil.Money.payLeft _ _ _ q1046 _ q1090)
     let q1092 := q1072 + q715
     have q1093 := HeckeWeil.Money.payScale 16304283884131974803368715526492023175411400704000000 128 q1092 (q1013 + (HeckeWeil.Money.scale 16304283884131974803368715526492023175411400700450816
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 470406344031505331891769057313676375516774399897600000000000000000000000000000000000000000000000000047040634403150533189176905731367637551677440000000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1067) + q1046 + q715) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1091
     have q1094 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1087 (HeckeWeil.Money.payNeg _ _ _ _ q1093)
     let q1095 := HeckeWeil.Money.scale 16304283884131974803368715526492023175411400700450816
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 470406344031505331891769057313676375516774399897600000000000000000000000000000000000000000000000000047040634403150533189176905731367637551677440000000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q703
     have q1096 := HeckeWeil.Money.payScale 47913984000000 340282366920938463463374607431768211456 (q1079 + q1095 + q1046 + q715) q1092 q657 q1094
     have q1097 := HeckeWeil.Money.payLeft _ _ _ q1046 _ (@HeckeWeil.Money.payLeft 47913984000000 q1079 _ q1095 q22 (@HeckeWeil.Money.payRight 47913984000000 q1012 q701 _ q22 (@HeckeWeil.Money.payLeft 47913984000000 q310 _ _ q22
       (HeckeWeil.Money.payLeaf 0 47913984000000 q22))))
     let q1099 := HeckeWeil.Money.scale 0 1 + q701
     have q1100 := HeckeWeil.Money.payLeaf 235203172015752665945884528656838187758387199948800000000000000000000000000000000000000000000000000023520317201575266594588452865683818775838720000000000 235203172015752665945884528656838187758387199948800000000000000000000000000000000000000000000000000023520317201575266594588452865683818775838720000000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q1101 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16304283884131974803368715526492023175411400700450816
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1100
     have q1102 := HeckeWeil.Money.payRight _ _ _ q1099 _ (HeckeWeil.Money.payLeft _ _ _ q703 _ q1101)
     have q1103 := HeckeWeil.Money.payLeft _ _ _ q715 _ (HeckeWeil.Money.payLeft _ _ _ q1046 _ q1102)
     let q1104 := q1099 + q704 + q1046 + q715
     have q1105 := HeckeWeil.Money.payScale 23520317201575266594588452865683818775838719994880000000000000000000000000000000000000000000000000002352031720157526659458845286568381877583872000000 10000 q1104 (q1099 + q1095 + q1046 + q715)
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1103
     have q1106 := HeckeWeil.Money.payLeft _ _ _ q1046 _
       (@HeckeWeil.Money.payLeft 163042838841319748033687155264920231754114007004508160000000000000000000000000000000000000000000000016304283884131974803368715526492023175411400704000000 q1099 _ q704 _
       (@HeckeWeil.Money.payLeft 163042838841319748033687155264920231754114007004508160000000000000000000000000000000000000000000000016304283884131974803368715526492023175411400704000000 _ _ q701 _
       (@HeckeWeil.Money.payLeaf 0 163042838841319748033687155264920231754114007004508160000000000000000000000000000000000000000000000016304283884131974803368715526492023175411400704000000 _)))
     have q1107 := HeckeWeil.Money.payScale 23520317201575266594588452865683818775838719994880000000000000000000000000000000000000000000000000002352031720157526659458845286568381877583872000000 6932 q1104 (q705 + q1046 + q715) 1
       (HeckeWeil.Money.payLeft _ _ _ q715 _ q1106)
     have q1113 := fun (q655 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) → q38 < q649 → q648 < q38 → 1 < HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
       (q656 : HeckeWeil.Money.scale 340282366920938463463374607431768211456 q657 ≤ q22) (q658 : q648 < q38) (q659 : q51 ≤ q30) (q660 : Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < Real.log 1) (q661 : q25 < q40)
       (q662 : HeckeWeil.Money.scale 3 q26 = HeckeWeil.Money.scale 1 q33) (q663 : q33 = Real.log (HeckeWeil.Money.NormLemma.qp 99 0) + q30) (q664 : q51 = Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q52) (q665 : q16 = Real.log
       (HeckeWeil.Money.NormLemma.qp 39999999999999999999999999999999999999999 0) + q38) (q666 : q648 = Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0) + q667) (q668 : q669 ≤ q10) (q670 : HeckeWeil.Money.scale 2 q40 = q16)
       (q671 : q497 ≤ q55) (q672 : Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q52) (q673 : HeckeWeil.Money.scale 4096 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q674 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q675 : Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
       (q676 : Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0) = HeckeWeil.Money.scale 10 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log 1) (q677 : Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0) = HeckeWeil.Money.scale 21 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q678 : Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0) = HeckeWeil.Money.scale 1
       (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) (q679 : Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0) = HeckeWeil.Money.scale 2 (Real.log
       (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + Real.log 1) (q680 : Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0) = HeckeWeil.Money.scale 42 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q681 : Real.log
       (HeckeWeil.Money.NormLemma.qp 39999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0))
       (q682 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q683 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
       (q684 : Real.log 1 = 0) (q685 : Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
       (q686 : HeckeWeil.Money.scale 1
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
       (q687 : q497 = q304) (q688 : q669 = HeckeWeil.Money.scale 90000 q55) (q689 : q667 = -q10) (q690 : q25 = -q26) (q691 : @LT.lt ℝ _ 0 1) => have q720 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q716) q719
       (@HeckeWeil.Money.flipEq q25 _ q690) :); have q729 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q725 (HeckeWeil.Money.payNeg _ _ _ _ q728) (HeckeWeil.Money.weakenEq _ _ q689) :); have q740 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q736 q739
       (HeckeWeil.Money.flipEq _ _ q688) :); have q755 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q749 q754 (HeckeWeil.Money.flipEq _ _ q687) :); have q756 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q720 q729)
       (HeckeWeil.Money.stepLL _ _ _ q740 q755) :); have q772 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q766 q771 (@HeckeWeil.Money.flipEq _ _ q686) :); have q777 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q770 q776
       (@HeckeWeil.Money.flipEq _ _ q685) :); have q785 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 16304283884131974803368715526492023175411400664958976 _) q784 (HeckeWeil.Money.flipEq _ _ q684) :);
       have q806 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q789 q805 (@HeckeWeil.Money.weakenEq _ _ q681) :); have q807 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q772 q777) (HeckeWeil.Money.stepLL _ _ _ q785 q806) :);
       have q817 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q788 _ q804) q816 (@HeckeWeil.Money.weakenEq _ _ q680) :); have q829 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (@HeckeWeil.Money.payRight 5323776 q796 q798 _ _ (HeckeWeil.Money.payRight _ _ _ q794 _ q792)) q828 (@HeckeWeil.Money.weakenEq _ _ q679) :); have q850 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q833 q849
       (@HeckeWeil.Money.weakenEq _ _ q678) :); have q860 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q839 _ q848) q859 (@HeckeWeil.Money.weakenEq _ _ q677) :); have q861 := (HeckeWeil.Money.stepLL _ _ _
       (HeckeWeil.Money.stepLL _ _ _ q817 q829) (HeckeWeil.Money.stepLL _ _ _ q850 q860) :); have q877 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q866 q876 (@HeckeWeil.Money.weakenEq _ _ q676) :);
       have q898 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q881 q897 (@HeckeWeil.Money.weakenEq _ _ q675) :); have q908 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q888 _ q896) q907
       (@HeckeWeil.Money.weakenEq _ _ q674) :); have q917 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q914 q916 (@HeckeWeil.Money.weakenEq _ q16 q670) :); have q918 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q877 q898)
       (HeckeWeil.Money.stepLL _ _ _ q908 q917) :); have q919 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q756 q807) (HeckeWeil.Money.stepLL _ _ _ q861 q918) :); have q932 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q923
       (HeckeWeil.Money.payPlus _ _ _ _ _ _ q927 q931) (@HeckeWeil.Money.weakenEq q648 _ q666) :); have q939 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 5323776 _ q922 _ q16 (HeckeWeil.Money.payLeft _ _ _ q889 _ q915))
       (HeckeWeil.Money.payPlus _ _ _ _ _ _ q936 q938) (@HeckeWeil.Money.weakenEq q16 _ q665) :); have q955 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q949 q954 (@HeckeWeil.Money.flipEq q51 _ q664) :);
       have q972 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q961 q971 (@HeckeWeil.Money.weakenEq q33 _ q663) :); have q973 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q932 q939) (HeckeWeil.Money.stepLL _ _ _ q955 q972) :);
       have q988 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q981 q987 (@HeckeWeil.Money.weakenEq _ _ q662) :); have q1003 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q995 q1002 q673 :); have q1005 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (@HeckeWeil.Money.payRight 16304283884131974803368715526492023175411400700450816 _ q993 q1001 _ (@HeckeWeil.Money.payRight 16304283884131974803368715526492023175411400700450816 q760 q783 q959 _ q775))
       (HeckeWeil.Money.payRight _ _ _ q1001 _ q1004) q672 :); have q1009 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 479139840000 _ _ q1001 q497
       (@HeckeWeil.Money.payRight 479139840000 q714 q760 _ q497 q753)) q1008 q671 :); have q1010 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q988 q1003) (HeckeWeil.Money.stepLL _ _ _ q1005 q1009) :);
       have q1019 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1015 (HeckeWeil.Money.payLeft _ _ _ q1018 _ q1016) q668 :); have q1029 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1022 q1028 q661 :);
       have q1053 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1047 q1052 q660 :); have q1062 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1056 (HeckeWeil.Money.payLeft _ _ _ q1061 _ q1060) q659 :);
       have q1098 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1096 (HeckeWeil.Money.payLeft _ _ _ q715 _ q1097) q656 :); have q1108 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1105 q1107 q682 :); have q1112 := (fun (q692 : q38 < q649) =>
       have q1042 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1031 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1038 q1041) q692 :); have q1054 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q1019 q1029)
       (HeckeWeil.Money.stepTT _ _ _ q1042 q1053) :); have q1077 := (HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
       (HeckeWeil.Money.Bridge.dyadic _ _ _ q1076 1) q691 (q655 q683 q692 q658) :); have q1078 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1061 _ q1066) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1073 q1075) q1077 :);
       have q1109 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q1062 q1078) (HeckeWeil.Money.stepLT _ _ _ q1098 q1108) :); have q1110 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q973 q1010)
       (HeckeWeil.Money.stepTT _ _ _ q1054 q1109) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q919 q1110) :) :); (HeckeWeil.Money.refuteLt _ _ q1112 :)
     let q1118 := HeckeWeil.Money.scale 3862 q648
     let q1119 := q1118 + HeckeWeil.Money.scale 3862 q38
     let q1120 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 13862 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1119
     have q1121 := HeckeWeil.Money.payScale 1 6931 q1120 (HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 13862 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1119) 1 (@HeckeWeil.Money.payLeft 6931 _ _ _ _
       (@HeckeWeil.Money.payLeft 6931 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 6931 _)))
     have q1122 := HeckeWeil.Money.payScale 1 10000 q1120 (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 23862 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1119) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
       (@HeckeWeil.Money.payLeft 10000 _ _ q1119 _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 13862 10000 _)))
     let q1124 := q1118 + HeckeWeil.Money.scale 0 q38
     have q1125 := HeckeWeil.Money.payScale 3862 1 (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 23862 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1124) (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 27724 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + q1124) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (@HeckeWeil.Money.payLeft 3862 _ _ _ _ (@HeckeWeil.Money.payRight 3862 _ _ _ _ (@HeckeWeil.Money.payLeaf 23862 3862 _)))
     have q1126 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1125 (@HeckeWeil.Money.payRight 3862 q1124 _ _ q648 (@HeckeWeil.Money.payLeft 3862 q1118 _ _ q648 (@HeckeWeil.Money.payLeaf 3862 3862 q648)))
     have q1128 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q38) _ (HeckeWeil.Money.payLeaf 3862 3862 q648)
     have q1129 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q1128
     have q1130 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (@HeckeWeil.Money.payRight 3862 _ _ q1118 q38 (@HeckeWeil.Money.payLeaf 0 3862 q38))
     have q1132 := HeckeWeil.Money.payScale 6931 2 q1120 (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1119) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
       (@HeckeWeil.Money.payLeft 13862 _ _ q1119 _ (@HeckeWeil.Money.payRight 13862 _ _ _ _ (@HeckeWeil.Money.payLeaf 13862 13862 _)))
     have q1136 := fun (q1114 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q1115 : q38 < q649) (q1116 : q648 < q38) =>
       have q1123 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1121 q1122 q1114 :); have q1127 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payRight 3862 _ q1119 _ q38 (@HeckeWeil.Money.payRight 3862 _ _ q1118 q38
       (@HeckeWeil.Money.payLeaf 0 3862 q38))) q1126 q1115 :); have q1131 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1129 q1130 q1116 :); have q1135 := (fun (q1117 : HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) =>
       have q1133 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1132 (@HeckeWeil.Money.payLeft 6931 _ _ q1119 _ (@HeckeWeil.Money.payLeft 6931 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 6931 _))) q1117 :); have q1134 := (HeckeWeil.Money.stepTT _ _ _
       (HeckeWeil.Money.stepTT _ _ _ q1123 q1127) (HeckeWeil.Money.stepTL _ _ _ q1131 q1133) :); (HeckeWeil.Money.crash _ q1134 :) :); (HeckeWeil.Money.refuteLe _ _ q1135 :)
     have q1140 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q13 + HeckeWeil.Money.scale 1 q14) _ (HeckeWeil.Money.payLeaf 0 1 q7)
     have q1141 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q14) _ (HeckeWeil.Money.payLeaf 0 1 q13)
     have q1142 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q7) _ q1141
     have q1148 := fun (q1137 : q14 = q14) (q1138 : 0 < q7) => have q1143 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1140 q1142) (@HeckeWeil.Money.payRight 1 _ _ _ q14 (@HeckeWeil.Money.payRight 1 _ _ _ q14
       (@HeckeWeil.Money.payLeaf 1 1 q14))) (HeckeWeil.Money.flipEq _ _ q1137) :); have q1147 := (fun (q1139 : q14 ≤ q13) => have q1144 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ _ q14
       (@HeckeWeil.Money.payRight 1 _ _ _ q14 (@HeckeWeil.Money.payLeaf 1 1 q14))) q1142 q1139 :); have q1145 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 0 _ _ _ _ q7 (@HeckeWeil.Money.payZero 1 _)
       (@HeckeWeil.Money.payLeft 1 _ _ _ q7 (HeckeWeil.Money.payLeaf 0 1 q7)) q1138) q1144 :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q1143 q1145) :) :); (HeckeWeil.Money.refuteLe _ _ q1147 :)
     have q1149 := HeckeWeil.Money.protectCut _ q1148 (HeckeWeil.Money.NormLemma.rr q14) (HeckeWeil.Money.DB.mulPP _ _ q396 q245)
     have q1150 := HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right q13) _ _ _ (HeckeWeil.Money.Bridge.right q14) (HeckeWeil.Money.DB.Same.pos q220 q246) q1149
     have q1159 := fun (q1151 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q1152 : HeckeWeil.Money.scale 10000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q1154 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3068 6931 _ _ _ (@HeckeWeil.Money.payLeft 21264308 _ _ _ _
       (@HeckeWeil.Money.payLeaf 10000 21264308 _))) (@HeckeWeil.Money.payScale 3068 10000 _ _ _ (@HeckeWeil.Money.payRight 30680000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30690000 30680000 _))) q1151 :);
       have q1155 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3069 10000 _ _ _ (@HeckeWeil.Money.payRight 30690000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30680000 30690000 _))) (@HeckeWeil.Money.payScale 3069 6932 _ _ _
       (@HeckeWeil.Money.payLeft 21274308 _ _ _ _ (@HeckeWeil.Money.payLeaf 10000 21274308 _))) q1152 :); have q1158 := (fun (q1153 : 1 ≤ Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) => have q1156 := (HeckeWeil.Money.stepTL _ _ _ q1155
       (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payLeft 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 21274308 10000 _)) (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30680000 10000 _)) q1153) :);
       (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q1154 q1156) :) :); (HeckeWeil.Money.refuteLe _ _ q1158 :)
     have q1160 := HeckeWeil.Money.protectCut _ q1159 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
     have q1161 := HeckeWeil.Money.Bridge.cmpLt _ _ _ q1076 _ _ _ (HeckeWeil.Money.Bridge.right 1) q273 q1160
     have q1162 := HeckeWeil.Money.DB.rpQ _ 0 2 (HeckeWeil.Money.relax _ _ q330)
     have q1163 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.Same.pos q220 q246)
     have q1164 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.DB.evenPos _ 90000 q236) q244
     have q1165 := HeckeWeil.Money.LogConst.powBound 24 1 4096 19022 rfl
     have q1166 := HeckeWeil.Money.LogConst.splitLog 95367431640624 24 10 0 rfl
     have q1167 := HeckeWeil.Money.LogConst.splitLog 2097151 1 21 0 rfl
     have q1168 := HeckeWeil.Money.LogConst.splitLog 199999999999999999999 95367431640624 1 2097151 rfl
     have q1169 := HeckeWeil.Money.LogConst.splitLog 9094947017729282379150390624 95367431640624 2 0 rfl
     have q1170 := HeckeWeil.Money.LogConst.splitLog 4398046511103 1 42 0 rfl
     have q1171 := HeckeWeil.Money.LogConst.splitLog 39999999999999999999999999999999999999999 9094947017729282379150390624 1 4398046511103 rfl
     have q1172 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
     have q1177 := HeckeWeil.Money.payLeaf 2680001200000 2080000600000 (Real.log 1)
     have q1178 := HeckeWeil.Money.payLeft _ _ _ q34 _ (HeckeWeil.Money.payLeft _ _ _ q31 _ q1177)
     have q1179 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 144185641592000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022245149198105732 1 + (HeckeWeil.Money.scale 2080000600000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 208000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032096441059010000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q1178
     let q1180 := q483 + q19
     have q1181 := HeckeWeil.Money.payLeft _ _ _ q627 _ (HeckeWeil.Money.payLeft _ _ _ q1180 _ q1179)
     have q1182 := HeckeWeil.Money.payLeaf 208000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032096441059010000 4160001200000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q1183 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2080000600000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1182
     have q1184 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 144185641592000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022245149198105732 1) _ q1183
     have q1185 := HeckeWeil.Money.payLeft _ _ _ q1180 _ (HeckeWeil.Money.payLeft _ _ _ q35 _ q1184)
     let q1186 := q36 + q1180
     have q1187 := HeckeWeil.Money.payScale 2080000600000 2
       (HeckeWeil.Money.scale 144185641592000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022245149198105732 1 + (HeckeWeil.Money.scale 2080000600000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 208000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032096441059010000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q35 + q1180 + q627) (q1186 + q627) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q627 _ q1185)
     have q1188 := HeckeWeil.Money.payRight _ _ _ q1186 _ (@HeckeWeil.Money.payLeft 2080000600000 _ _ q59 _ (@HeckeWeil.Money.payRight 2080000600000 q601 q54 q46 _ (@HeckeWeil.Money.payLeft 2080000600000 q259 _ q53 _
       (HeckeWeil.Money.payRight _ _ _ q48 _ q252))))
     have q1194 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 30715692 2500 1)
     have q1198 := fun (q1189 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q1190 : HeckeWeil.Money.scale 10000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q1192 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _ (@HeckeWeil.Money.payLeft 30718192 _ _ _ _
       (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) q1189 :);
       have q1193 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4431 10000 _ _ _ (@HeckeWeil.Money.payRight 44310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@HeckeWeil.Money.payScale 4431 6932 _ _ _
       (@HeckeWeil.Money.payLeft 30715692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 30715692 _))) q1190 :); have q1197 := (fun (q1191 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) =>
       have q1195 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 2500 4 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 10000 _))) q1194 q1191 :);
       have q1196 := (HeckeWeil.Money.stepTT _ _ _ q1192 (HeckeWeil.Money.stepTT _ _ _ q1193 q1195) :); (HeckeWeil.Money.crash _ q1196 :) :); (HeckeWeil.Money.refuteLt _ _ q1197 :)
     have q1199 := HeckeWeil.Money.protectCut _ q1198 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
     have q1200 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q1076 2) HeckeWeil.Money.DB.onePos q1199
     have q1201 := HeckeWeil.Money.payLe _ _ _ _ _ _ q1181 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1187 q1188) q1200
     have q1205 := fun (q5 : ¬q6 ≤ seedErrV u) => have q467 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q466 q5) :); have q468 := (HeckeWeil.Money.DB.logPosLt _ _ (@HeckeWeil.Money.DB.Same.pos q24 _
       (@HeckeWeil.Money.DB.invSame q24) (@HeckeWeil.Money.DB.rpPos q23 _ q330)) q467 :); have q469 := (HeckeWeil.Money.stepLT _ _ _ q430 (HeckeWeil.Money.payLt _ _ _ _ _ _ q434 q438 q468) :); have q551 := (HeckeWeil.Money.stepTL _ _ _ q469
       (HeckeWeil.Money.stepLL _ _ _ q478 q550) :); have q1173 := (HeckeWeil.Money.protectCut _ q1113 (HeckeWeil.Money.protectCut _ q1136) (@HeckeWeil.Money.Bridge.tangent _ q22 q30 (HeckeWeil.Money.Bridge.right q22) 128
       (HeckeWeil.Money.protectCut _ q495 q330)) q1150 q616 q1161 q468 q1162 (HeckeWeil.Money.DB.mulLogP _ _ q330) q282 q248 q1163 q1164 q223 q533 (@HeckeWeil.Money.DB.logPosLe _ q49 (@Real.exp_pos _) q280) q1165
       (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl) (HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl) q1166 q1167 q1168 q1169 q1170 q1171 HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one (@Real.log_exp _) q1172
       (HeckeWeil.Money.DB.powLog q21 100) (HeckeWeil.Money.DB.powLog (P u) 90000) (Real.log_inv q2) (Real.log_inv q24) HeckeWeil.Money.DB.onePos :); have q1174 := (HeckeWeil.Money.protectCut _ q646 (HeckeWeil.Money.NormLemma.rr q14)
       (HeckeWeil.Money.protectCut _ q654 q1173 q247) :); have q1175 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q14) _ q636 _ (@HeckeWeil.Money.Bridge.dyadic _ q7 q8
       (@HeckeWeil.Money.Bridge.right q7) 1) q247 q1174 :); have q1176 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q622 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q629 q631) q1175 :); have q1202 := (HeckeWeil.Money.stepTL _ _ _
       (HeckeWeil.Money.stepTL _ _ _ q598 q617) (HeckeWeil.Money.stepLL _ _ _ q1176 q1201) :); have q1203 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q364 q426) (HeckeWeil.Money.stepTT _ _ _ q551 q1202) :);
       (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q285 q1203) :)
     exact Eq.mpr (_root_.id q4) (Classical.byContradiction q1205))

end Canvas
end OAI.NumberTheory.ShaFiniteness.Arch
