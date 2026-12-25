-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.Activation.Primer
public import OAI.NumberTheory.ShaAV.SF.Activation.Depth
public import OAI.NumberTheory.ShaFiniteness.FS.Mask
import OAI.NumberTheory.ShaFiniteness.Fee.ProbeBite
public import OAI.NumberTheory.ShaAV.SF.Activation.Operator

/- Modified from ShaFiniteness.Activation.Compile; see also credits in ShaFiniteness. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Activation.SceneV

open OAI.NumberTheory.RankCircuits EC Jets ParamV Stage OAI.NumberTheory.HeckeWeil.AR

variable [TapeTheory] [FlagTheory.{1}]
variable {u : ParamV} {d : ActDataV u} (c : SceneV d)
variable (w : WorkshopV d (scale c.q)) (N : ℕ) [NeZero N]

def work (Z : c.Flag) := cadd Z (c.depth N)
def ramp := cadd (c.depth N) (c.offset w N)
def load (Z : c.Flag) := cadd (c.work N Z) (c.offset w N)
def printFlag (T : d.script.Bop) (Z : c.Flag) := unwarp (c.P.act T) (c.work N Z)

variable {c w} in
lemma Operator.unwarp_load {T : d.script.Bop} (h : c.Operator w T) (Z : c.Flag) :
    unwarp (c.P.act T) (c.load w N Z) = cadd (c.printFlag N T Z) (c.offset w N) := by
  rw [load, unwarp_cadd, h.unwarp_offset N]; rfl

abbrev Masked (x : c.Flag) := SimpleOn (c.S.masks c.slot) x

variable {c} in
lemma Masked.stock {x : c.Flag} (h : c.Masked x) : SimpleOn c.critical.stock x :=
  ⟨h.1, fun t => (FS.Mask.good (h.mem t)).can _⟩

lemma masked_offset : c.Masked (c.offset w N) := by
  refine ⟨c.simple_offset .., fun t => ?_⟩
  rw [cut_offset]
  exact FS.Mask.range (d.script.rat_lift (Op.rat_blocks ..))

lemma masked_depth : c.Masked (c.depth N) := by
  refine ⟨c.simple_depth .., fun t => ?_⟩
  rw [cut_depth]
  exact c.S.mask_suffix _ _

variable {c} in
lemma Masked.sum {x y : c.Flag} (hx : c.Masked x) (hy : c.Masked y) :
    c.Masked (cadd x y) :=
  hx.cadd hy (c.S.basis_masks _).toIsSublattice

variable {c} in
lemma Masked.push_act {x : c.Flag} (hx : c.Masked x) {T : d.script.Bop} (r : T.Rat) :
    c.Masked (warp (c.P.act T) x) :=
  hx.warp fun _ h => FS.Mask.map h r

lemma masked_ramp : c.Masked (c.ramp w N) :=
  (c.masked_depth N).sum (c.masked_offset w N)

lemma cap_ramp : InCap (-r0) (1/u.L) (c.ramp w N) := by
  simpa [ramp] using cap_cadd (c.cap_depth N) (c.cap_offset w N)

lemma fits_depth : (c.racks w N).Fits (c.depth N) :=
  c.fits_racks w N (c.fresh_depth N w)

lemma uncolored_suffix [PriceTheory] (I) (t) :
    c.Uncolored I c.l.mark.bits (c.S.suffix c.slot t) := by
  refine Uncolored.factor (fun g _ =>
    c.S.act_suffix _ _ (d.script.rat_lift (Op.rat_gate g))) (Fee.keep c.S.menu c.slot.val t)
    (fun Z => ?_)
  rw [inf_comm]
  exact c.S.len_suffix_inf _ _ _ ((c.S.good Z).resizes_view _)

lemma uncolored_depth [PriceTheory] (I) (t) : c.Uncolored I c.l.mark.bits (cut (c.depth N) t) := by
  rw [cut_depth]
  exact c.uncolored_suffix _ _

namespace Primer

variable {c w N} [PriceTheory] {J : ArchKitV d.arena} {Y Z : c.Flag}
variable (h : c.Primer w J N Y Z)
include h

lemma masked : c.Masked Z := ⟨h.simple,h.mask⟩

lemma masked_work : c.Masked (c.work N Z) := h.masked.sum (c.masked_depth _)

lemma masked_load : c.Masked (c.load w N Z) := h.masked_work.sum (c.masked_offset ..)

lemma masked_print {T : d.script.Bop} (r : T.Rat) : c.Masked (c.printFlag N T Z) :=
  h.masked_work.unwarp fun _ hx => FS.Mask.comap hx r

lemma cap_work : InCap (-(2*C0)) (2*C0) (c.work N Z) := by
  have hh := cap_cadd h.cap (c.cap_depth N)
  exact ⟨(anchor_mono (by norm_num [C0])).trans hh.1, hh.2.trans (anchor_mono (by (set_option backward.isDefEq.respectTransparency false in
                                                                                   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                   let q3 := Real.log (Nat.cast (Param.r u.base))
                                                                                   let q4 := HeckeWeil.Money.NormLemma.qp 99 0 * q3
                                                                                   let q5 := q4⁻¹
                                                                                   let q6 := Real.log q5
                                                                                   have q7 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _
                                                                                     (HeckeWeil.Money.payLeaf 0 40960000 q6)
                                                                                   let q8 := Real.log q3
                                                                                   let q9 := HeckeWeil.Money.scale 40960000 q8
                                                                                   let q10 := Real.log q4
                                                                                   let q11 := HeckeWeil.Money.scale 40960000 q10
                                                                                   let q12 := q9 + q11
                                                                                   have q13 := HeckeWeil.Money.payRight _ _ _
                                                                                     (HeckeWeil.Money.scale 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013988551271492 1 + HeckeWeil.Money.scale 40960000
                                                                                     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020182710200000
                                                                                     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (Real.log 1))) _ (HeckeWeil.Money.payRight _ _ _ q12 _ q7)
                                                                                   let q14 : ℝ := Nat.cast u.base.t
                                                                                   let q15 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q14
                                                                                   let q16 := Real.log q15
                                                                                   let q17 := HeckeWeil.Money.scale 40960000 q16
                                                                                   let q18 := HeckeWeil.Money.scale 40960000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q17
                                                                                   let q19 := Real.log q14
                                                                                   let q20 := HeckeWeil.Money.scale 40960000 q19 + HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
                                                                                     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                                                   let q21 := q18 + q20 + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)) + HeckeWeil.Money.scale 40960000
                                                                                     (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + (HeckeWeil.Money.scale 450560000 (Real.log
                                                                                     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                                                                   let q22 := HeckeWeil.Money.scale 0 q6
                                                                                   let q23 := HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q22
                                                                                   have q24 := HeckeWeil.Money.payLeft _ _ _ q23 _ (@HeckeWeil.Money.payRight 40960000 _ q11 q9 q10 (@HeckeWeil.Money.payLeaf 0 40960000 q10))
                                                                                   have q25 := HeckeWeil.Money.payRight _ _ _
                                                                                     (HeckeWeil.Money.scale 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013988551271492 1 + HeckeWeil.Money.scale 40960000
                                                                                     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020182710200000
                                                                                     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (Real.log 1))) _ q24
                                                                                   have q26 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q21 _ q25)
                                                                                   have q27 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q21 _ q13) q26 (@HeckeWeil.Money.weakenEq q6 _ (@Real.log_inv q4))
                                                                                   have q28 := HeckeWeil.Money.payLeaf 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013988551271492 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                                                                                   have q29 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000
                                                                                     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q28
                                                                                   have q30 := HeckeWeil.Money.payLeft _ _ _
                                                                                     (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020182710200000 (Real.log
                                                                                     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (Real.log 1)) _ q29
                                                                                   let q31 := HeckeWeil.Money.scale 0 q10
                                                                                   let q32 := q9 + q31
                                                                                   let q33 := q32 + q23
                                                                                   have q34 := HeckeWeil.Money.payLeft _ _ _ q21 _ (HeckeWeil.Money.payLeft _ _ _ q33 _ q30)
                                                                                   let q35 := HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013988551271492 1 + HeckeWeil.Money.scale 40960000
                                                                                     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020182710200000
                                                                                     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (Real.log 1)) + q33
                                                                                   let q36 := q35 + q21
                                                                                   have q37 := HeckeWeil.Money.payScale 40960000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q36
                                                                                     (HeckeWeil.Money.scale 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013988551271492 1 + HeckeWeil.Money.scale 40960000
                                                                                     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020182710200000
                                                                                     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (Real.log 1)) + q33 + q21) 1 q34
                                                                                   have q38 := HeckeWeil.Money.payLeaf 40960000 40960000
                                                                                     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                                                   have q39 := HeckeWeil.Money.payRight _ _ _
                                                                                     (HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013988551271492 1) _ q38
                                                                                   have q40 := HeckeWeil.Money.payLeft _ _ _
                                                                                     (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020182710200000 (Real.log
                                                                                     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (Real.log 1)) _ q39
                                                                                   have q41 := HeckeWeil.Money.payLeft _ _ _ q21 _ (HeckeWeil.Money.payLeft _ _ _ q33 _ q40)
                                                                                   have q42 := HeckeWeil.Money.payScale 40960000 1 q36
                                                                                     (HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013988551271492 1 + HeckeWeil.Money.scale 81920000
                                                                                     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020182710200000
                                                                                     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (Real.log 1)) + q33 + q21)
                                                                                     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q41
                                                                                   have q43 := HeckeWeil.Money.payLe _ _ _ _ _ _ q37 q42 (@HeckeWeil.Money.flipEq _ _
                                                                                     (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
                                                                                   have q44 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log
                                                                                     (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                                                     (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + (HeckeWeil.Money.scale 450560000 (Real.log
                                                                                     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _
                                                                                     (@HeckeWeil.Money.payRight 40960000 q20 _ q18 _ (@HeckeWeil.Money.payRight 40960000 _ _ _ _ (@HeckeWeil.Money.payLeaf 40960000 40960000 _)))
                                                                                   have q45 := HeckeWeil.Money.payLe _ _ _ _ _ _ q41 (HeckeWeil.Money.payRight _ _ _ q35 _ q44) (@HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
                                                                                   have q46 := HeckeWeil.Money.payLeaf 122880000 122880000 (Real.log 1)
                                                                                   have q47 := HeckeWeil.Money.payRight _ _ _
                                                                                     (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020182710200000 (Real.log
                                                                                     (HeckeWeil.Money.NormLemma.qp 1 0))) _ q46
                                                                                   have q48 := HeckeWeil.Money.payRight _ _ _
                                                                                     (HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013988551271492 1 + HeckeWeil.Money.scale 40960000
                                                                                     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q47
                                                                                   let q49 := q18 + (HeckeWeil.Money.scale 40960000 q19 + HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
                                                                                     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
                                                                                   have q50 := HeckeWeil.Money.payLeft _ _ _ (q49 + (HeckeWeil.Money.scale 40960000 (Real.log
                                                                                     (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                                                     (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + (HeckeWeil.Money.scale 450560000 (Real.log
                                                                                     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _
                                                                                     (HeckeWeil.Money.payLeft _ _ _ q33 _ q48)
                                                                                   have q51 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 122880000 _) q50 (HeckeWeil.Money.flipEq _ _ Real.log_one)
                                                                                   have q52 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q27 q43) (HeckeWeil.Money.stepLL _ _ _ q45 q51)
                                                                                   have q53 := HeckeWeil.Money.payLeaf 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020181850040000 860160000
                                                                                     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                   have q54 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 245760000 (Real.log 1)) _ q53
                                                                                   have q55 := HeckeWeil.Money.payRight _ _ _
                                                                                     (HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013988551271492 1 + HeckeWeil.Money.scale 40960000
                                                                                     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q54
                                                                                   let q56 := q49 + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)) + HeckeWeil.Money.scale 0 (Real.log
                                                                                     (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + (HeckeWeil.Money.scale 450560000 (Real.log
                                                                                     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                                                                   have q57 := HeckeWeil.Money.payLeft _ _ _ q56 _ (HeckeWeil.Money.payLeft _ _ _ q33 _ q55)
                                                                                   let q58 := HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013988551271492 1 + HeckeWeil.Money.scale 40960000
                                                                                     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020181850040000
                                                                                     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 245760000 (Real.log 1)) + q33
                                                                                   let q59 := HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013988551271492 1 + HeckeWeil.Money.scale 40960000
                                                                                     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020182710200000
                                                                                     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 245760000 (Real.log 1)) + q33
                                                                                   have q60 := HeckeWeil.Money.payScale 40960000 21 (q58 + q56) (q59 + q56) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q57
                                                                                   have q61 := HeckeWeil.Money.payLeaf 0 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))
                                                                                   have q62 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0))) _ q61
                                                                                   have q63 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 450560000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000
                                                                                     (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q62
                                                                                   have q64 := HeckeWeil.Money.payRight _ _ _ q59 _ (HeckeWeil.Money.payRight _ _ _ q49 _ q63)
                                                                                   have q65 := HeckeWeil.Money.payLeaf 40960000 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0))
                                                                                   have q66 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) _ q65
                                                                                   have q67 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 450560000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000
                                                                                     (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q66
                                                                                   have q68 := HeckeWeil.Money.payRight _ _ _ q58 _ (HeckeWeil.Money.payRight _ _ _ q49 _ q67)
                                                                                   have q69 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q60 q64) q68 (@HeckeWeil.Money.flipEq _ _
                                                                                     (@HeckeWeil.Money.LogConst.splitLog 199999999999999999999 1 21 95367431640624 rfl))
                                                                                   have q70 := HeckeWeil.Money.payLeaf 40960000 409600000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                                                   have q71 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q70
                                                                                   have q72 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log
                                                                                     (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) _ q71
                                                                                   let q73 := HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013988551271492 1 + HeckeWeil.Money.scale 40960000
                                                                                     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020181850040000
                                                                                     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 204800000 (Real.log 1)) + q33
                                                                                   have q74 := HeckeWeil.Money.payRight _ _ _ q73 _ (HeckeWeil.Money.payRight _ _ _ q49 _ q72)
                                                                                   let q75 := q49 + (HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)) + HeckeWeil.Money.scale 0 (Real.log
                                                                                     (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + (HeckeWeil.Money.scale 450560000 (Real.log
                                                                                     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                                                                   have q76 := HeckeWeil.Money.payScale 40960000 10 (q73 + (q49 + (HeckeWeil.Money.scale 81920000 (Real.log
                                                                                     (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)) + HeckeWeil.Money.scale 0 (Real.log
                                                                                     (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + (HeckeWeil.Money.scale 40960000 (Real.log
                                                                                     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) (q73 + q75) (Real.log
                                                                                     (HeckeWeil.Money.NormLemma.qp 24 0)) q74
                                                                                   have q77 := HeckeWeil.Money.payLeaf 204800000 40960000 (Real.log 1)
                                                                                   have q78 := HeckeWeil.Money.payRight _ _ _
                                                                                     (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020181850040000 (Real.log
                                                                                     (HeckeWeil.Money.NormLemma.qp 1 0))) _ q77
                                                                                   have q79 := HeckeWeil.Money.payRight _ _ _
                                                                                     (HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013988551271492 1 + HeckeWeil.Money.scale 40960000
                                                                                     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q78
                                                                                   have q80 := HeckeWeil.Money.payLeft _ _ _ q75 _ (HeckeWeil.Money.payLeft _ _ _ q33 _ q79)
                                                                                   have q81 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0))) _ q61
                                                                                   have q82 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000
                                                                                     (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q81
                                                                                   have q83 := HeckeWeil.Money.payRight _ _ _ q73 _ (HeckeWeil.Money.payRight _ _ _ q49 _ q82)
                                                                                   have q84 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q76 q80) q83 (@HeckeWeil.Money.flipEq _ _
                                                                                     (@HeckeWeil.Money.LogConst.splitLog 95367431640624 24 10 0 rfl))
                                                                                   have q85 := HeckeWeil.Money.payLeaf 0 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                                                   have q86 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q85
                                                                                   have q87 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log
                                                                                     (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) _ q86
                                                                                   have q88 := HeckeWeil.Money.payRight _ _ _ q73 _ (HeckeWeil.Money.payRight _ _ _ q49 _ q87)
                                                                                   let q89 := q49 + (HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                                                     (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0
                                                                                     (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                                                                   have q90 := HeckeWeil.Money.payScale 40960000 1 (q73 + q89) (q73 + (q49 + (HeckeWeil.Money.scale 81920000 (Real.log
                                                                                     (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                                                     (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0
                                                                                     (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) q88
                                                                                   have q91 := HeckeWeil.Money.payLeaf 0 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                                                                   have q92 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q91
                                                                                   have q93 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log
                                                                                     (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) _ q92
                                                                                   have q94 := HeckeWeil.Money.payRight _ _ _ q73 _ (HeckeWeil.Money.payRight _ _ _ q49 _ q93)
                                                                                   have q95 := HeckeWeil.Money.payRight _ _ _
                                                                                     (HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013988551271492 1 + HeckeWeil.Money.scale 40960000
                                                                                     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020181850040000
                                                                                     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 204800000 (Real.log 1))) _ (@HeckeWeil.Money.payRight 40960000 q23 _ q32 _
                                                                                     (@HeckeWeil.Money.payLeft 40960000 _ _ q22 _ (@HeckeWeil.Money.payLeaf 40960000 40960000 _)))
                                                                                   have q96 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q90 q94) (HeckeWeil.Money.payLeft _ _ _ q89 _ q95)
                                                                                     (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl))
                                                                                   have q97 := HeckeWeil.Money.payLeaf 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020181768120000 81920000
                                                                                     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                   have q98 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 163840000 (Real.log 1)) _ q97
                                                                                   have q99 := HeckeWeil.Money.payRight _ _ _
                                                                                     (HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013988551271492 1 + HeckeWeil.Money.scale 40960000
                                                                                     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q98
                                                                                   let q100 := HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q22
                                                                                   let q101 := q32 + q100
                                                                                   have q102 := HeckeWeil.Money.payLeft _ _ _ q89 _ (HeckeWeil.Money.payLeft _ _ _ q101 _ q99)
                                                                                   let q103 := HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013988551271492 1 + HeckeWeil.Money.scale 40960000
                                                                                     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020181768120000
                                                                                     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 163840000 (Real.log 1)) + q101
                                                                                   have q104 := HeckeWeil.Money.payScale 40960000 2 (q103 + q89)
                                                                                     (HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013988551271492 1 + HeckeWeil.Money.scale 40960000
                                                                                     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020181850040000
                                                                                     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 163840000 (Real.log 1)) + q101 + q89) (Real.log
                                                                                     (HeckeWeil.Money.NormLemma.qp 1 0)) q102
                                                                                   have q105 := HeckeWeil.Money.payLeaf 163840000 40960000 (Real.log 1)
                                                                                   have q106 := HeckeWeil.Money.payRight _ _ _
                                                                                     (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020181850040000 (Real.log
                                                                                     (HeckeWeil.Money.NormLemma.qp 1 0))) _ q105
                                                                                   have q107 := HeckeWeil.Money.payRight _ _ _
                                                                                     (HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013988551271492 1 + HeckeWeil.Money.scale 40960000
                                                                                     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q106
                                                                                   have q108 := HeckeWeil.Money.payLeft _ _ _ q89 _ (HeckeWeil.Money.payLeft _ _ _ q101 _ q107)
                                                                                   have q109 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q91
                                                                                   have q110 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log
                                                                                     (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) _ q109
                                                                                   have q111 := HeckeWeil.Money.payRight _ _ _ q103 _ (HeckeWeil.Money.payRight _ _ _ q49 _ q110)
                                                                                   have q112 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q104 q108) q111 (@HeckeWeil.Money.flipEq _ _
                                                                                     (@HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl))
                                                                                   have q113 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q69 q84) (HeckeWeil.Money.stepLL _ _ _ q96 q112)
                                                                                   have q114 := HeckeWeil.Money.payLeaf 40960000 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                                                                                   let q115 := HeckeWeil.Money.scale 0 q8
                                                                                   let q116 := q115 + q31
                                                                                   have q117 := HeckeWeil.Money.payRight _ _ _ q116 _ (HeckeWeil.Money.payLeft _ _ _ q22 _ q114)
                                                                                   have q118 := HeckeWeil.Money.payRight _ _ _
                                                                                     (HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013988551271492 1 + HeckeWeil.Money.scale 40960000
                                                                                     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020181768120000
                                                                                     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 163840000 (Real.log 1))) _ q117
                                                                                   let q119 := q49 + (HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)) + HeckeWeil.Money.scale 40960000
                                                                                     (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + (HeckeWeil.Money.scale 0 (Real.log
                                                                                     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                                                                   have q120 := HeckeWeil.Money.payLeft _ _ _ q31 _ (HeckeWeil.Money.payLeaf 0 40960000 q8)
                                                                                   have q121 := HeckeWeil.Money.payLeft 40960000 q116 q32 q100 q8 q120
                                                                                   have q122 := HeckeWeil.Money.payRight 40960000 (q116 + q100) q101
                                                                                     (HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013988551271492 1 + HeckeWeil.Money.scale 40960000
                                                                                     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020181768120000
                                                                                     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 163840000 (Real.log 1))) q8 q121
                                                                                   have q123 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q119 _ q118) (HeckeWeil.Money.payLeft _ _ _ q119 _ q122)
                                                                                   have q124 := HeckeWeil.Money.payRight _ _ _ q115 _ (HeckeWeil.Money.payLeaf 0 40960000 q10)
                                                                                   let q125 := q115 + q11
                                                                                   have q126 := HeckeWeil.Money.payLeft 40960000 q116 q125 q23 q10 q124
                                                                                   have q127 := HeckeWeil.Money.payRight _ _ _
                                                                                     (HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013988551271492 1 + HeckeWeil.Money.scale 40960000
                                                                                     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020181768120000
                                                                                     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 163840000 (Real.log 1))) _ q126
                                                                                   have q132 := fun (q128 : 0 < q5) => have q131 := (fun (q129 : q4 ≤ 0) => have q130 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.invSame q4) q129 :);
                                                                                     (HeckeWeil.Money.absurdLe _ _ q130 q128 :) :); (HeckeWeil.Money.refuteLe _ _ q131 :)
                                                                                   let q136 := HeckeWeil.Money.NormLemma.qp 99999999999999999999 0 + q5
                                                                                   let q141 := HeckeWeil.Money.scale 1 q5
                                                                                   let q142 := HeckeWeil.Money.scale 1 (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0) + q141
                                                                                   let q143 := HeckeWeil.Money.scale 693100000000000000000000 1 + q142
                                                                                   let q144 := HeckeWeil.Money.scale 1 q136
                                                                                   let q145 := q144 + (HeckeWeil.Money.scale 1 (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0) + HeckeWeil.Money.scale 1000000000000000000000000
                                                                                     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                                   let q146 := q143 + q145
                                                                                   have q147 := HeckeWeil.Money.payScale 1 200000000000000000000 q146 (HeckeWeil.Money.scale 693300000000000000000000 1 + q142 + q145) 1
                                                                                     (@HeckeWeil.Money.payLeft 200000000000000000000 _ _ _ _ (@HeckeWeil.Money.payLeft 200000000000000000000 _ _ _ _
                                                                                     (@HeckeWeil.Money.payLeaf 693100000000000000000000 200000000000000000000 _)))
                                                                                   have q148 := HeckeWeil.Money.payLeaf 1 1 (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)
                                                                                   have q149 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1000000000000000000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q148
                                                                                   have q150 := HeckeWeil.Money.payRight _ _ _ q143 _ (HeckeWeil.Money.payRight _ _ _ q144 _ q149)
                                                                                   let q151 := q144 + (HeckeWeil.Money.scale 2 (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0) + HeckeWeil.Money.scale 1000000000000000000000000
                                                                                     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                                   let q152 := q143 + q151
                                                                                   have q153 := HeckeWeil.Money.payScale 1 1 q146 q152 (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0) q150
                                                                                   have q155 := HeckeWeil.Money.payLeaf 0 1 (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)
                                                                                   have q156 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 693100000000000000000000 1) _ (HeckeWeil.Money.payLeft _ _ _ q141 _ q155)
                                                                                   let q157 := HeckeWeil.Money.scale 0 (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0) + q141
                                                                                   let q158 := HeckeWeil.Money.scale 693100000000000000000000 1 + q157 + q151
                                                                                   have q159 := HeckeWeil.Money.payScale 1 1 q158 q152 (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ q151 _ q156)
                                                                                   have q160 := HeckeWeil.Money.payScale 1 100000000000000000000 q158 (HeckeWeil.Money.scale 693200000000000000000000 1 + q157 + q151) 1
                                                                                     (@HeckeWeil.Money.payLeft 100000000000000000000 _ _ q151 _ (@HeckeWeil.Money.payLeft 100000000000000000000 _ _ q157 _
                                                                                     (@HeckeWeil.Money.payLeaf 693100000000000000000000 100000000000000000000 _)))
                                                                                   have q162 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)) _
                                                                                     (HeckeWeil.Money.payLeaf 1 1 q5)
                                                                                   have q163 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 693200000000000000000000 1) _ q162
                                                                                   let q164 := HeckeWeil.Money.scale 0 q136
                                                                                   let q165 := q164 + (HeckeWeil.Money.scale 2 (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0) + HeckeWeil.Money.scale 1000000000000000000000000
                                                                                     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                                   have q166 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ _ _ (@HeckeWeil.Money.payRight 1 q157 q142 _ _
                                                                                     (HeckeWeil.Money.payLeft _ _ _ q141 _ q155))) (HeckeWeil.Money.payLeft _ _ _ q165 _ q163)
                                                                                   let q169 := HeckeWeil.Money.scale 2 q5
                                                                                   let q170 := HeckeWeil.Money.scale 1 (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0) + q169
                                                                                   let q171 := HeckeWeil.Money.scale 693200000000000000000000 1 + q170
                                                                                   have q172 := HeckeWeil.Money.payRight _ _ _ q171 _ (HeckeWeil.Money.payRight _ _ _ q164 _ q149)
                                                                                   have q173 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1
                                                                                     (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0) + HeckeWeil.Money.scale 1000000000000000000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                                                                     (HeckeWeil.Money.payLeaf 0 1 q136)
                                                                                   let q175 := HeckeWeil.Money.scale 100000000000000000000 1 + q170
                                                                                   let q176 := q175 + q145
                                                                                   have q177 := HeckeWeil.Money.payScale 100000000000000000000 6931 q176 (q171 + q145) 1 (@HeckeWeil.Money.payLeft 693100000000000000000000 _ q171 q145 _
                                                                                     (@HeckeWeil.Money.payLeft 693100000000000000000000 _ _ q170 _ (@HeckeWeil.Money.payLeaf 100000000000000000000 693100000000000000000000 _)))
                                                                                   have q178 := HeckeWeil.Money.payLeaf 1000000000000000000000000 1000000000000000000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                   have q179 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)) _ q178
                                                                                   have q180 := HeckeWeil.Money.payRight _ _ _ q175 _ (HeckeWeil.Money.payRight _ _ _ q144 _ q179)
                                                                                   have q181 := HeckeWeil.Money.payScale 100000000000000000000 10000 q176 (q175 + (q144 + (HeckeWeil.Money.scale 1
                                                                                     (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0) + HeckeWeil.Money.scale 2000000000000000000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))))
                                                                                     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q180
                                                                                   have q183 := HeckeWeil.Money.payScale 100000000000000000000 6932 q176 (HeckeWeil.Money.scale 693300000000000000000000 1 + q170 + q145) 1
                                                                                     (@HeckeWeil.Money.payLeft 693200000000000000000000 q175 _ q145 _ (@HeckeWeil.Money.payLeft 693200000000000000000000 _ _ q170 _
                                                                                     (@HeckeWeil.Money.payLeaf 100000000000000000000 693200000000000000000000 _)))
                                                                                   have q187 := fun (q133 : HeckeWeil.Money.scale 1 (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0) = HeckeWeil.Money.scale 200000000000000000000 1)
                                                                                     (q134 : HeckeWeil.Money.scale 1 (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0) = HeckeWeil.Money.scale 100000000000000000000 1) (q135 : q136 = q136)
                                                                                     (q137 : HeckeWeil.Money.NormLemma.qp 199999999999999999999 0 < q136) (q138 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log
                                                                                     (HeckeWeil.Money.NormLemma.qp 1 0))) (q139 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) =>
                                                                                     have q154 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q147 q153 (HeckeWeil.Money.flipEq _ _ q133) :); have q161 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q159 q160
                                                                                     (HeckeWeil.Money.weakenEq _ _ q134) :); have q167 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ q151 _ q136
                                                                                     (@HeckeWeil.Money.payLeft 1 _ q144 _ q136 (@HeckeWeil.Money.payLeaf 0 1 q136))) q166 (HeckeWeil.Money.weakenEq _ _ q135) :);
                                                                                     have q168 := (HeckeWeil.Money.stepLL _ _ _ q154 (HeckeWeil.Money.stepLL _ _ _ q161 q167) :); have q174 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q172
                                                                                     (HeckeWeil.Money.payRight _ _ _ q171 _ q173) q137 :); have q182 := (HeckeWeil.Money.stepTT _ _ _ q174
                                                                                     (HeckeWeil.Money.payLt _ _ _ _ _ _ q177 q181 q138) :); have q186 := (fun (q140 : q5 ≤ 0) => have q184 := (HeckeWeil.Money.stepTL _ _ _
                                                                                     (HeckeWeil.Money.payLt _ _ _ _ _ _ q181 q183 q139) (@HeckeWeil.Money.payLe 1 _ _ _ q5 _ (@HeckeWeil.Money.payLeft 1 _ _ q145 q5
                                                                                     (@HeckeWeil.Money.payRight 1 q142 q170 _ q5 q162)) (@HeckeWeil.Money.payZero 1 _) q140) :); have q185 := (HeckeWeil.Money.stepLT _ _ _ q168
                                                                                     (HeckeWeil.Money.stepTT _ _ _ q182 q184) :); (HeckeWeil.Money.crash _ q185 :) :); (HeckeWeil.Money.refuteLe _ _ q186 :)
                                                                                   have q188 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                                                   have q189 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 19)
                                                                                   have q190 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 19
                                                                                   have q191 := HeckeWeil.Money.NormLemma.qp_pow 9 0 20 99999999999999999999 0 rfl
                                                                                   have q192 := HeckeWeil.Money.NormLemma.tr _ _ _ q189 (HeckeWeil.Money.NormLemma.tr _ _ _ q190 q191)
                                                                                   have q193 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 20) q192
                                                                                   have q194 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q193
                                                                                   have q195 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)
                                                                                   have q196 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 20) (HeckeWeil.Money.NormLemma.tr _ _ _ q194 q195)
                                                                                   have q197 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q4 (@HeckeWeil.Money.NormLemma.co₂ _ q3 q3 _ _
                                                                                     (@HeckeWeil.Money.NormLemma.rr q3) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm q3 _))
                                                                                   have q198 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) q197
                                                                                   have q199 := HeckeWeil.Money.NormLemma.tr _ _ _ q198 (HeckeWeil.Money.NormLemma.ti1' q5)
                                                                                   have q200 := HeckeWeil.Money.NormLemma.tr _ (1 * (q3 * 100)⁻¹) _ (HeckeWeil.Money.Translate.rdiv 1 (L u)) q199
                                                                                   have q201 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q196 q200
                                                                                   have q202 := HeckeWeil.Money.Translate.r_le (C0 + 1 / L u) (2 * C0) _ _ q201 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                                                                     (@HeckeWeil.Money.NormLemma.qp_nat 1) q196) (@HeckeWeil.Money.NormLemma.qp_mul 1 0 99999999999999999999 0 199999999999999999999 0 rfl))
                                                                                   have q207 := HeckeWeil.Money.payLeaf 0 40960000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                                   let q208 := HeckeWeil.Money.scale 0 q19 + HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
                                                                                     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                                                   have q209 := HeckeWeil.Money.payLeft _ _ _ q208 _ (HeckeWeil.Money.payLeft _ _ _ q17 _ q207)
                                                                                   have q210 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log
                                                                                     (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                                                     (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000
                                                                                     (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q209
                                                                                   let q211 := q125 + q23
                                                                                   let q212 := HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013988551271492 1 + HeckeWeil.Money.scale 40960000
                                                                                     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020181768120000
                                                                                     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 163840000 (Real.log 1)) + q211
                                                                                   have q213 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
                                                                                     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _
                                                                                     (HeckeWeil.Money.payLeaf 0 40960000 q19)
                                                                                   have q214 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log
                                                                                     (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                                                     (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000
                                                                                     (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (HeckeWeil.Money.payRight _ _ _ q18 _ q213)
                                                                                   have q215 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q212 _ q210) (HeckeWeil.Money.payRight _ _ _ q212 _ q214)
                                                                                   have q216 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _
                                                                                     (HeckeWeil.Money.payLeaf 40960000 40960000 q16)
                                                                                   have q217 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log
                                                                                     (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                                                     (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000
                                                                                     (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q208 _ q216)
                                                                                   let q219 := HeckeWeil.Money.scale 1 q4
                                                                                   let q220 := HeckeWeil.Money.scale 100 q3
                                                                                   let q222 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q14)
                                                                                   let q226 := HeckeWeil.Money.scale 0 q4
                                                                                   let q227 := HeckeWeil.Money.scale 100 q15
                                                                                   let q228 := q227 + HeckeWeil.Money.scale 100 q222
                                                                                   let q229 := q220 + q226 + q228
                                                                                   have q230 := HeckeWeil.Money.payScale 1 1 q229 (q220 + q219 + q228) q4 (@HeckeWeil.Money.payLeft 1 _ _ _ q4 (@HeckeWeil.Money.payRight 1 _ q219 q220 q4
                                                                                     (@HeckeWeil.Money.payLeaf 0 1 q4)))
                                                                                   let q231 := HeckeWeil.Money.scale 200 q3 + q226
                                                                                   have q232 := HeckeWeil.Money.payScale 1 100 q229 (q231 + q228) q3 (@HeckeWeil.Money.payLeft 100 _ _ q228 q3 (@HeckeWeil.Money.payLeft 100 q220 _ q226 q3
                                                                                     (@HeckeWeil.Money.payLeaf 100 100 q3)))
                                                                                   have q234 := HeckeWeil.Money.payRight _ _ _ q227 _ (HeckeWeil.Money.payLeaf 0 100 q222)
                                                                                   let q235 := HeckeWeil.Money.scale 0 q222
                                                                                   have q236 := HeckeWeil.Money.payLeft _ _ _ q235 _ (HeckeWeil.Money.payLeaf 100 100 q15)
                                                                                   let q238 := HeckeWeil.Money.scale 200 q15 + q235
                                                                                   have q239 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q3) _ (HeckeWeil.Money.payLeaf 0 1 q4)
                                                                                   have q245 := fun (q218 : q219 = q220) (q221 : q222 = q15) (q223 : 0 < q4) (q224 : q3 ≤ q222) => have q233 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q230 q232
                                                                                     (HeckeWeil.Money.weakenEq _ _ q218) :); have q237 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q231 _ q234)
                                                                                     (HeckeWeil.Money.payRight _ _ _ q231 _ q236) (HeckeWeil.Money.weakenEq _ _ q221) :); have q240 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                                                                     (HeckeWeil.Money.payZero 1 (q231 + q238)) (HeckeWeil.Money.payLeft _ _ _ q238 _ q239) q223 :); have q241 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                                                     (@HeckeWeil.Money.payLeft 100 _ _ _ q3 (@HeckeWeil.Money.payLeft 100 q220 _ q219 q3 (@HeckeWeil.Money.payLeaf 100 100 q3)))
                                                                                     (@HeckeWeil.Money.payRight 100 _ q228 _ q222 q234) q224 :); have q244 := (fun (q225 : q15 ≤ 0) => have q242 := (HeckeWeil.Money.stepLL _ _ _
                                                                                     (@HeckeWeil.Money.payLe 100 _ _ _ q15 _ (@HeckeWeil.Money.payRight 100 _ q238 _ q15 q236) (@HeckeWeil.Money.payZero 100 _) q225) q241 :);
                                                                                     have q243 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q233 q237) (HeckeWeil.Money.stepTL _ _ _ q240 q242) :);
                                                                                     (HeckeWeil.Money.crash _ q243 :) :); (HeckeWeil.Money.refuteLe _ _ q244 :)
                                                                                   have q246 := HeckeWeil.Money.NormLemma.ticomm q14 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                   have q247 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                                                   have q248 := HeckeWeil.Money.DB.rpPos _ q14 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                                                   have q249 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u.base))
                                                                                   have q250 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _
                                                                                     (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q14 q14 (@HeckeWeil.Money.NormLemma.qp_nat 1)
                                                                                     (@HeckeWeil.Money.NormLemma.rr q14)))
                                                                                   have q251 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ q249 q250) (Param.r_eq u.base)
                                                                                   have q252 := HeckeWeil.Money.stepTL _ _ _ q248 (HeckeWeil.Money.flipEq _ _ q251)
                                                                                   have q253 := HeckeWeil.Money.DB.logPosLe _ _ q252 (HeckeWeil.Money.weakenEq _ _ q251)
                                                                                   have q257 := HeckeWeil.Money.payLeaf 0 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013988551271492 1
                                                                                   have q258 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000
                                                                                     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q257
                                                                                   have q259 := HeckeWeil.Money.payLeft _ _ _
                                                                                     (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020181768120000 (Real.log
                                                                                     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 163840000 (Real.log 1)) _ q258
                                                                                   let q260 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 81920000 q16
                                                                                   let q261 := q260 + q208
                                                                                   let q262 := q261 + (HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)) + HeckeWeil.Money.scale 40960000
                                                                                     (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + (HeckeWeil.Money.scale 0 (Real.log
                                                                                     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                                                                   have q263 := HeckeWeil.Money.payLeft _ _ _ q262 _ (HeckeWeil.Money.payLeft _ _ _ q211 _ q259)
                                                                                   let q264 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 40960000
                                                                                     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020181768120000
                                                                                     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 163840000 (Real.log 1)) + q211 + q262
                                                                                   have q265 := HeckeWeil.Money.payScale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002018258732 6931 q264
                                                                                     (q212 + q262) 1 q263
                                                                                   have q266 := HeckeWeil.Money.payLeaf 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020181768120000 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020182587320000
                                                                                     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                   have q267 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 163840000 (Real.log 1)) _ q266
                                                                                   have q268 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 40960000
                                                                                     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q267
                                                                                   have q269 := HeckeWeil.Money.payLeft _ _ _ q262 _ (HeckeWeil.Money.payLeft _ _ _ q211 _ q268)
                                                                                   let q270 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 40960000
                                                                                     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040364355440000
                                                                                     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 163840000 (Real.log 1)) + q211 + q262
                                                                                   have q271 := HeckeWeil.Money.payScale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002018258732 10000 q264 q270
                                                                                     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q269
                                                                                   have q272 := HeckeWeil.Money.payLt _ _ _ _ _ _ q265 q271 HeckeWeil.Money.LogConst.lower
                                                                                   have q273 := HeckeWeil.Money.payLeaf 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020184679630000 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020179675810000
                                                                                     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                   have q274 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 163840000 (Real.log 1)) _ q273
                                                                                   have q275 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 40960000
                                                                                     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q274
                                                                                   have q276 := HeckeWeil.Money.payLeft _ _ _ q262 _ (HeckeWeil.Money.payLeft _ _ _ q211 _ q275)
                                                                                   let q277 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 40960000
                                                                                     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020184679630000
                                                                                     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 163840000 (Real.log 1)) + q211 + q262
                                                                                   have q278 := HeckeWeil.Money.payScale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002017967581 10000 q277 q270
                                                                                     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q276
                                                                                   have q279 := HeckeWeil.Money.payLeaf 0 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013988551271492 1
                                                                                   have q280 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000
                                                                                     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q279
                                                                                   have q281 := HeckeWeil.Money.payLeft _ _ _
                                                                                     (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020184679630000 (Real.log
                                                                                     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 163840000 (Real.log 1)) _ q280
                                                                                   have q282 := HeckeWeil.Money.payLeft _ _ _ q262 _ (HeckeWeil.Money.payLeft _ _ _ q211 _ q281)
                                                                                   let q283 := HeckeWeil.Money.scale 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013988551271492 1 + HeckeWeil.Money.scale 40960000
                                                                                     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020184679630000
                                                                                     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 163840000 (Real.log 1)) + q211 + q262
                                                                                   have q284 := HeckeWeil.Money.payScale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002017967581 6932 q277 q283 1 q282
                                                                                   have q285 := HeckeWeil.Money.payLt _ _ _ _ _ _ q278 q284 HeckeWeil.Money.LogConst.upper
                                                                                   have q287 := HeckeWeil.Money.payLeaf 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020182587320000 2092310000
                                                                                     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                   have q288 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 163840000 (Real.log 1)) _ q287
                                                                                   have q289 := HeckeWeil.Money.payRight _ _ _
                                                                                     (HeckeWeil.Money.scale 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013988551271492 1 + HeckeWeil.Money.scale 40960000
                                                                                     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q288
                                                                                   have q290 := HeckeWeil.Money.payLeft _ _ _ q262 _ (HeckeWeil.Money.payLeft _ _ _ q211 _ q289)
                                                                                   let q291 := HeckeWeil.Money.scale 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013988551271492 1 + HeckeWeil.Money.scale 40960000
                                                                                     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020182587320000
                                                                                     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 163840000 (Real.log 1)) + q211
                                                                                   let q292 := q291 + q262
                                                                                   have q293 := HeckeWeil.Money.payScale 110000 19021 q292 q283 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q290
                                                                                   have q294 := HeckeWeil.Money.payLeaf 0 450560000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                                                   have q295 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q294
                                                                                   have q296 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log
                                                                                     (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) _ q295
                                                                                   have q297 := HeckeWeil.Money.payRight _ _ _ q291 _ (HeckeWeil.Money.payRight _ _ _ q261 _ q296)
                                                                                   have q298 := HeckeWeil.Money.payScale 110000 4096 q292 (q291 + (q261 + (HeckeWeil.Money.scale 81920000 (Real.log
                                                                                     (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                                                     (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + (HeckeWeil.Money.scale 450560000 (Real.log
                                                                                     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) (Real.log
                                                                                     (HeckeWeil.Money.NormLemma.qp 24 0)) q297
                                                                                   have q299 := HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
                                                                                   have q300 := HeckeWeil.Money.payLeaf 40960000 40960000 (Real.log (Real.exp
                                                                                     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                                                   have q301 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q19) _ q300
                                                                                   have q302 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log
                                                                                     (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                                                     (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + (HeckeWeil.Money.scale 450560000 (Real.log
                                                                                     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _
                                                                                     (HeckeWeil.Money.payRight _ _ _ q260 _ q301)
                                                                                   have q303 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log
                                                                                     (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                                                     (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + (HeckeWeil.Money.scale 450560000 (Real.log
                                                                                     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _
                                                                                     (@HeckeWeil.Money.payRight 40960000 _ q20 q260 q19 (@HeckeWeil.Money.payLeft 40960000 _ _ _ q19 (HeckeWeil.Money.payLeaf 0 40960000 q19)))
                                                                                   have q304 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _
                                                                                     (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _
                                                                                     (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                                                                     (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                                                                   have q305 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q304
                                                                                   have q306 := HeckeWeil.Money.NormLemma.tr _ _ _ q305 (@HeckeWeil.Money.NormLemma.ti1' _)
                                                                                   have q307 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q306
                                                                                   have q308 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q307) (HeckeWeil.Money.NormLemma.rr q14)
                                                                                   have q309 := HeckeWeil.Money.Translate.yes _ _ q308 (Param.t_big u.base)
                                                                                   have q310 := HeckeWeil.Money.DB.logPosLe _ _ (@Real.exp_pos _) q309
                                                                                   have q311 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q291 _ q302) (HeckeWeil.Money.payRight _ _ _ q291 _ q303) q310
                                                                                   have q312 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q293 q298 q299) q311
                                                                                   have q313 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) _ q65
                                                                                   have q314 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 450560000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000
                                                                                     (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q313
                                                                                   let q315 := q260 + q20
                                                                                   have q316 := HeckeWeil.Money.payRight _ _ _ q291 _ (HeckeWeil.Money.payRight _ _ _ q315 _ q314)
                                                                                   have q317 := HeckeWeil.Money.payLeaf 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020182587320000 40960000
                                                                                     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                   have q318 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 163840000 (Real.log 1)) _ q317
                                                                                   have q319 := HeckeWeil.Money.payRight _ _ _
                                                                                     (HeckeWeil.Money.scale 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013988551271492 1 + HeckeWeil.Money.scale 40960000
                                                                                     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q318
                                                                                   let q320 := q315 + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)) + HeckeWeil.Money.scale 40960000
                                                                                     (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + (HeckeWeil.Money.scale 450560000 (Real.log
                                                                                     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                                                                   have q321 := HeckeWeil.Money.payLeft _ _ _ q320 _ (HeckeWeil.Money.payLeft _ _ _ q211 _ q319)
                                                                                   have q322 := HeckeWeil.Money.payScale 40960000 1 (q291 + q320)
                                                                                     (HeckeWeil.Money.scale 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013988551271492 1 + HeckeWeil.Money.scale 40960000
                                                                                     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020182628280000
                                                                                     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 163840000 (Real.log 1)) + q211 + q320) (Real.log
                                                                                     (HeckeWeil.Money.NormLemma.qp 1 0)) q321
                                                                                   have q323 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q322 (@HeckeWeil.Money.payLeft 40960000 _ _ q320 q6 (@HeckeWeil.Money.payRight 40960000 q211 _ _ q6
                                                                                     (@HeckeWeil.Money.payRight 40960000 q23 _ q125 q6 q7)))
                                                                                   have q324 := HeckeWeil.Money.Bridge.right (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)
                                                                                   have q325 := HeckeWeil.Money.NormLemma.qp_pos 199999999999999999999 0
                                                                                   let q331 := HeckeWeil.Money.scale 2 q136
                                                                                   let q332 := q169 + (q331 + HeckeWeil.Money.scale 2 (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0))
                                                                                   let q333 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 2 (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0) + q332
                                                                                   have q334 := HeckeWeil.Money.payScale 1 200000000000000000000 q333 (HeckeWeil.Money.scale 200000000000000000000 1 + HeckeWeil.Money.scale 2
                                                                                     (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0) + q332) 1 (@HeckeWeil.Money.payLeft 200000000000000000000 _ _ _ _
                                                                                     (@HeckeWeil.Money.payLeft 200000000000000000000 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 200000000000000000000 _)))
                                                                                   have q335 := HeckeWeil.Money.payLeaf 2 1 (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)
                                                                                   have q336 := HeckeWeil.Money.payRight _ _ _ q169 _ (HeckeWeil.Money.payRight _ _ _ q331 _ q335)
                                                                                   have q337 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 2
                                                                                     (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)) _ q336
                                                                                   let q338 := q331 + HeckeWeil.Money.scale 3 (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)
                                                                                   let q339 := q169 + q338
                                                                                   let q340 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 2 (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0) + q339
                                                                                   have q341 := HeckeWeil.Money.payScale 1 1 q333 q340 (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0) q337
                                                                                   let q343 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 0 (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0) + q339
                                                                                   have q344 := HeckeWeil.Money.payScale 2 1 q343 q340 (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0) (@HeckeWeil.Money.payLeft 2 _ _ q339 _
                                                                                     (@HeckeWeil.Money.payRight 2 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 2 _)))
                                                                                   have q345 := HeckeWeil.Money.payScale 2 100000000000000000000 q343 (HeckeWeil.Money.scale 200000000000000000000 1 + HeckeWeil.Money.scale 0
                                                                                     (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0) + q339) 1 (@HeckeWeil.Money.payLeft 200000000000000000000 _ _ q339 _
                                                                                     (@HeckeWeil.Money.payLeft 200000000000000000000 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 200000000000000000000 _)))
                                                                                   have q347 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3 (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)) _
                                                                                     (HeckeWeil.Money.payLeaf 0 2 q136)
                                                                                   let q348 := q164 + HeckeWeil.Money.scale 3 (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)
                                                                                   have q349 := HeckeWeil.Money.payRight 2 q348 q338 q169 q136 q347
                                                                                   have q350 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200000000000000000000 1 + HeckeWeil.Money.scale 0
                                                                                     (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)) _ q349
                                                                                   have q351 := HeckeWeil.Money.payLeaf 0 2 (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)
                                                                                   have q352 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200000000000000000000 1) _ q351
                                                                                   have q353 := HeckeWeil.Money.payLeft _ _ _ (q169 + q348) _ q352
                                                                                   have q354 := HeckeWeil.Money.payLeft _ _ _ q348 _ (HeckeWeil.Money.payLeaf 2 2 q5)
                                                                                   have q355 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200000000000000000000 1 + HeckeWeil.Money.scale 2
                                                                                     (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)) _ q354
                                                                                   have q357 := HeckeWeil.Money.payLeaf 1 2 (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)
                                                                                   let q358 := HeckeWeil.Money.scale 4 q5
                                                                                   have q359 := HeckeWeil.Money.payRight 2 (q164 + HeckeWeil.Money.scale 1 (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)) q348 q358
                                                                                     (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0) (HeckeWeil.Money.payRight _ _ _ q164 _ q357)
                                                                                   have q360 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200000000000000000000 1 + HeckeWeil.Money.scale 2
                                                                                     (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)) _ q359
                                                                                   let q362 := q331 + HeckeWeil.Money.scale 1 (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)
                                                                                   have q363 := HeckeWeil.Money.payScale 1 2 (HeckeWeil.Money.scale 200000000000000000000 1 + HeckeWeil.Money.scale 2
                                                                                     (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0) + (q169 + q362)) (HeckeWeil.Money.scale 200000000000000000000 1 + HeckeWeil.Money.scale 2
                                                                                     (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0) + (q358 + q362)) q5 (@HeckeWeil.Money.payRight 2 _ _ _ q5 (@HeckeWeil.Money.payLeft 2 q169 q358 _ q5
                                                                                     (HeckeWeil.Money.payLeaf 2 2 q5)))
                                                                                   have q364 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200000000000000000000 1 + HeckeWeil.Money.scale 2
                                                                                     (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)) _ (@HeckeWeil.Money.payRight 1 q362 _ q169 _ (@HeckeWeil.Money.payRight 1 _ _ q331 _ q148))
                                                                                   have q368 := fun (q326 : HeckeWeil.Money.scale 1 (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0) = HeckeWeil.Money.scale 200000000000000000000 1)
                                                                                     (q327 : HeckeWeil.Money.scale 1 (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0) = HeckeWeil.Money.scale 100000000000000000000 1) (q328 : q136 = q136)
                                                                                     (q329 : HeckeWeil.Money.NormLemma.qp 199999999999999999999 0 < q136) => have q342 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q334 q341
                                                                                     (HeckeWeil.Money.flipEq _ _ q326) :); have q346 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q344 q345 (HeckeWeil.Money.weakenEq _ _ q327) :);
                                                                                     have q356 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q350 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q353 q355) (HeckeWeil.Money.weakenEq _ _ q328) :);
                                                                                     have q361 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q360 (@HeckeWeil.Money.payRight 2 _ _ _ q136 (@HeckeWeil.Money.payRight 2 _ _ q358 q136
                                                                                     (@HeckeWeil.Money.payLeft 2 q164 q331 _ q136 (HeckeWeil.Money.payLeaf 0 2 q136)))) q329 :); have q367 := (fun
                                                                                     (q330 : q169 ≤ HeckeWeil.Money.NormLemma.qp 199999999999999999999 0) => have q365 := (HeckeWeil.Money.stepTL _ _ _ q361
                                                                                     (HeckeWeil.Money.payLe _ _ _ _ _ _ q363 q364 q330) :); have q366 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q342 q346)
                                                                                     (HeckeWeil.Money.stepLT _ _ _ q356 q365) :); (HeckeWeil.Money.crash _ q366 :) :); (HeckeWeil.Money.refuteLe _ _ q367 :)
                                                                                   have q371 := HeckeWeil.Money.payLeft _ _ _ q11 _ (HeckeWeil.Money.payLeaf 0 40960000 q8)
                                                                                   let q372 := HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + HeckeWeil.Money.scale 40960000 q6
                                                                                   have q373 := HeckeWeil.Money.payRight _ _ _
                                                                                     (HeckeWeil.Money.scale 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013988551271492 1 + HeckeWeil.Money.scale 40960000
                                                                                     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020182628280000
                                                                                     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 163840000 (Real.log 1))) _ (HeckeWeil.Money.payLeft _ _ _ q372 _ q371)
                                                                                   let q374 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q17 + q20 + (HeckeWeil.Money.scale 40960000 (Real.log
                                                                                     (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                                                     (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + (HeckeWeil.Money.scale 450560000 (Real.log
                                                                                     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                                                                   have q378 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q222) _ (HeckeWeil.Money.payLeaf 0 1 q15)
                                                                                   have q379 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q3) _ q378
                                                                                   have q380 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q15) _ (HeckeWeil.Money.payLeaf 1 1 q222)
                                                                                   have q381 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q3) _ q380
                                                                                   have q386 := fun (q375 : q222 = q15) (q376 : q222 ≤ q3) => have q382 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q379 q381 (HeckeWeil.Money.flipEq _ _ q375) :);
                                                                                     have q385 := (fun (q377 : q3 < q15) => have q383 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q222 q3 q381
                                                                                     (@HeckeWeil.Money.payLeft 1 _ _ _ q3 (@HeckeWeil.Money.payLeaf 1 1 q3)) q376) (@HeckeWeil.Money.payLt 0 _ _ _ q3 q15 (@HeckeWeil.Money.payLeft 1 _ _ _ q3
                                                                                     (@HeckeWeil.Money.payLeaf 1 1 q3)) q379 q377) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q382 q383) :) :);
                                                                                     (HeckeWeil.Money.refuteLt _ _ q385 :)
                                                                                   have q387 := HeckeWeil.Money.DB.logPosLe _ _ q248 (HeckeWeil.Money.flipEq _ _ q251)
                                                                                   have q388 := HeckeWeil.Money.protectCut _ q386 (HeckeWeil.Money.DB.rpLog _ _ _ q246 q247) q387
                                                                                   have q391 := HeckeWeil.Money.payLeaf 122880000 40960000 (Real.log 1)
                                                                                   have q392 := HeckeWeil.Money.payRight _ _ _
                                                                                     (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020182628280000 (Real.log
                                                                                     (HeckeWeil.Money.NormLemma.qp 1 0))) _ q391
                                                                                   have q393 := HeckeWeil.Money.payRight _ _ _
                                                                                     (HeckeWeil.Money.scale 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013988551271492 1 + HeckeWeil.Money.scale 40960000
                                                                                     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q392
                                                                                   let q394 := q12 + q372
                                                                                   have q395 := HeckeWeil.Money.payLeft _ _ _ q374 _ (HeckeWeil.Money.payLeft _ _ _ q394 _ q393)
                                                                                   have q396 := HeckeWeil.Money.payLeaf 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020182628280000 81920000
                                                                                     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                   have q397 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 122880000 (Real.log 1)) _ q396
                                                                                   have q398 := HeckeWeil.Money.payRight _ _ _
                                                                                     (HeckeWeil.Money.scale 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013988551271492 1 + HeckeWeil.Money.scale 40960000
                                                                                     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q397
                                                                                   have q399 := HeckeWeil.Money.payLeft _ _ _ q374 _ (HeckeWeil.Money.payLeft _ _ _ q394 _ q398)
                                                                                   let q400 := HeckeWeil.Money.scale 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013988551271492 1 + HeckeWeil.Money.scale 40960000
                                                                                     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020182710200000
                                                                                     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (Real.log 1)) + q394
                                                                                   have q401 := HeckeWeil.Money.payScale 40960000 2
                                                                                     (HeckeWeil.Money.scale 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013988551271492 1 + HeckeWeil.Money.scale 40960000
                                                                                     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020182628280000
                                                                                     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (Real.log 1)) + q394 + q374) (q400 + q374) (Real.log
                                                                                     (HeckeWeil.Money.NormLemma.qp 1 0)) q399
                                                                                   have q402 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log
                                                                                     (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                                                     (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + (HeckeWeil.Money.scale 450560000 (Real.log
                                                                                     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _
                                                                                     (@HeckeWeil.Money.payLeft 40960000 _ q18 q20 _ (HeckeWeil.Money.payLeft _ _ _ q17 _ q207))
                                                                                   have q403 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q401 (HeckeWeil.Money.payRight _ _ _ q400 _ q402)
                                                                                   have q404 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                   have q410 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                                                                     (HeckeWeil.Money.payLeaf 30715692 2500 1)
                                                                                   have q414 := fun (q405 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                                     (q406 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) =>
                                                                                     have q408 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _ (@HeckeWeil.Money.payLeft 30718192 _ _ _ _
                                                                                     (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _
                                                                                     (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) q405 :); have q409 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4431 10000 _ _ _
                                                                                     (@HeckeWeil.Money.payRight 44310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@HeckeWeil.Money.payScale 4431 6932 _ _ _
                                                                                     (@HeckeWeil.Money.payLeft 30715692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 30715692 _))) q406 :); have q413 := (fun (q407 : HeckeWeil.Money.scale 4 (Real.log
                                                                                     (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q411 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 2500 4 _ _ _
                                                                                     (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 10000 _))) q410 q407 :); have q412 := (HeckeWeil.Money.stepTT _ _ _ q408
                                                                                     (HeckeWeil.Money.stepTT _ _ _ q409 q411) :); (HeckeWeil.Money.crash _ q412 :) :); (HeckeWeil.Money.refuteLt _ _ q413 :)
                                                                                   have q415 := HeckeWeil.Money.protectCut _ q414 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                                                   have q416 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                                                                     (HeckeWeil.Money.Bridge.dyadic _ _ _ q404 2) HeckeWeil.Money.DB.onePos q415
                                                                                   have q421 := fun (q1 : ¬C0 + 1 / L u ≤ 2 * C0) => have q203 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q202 q1) :);
                                                                                     have q204 := (HeckeWeil.Money.protectCut _ q187 (HeckeWeil.Money.DB.qVal 199999999999999999999 0) (HeckeWeil.Money.DB.qVal 99999999999999999999 0)
                                                                                     (HeckeWeil.Money.NormLemma.rr q136) q203 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper :); have q205 := (HeckeWeil.Money.DB.mulLogP _ _
                                                                                     (HeckeWeil.Money.protectCut _ q132 q204) :); have q206 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q123 (HeckeWeil.Money.payLeft _ _ _ q119 _ q127)
                                                                                     (HeckeWeil.Money.flipEq _ _ q205) :); have q254 := (HeckeWeil.Money.protectCut _ q245 (HeckeWeil.Money.DB.mulScale 99 0 q3)
                                                                                     (HeckeWeil.Money.DB.rpLog _ _ _ q246 q247) (HeckeWeil.Money.protectCut _ q132 q204) q253 :); have q255 := (HeckeWeil.Money.flipEq _ _
                                                                                     (HeckeWeil.Money.DB.mulLogP _ _ q254) :); have q256 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q215 (HeckeWeil.Money.payRight _ _ _ q212 _ q217) q255 :);
                                                                                     have q286 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q206 q256) (HeckeWeil.Money.stepTT _ _ _ q272 q285) :);
                                                                                     have q369 := (HeckeWeil.Money.protectCut _ q368 (HeckeWeil.Money.DB.qVal 199999999999999999999 0) (HeckeWeil.Money.DB.qVal 99999999999999999999 0)
                                                                                     (HeckeWeil.Money.NormLemma.rr q136) q203 :); have q370 := (HeckeWeil.Money.Bridge.cmpLt _ _ _ q324 _ q169 _ (@HeckeWeil.Money.Bridge.dyadic _ q5 q6
                                                                                     (@HeckeWeil.Money.Bridge.right q5) 1) q325 q369 :); have q389 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q15) _ _ _
                                                                                     (HeckeWeil.Money.Bridge.right q3) q254 q388 :); have q390 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 40960000 _ q320 _ q16
                                                                                     (@HeckeWeil.Money.payLeft 40960000 _ q315 _ q16 (@HeckeWeil.Money.payLeft 40960000 _ q260 q20 q16 q216)))
                                                                                     (HeckeWeil.Money.payLeft _ _ _ q374 _ q373) q389 :); have q417 := (HeckeWeil.Money.stepLL _ _ _ q390 (HeckeWeil.Money.payLe _ _ _ _ _ _ q395 q403 q416) :);
                                                                                     have q418 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q316 q323 q370) q417 :); have q419 := (HeckeWeil.Money.stepTT _ _ _ q286
                                                                                     (HeckeWeil.Money.stepLT _ _ _ q312 q418) :); have q420 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q52 q113) q419 :);
                                                                                     (HeckeWeil.Money.crash _ q420 :)
                                                                                   exact Classical.byContradiction q421)))⟩

lemma cap_load : InCap (-(2*C0) - r0) (2*C0) (c.load w N Z) := by
  simpa only [load, add_zero, sub_eq_add_neg] using cap_cadd h.cap_work (c.cap_offset w N)

lemma cap_print (T) : InCap (-(2*C0)) (2*C0) (c.printFlag N T Z) := h.cap_work.unwarp _

lemma fresh_work (t) : c.P.Fresh w.probe (cut (c.work N Z) t) := by
  have b := (c.P.basis_fresh w.probe).toIsSublattice
  exact (SimpleOn.cadd ⟨h.simple,h.fresh⟩ ⟨c.simple_depth _,c.fresh_depth _ w⟩ b).mem t

lemma clean_work (T : c.Tensor) :
    ∃ I : Finset ℕ, Disjoint I c.l.mark.bits ∧
      ∀ t, c.Uncolored I c.l.mark.bits (cut (c.work N Z) t) := by
  obtain ⟨I,d,z⟩ := h.clean
  refine ⟨I,d,?_⟩
  exact (SimpleOn.cadd ⟨h.simple,z⟩ ⟨c.simple_depth _,c.uncolored_depth _ I⟩
    (Uncolored.basis T d).toIsSublattice).mem

lemma load_ramp : c.load w N Z = cadd Z (c.ramp w N) := by
  have k := c.fits_racks w N h.fresh
  have l := c.fits_depth w N
  simpa only [load, ramp, work, offset, l.add_eq_cadd, (k.cadd l).add_eq_cadd]
    using (k.cadd_add_right l (tilt N)).symm

lemma load_depth : c.load w N Z = cadd (cadd Z (c.offset w N)) (c.depth N) := by
  have k := c.fits_racks w N h.fresh
  have l := c.fits_depth w N
  rw [load, work, cadd_comm Z, cadd_comm _ (c.depth N), offset, ← k.add_eq_cadd,
    l.cadd_add_right k, (l.cadd k).add_eq_cadd]

lemma path_load {s : SwitchV d.arena c.M} {X X' : d.script.Bop}
    (r : X.Rat) (p : ∀ σ, CloseV w J c.l s (X σ) (X' σ)) :
    gap (unwarp (c.P.act X) (c.load w N Z)) (unwarp (c.P.act X') (c.load w N Z)) ≤
      scale c.q / u.P ^ (2*A) := by
  rw [h.load_depth, unwarp_cadd, unwarp_cadd (c.P.act X'),
    c.unwarp_depth _ r, c.unwarp_depth _ (fun σ => (p σ).finalEligible.rat)]
  refine le_trans ?_ (h.paths s X X' p)
  suffices ∀ x y z : c.Flag, gap (cadd x z) (cadd y z) ≤ gap x y from this _ _ _
  intro x y z
  have l : cadd (x ⊓ y) z ≤ cadd x z ⊓ cadd y z :=
    le_inf (cadd_mono inf_le_left le_rfl) (cadd_mono inf_le_right le_rfl)
  have g := len_mono l
  rw [len_cadd] at g
  rw [gap_eq, gap_eq x, len_cadd]
  linarith only [g]

end Primer
end OAI.NumberTheory.ShaFiniteness.Activation.SceneV
