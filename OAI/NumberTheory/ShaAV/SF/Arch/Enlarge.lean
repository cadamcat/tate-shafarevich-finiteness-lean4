-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.Arch.Focus
public import OAI.NumberTheory.ShaAV.SF.Arch.Schedule
public import OAI.NumberTheory.ShaAV.SF.Arch.DescentStep

/- Modified from ShaFiniteness.Arch.Enlarge; see also credits in ShaFiniteness. -/

/-!
# Making a cheap approximation to the image

Start with position reading on a coarser grid, then follow a
binary schedule of torsion transmissions. The station can be
reused as approximation to the image is maintained after each
step.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Arch

open OAI.NumberTheory.RankCircuits NSA OAI.NumberTheory.HeckeWeil.AR Stage Obj ParamV ProbabilityTheory Photon Jets

variable [FlagTheory.{1}]
    {u : ParamV} {D : ActDataV u} {S : Square D.script}
    {t : Tape S} [t.Valid] {m : Meter (F t.Cut)} (hm : t.Calibrated m)
    {s : ℝ} (c : Canvas t (cellsV u) (widthV u s)) (J : ArchKitV D.arena)
    {M : Type} (l : LayoutV u M)

open Pas

namespace Canvas

private abbrev baseV (D : ActDataV u) (l : LayoutV u M) :=
  fun w => snapV (seedGrid_dvdV u) (centerV D.arena l w)

private abbrev initialV (D : ActDataV u) (l : LayoutV u M) :=
  fun w => GridV.inc (seedGrid_dvdV u) (baseV D l w)

omit [FlagTheory] in
private lemma base_balV : Balanced (baseV D l) :=
  ((center_orbitV ..).mono (seedGrid_dvdV u)).snap_balanced

include hm

private lemma startV :
    dist (c.imageV m (initialV D l)) (m.f u.base (baseV D l)) ≤ seedErrV u := by
  have hx : OrbitV (seedGrid_dvdV u) (initialV D l) :=
    coarse_orbitV _ (l.y.relabel D.arena.iso.toEquiv)
  have e : c.focusV m (fun _ => initialV D l) = m.f u.base (baseV D l) := by
    refine Eq.trans ?_ ((c.prism_splitsV hm).fits_f u.base (baseV D l)).mix_const
    exact congrArg c.prism.blocks.mix (funext fun v => m.f_congr u.base
      (hx.bin_balanced (D.lens v)) (base_balV (D := D) l)
      (fun x y => by simp [binV,initialV,project_incV]))
  rw [← e]
  exact c.dist_image_focusV hm hx

variable {j : ℕˢ}

omit hm in
def SourceV {B : NSA.Obj.{0}} (m : Meter (F t.Cut)) (l : LayoutV u M) (q : HP D.S B)
    (Y : F t.Cut) (b : ℝ) : Prop :=
  ∃ (z : Chamber) (f : D.script.R), z.On l.y.bits ∧ t.Auto l.y.bits f ∧ OnPort q f ∧
    f.cost D.n ≤ b ∧ Y = warp (t.act f) (m.eval z)

include J

set_option maxHeartbeats 4000000 in
lemma enlargeV (hs : 0 < s) (hj : Sized D.n j (seedScaleV u s))
    (q : HP D.S (HCoordV u (seedGridV u) j)) :
    ∃ Y, SourceV m l q Y s ∧ dist (c.photoV m l) Y ≤ 4 * seedErrV u := by
  let P n x := ∃ Y, SourceV m l q Y ((n : ℕ) * (2 * seedScaleV u s * u.L^1000)) ∧
    dist (c.imageV m x) Y ≤ seedErrV u + n * torStepV u
  suffices h : P (2 * u.dim * seedBitsV u) (centerV D.arena l) by
    obtain ⟨Y,⟨z,f,hz,hf,hq,hc,e⟩,hd⟩ := h
    exact ⟨Y,⟨z,f,hz,hf,hq,hc.trans (by (set_option backward.isDefEq.respectTransparency false in
                                         let qq2 := 2 * u.dim
                                         have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                         let qq4 := Nat.cast (qq2 * seedBitsV u) * (2 * seedScaleV u s * L u ^ 1000)
                                         let qq5 := Real.log (Nat.cast (Param.r u.base))
                                         let qq6 := HeckeWeil.Money.NormLemma.qp 99 0 * qq5
                                         let qq7 := qq6 ^ 1000
                                         let qq8 := Real.log qq7
                                         have qq9 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 12288 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 0 4096 qq8)
                                         let qq10 := Real.log qq6
                                         let qq11 := HeckeWeil.Money.scale 4108288 qq10
                                         let qq12 : ℝ := Nat.cast (stride u)
                                         let qq13 : ℝ := Nat.cast u.dim
                                         let qq14 := Real.log (qq12 * qq13)
                                         let qq15 := HeckeWeil.Money.scale 4096 qq14
                                         let qq16 : ℝ := Nat.cast u.base.t
                                         let qq17 := qq16 * (qq12 * qq13)
                                         let qq18 := Real.log qq17
                                         let qq19 := HeckeWeil.Money.scale 4096 qq18
                                         let qq20 := Real.log qq5
                                         let qq21 := HeckeWeil.Money.scale 12288 qq20
                                         let qq22 := qq19 + qq21
                                         let qq23 := qq15 + qq22
                                         have qq24 := HeckeWeil.Money.payRight _ _ _ qq23 _ (HeckeWeil.Money.payRight _ _ _ qq11 _ qq9)
                                         let qq25 := HeckeWeil.Money.scale 4096 (Real.log qq13)
                                         let qq26 := Real.log qq16
                                         let qq27 := HeckeWeil.Money.scale 12288 qq26
                                         let qq28 := Real.log qq12
                                         let qq29 := HeckeWeil.Money.scale 819199995904 qq28
                                         let qq30 := qq25 + (qq27 + qq29)
                                         let qq31 := HeckeWeil.Money.scale 73447 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 819200073447 (Real.log 1) + qq30
                                         let qq32 := qq6 ^ 1003
                                         let qq33 := Real.log qq32
                                         let qq34 := HeckeWeil.Money.scale 4096 qq33
                                         let qq35 := qq32⁻¹
                                         let qq36 := Real.log qq35
                                         let qq37 := HeckeWeil.Money.scale 4096 qq36
                                         let qq38 := s * qq17
                                         let qq39 := Real.log qq38
                                         let qq40 := HeckeWeil.Money.scale 4096 qq39
                                         let qq41 := qq34 + (qq37 + qq40)
                                         let qq42 := HeckeWeil.Money.scale 4096 (Real.log s)
                                         let qq43 := qq35 * qq38
                                         let qq44 := Real.log qq43
                                         let qq45 := HeckeWeil.Money.scale 4096 qq44
                                         let qq46 := qq7 * qq43
                                         let qq47 := Real.log qq46
                                         let qq48 := HeckeWeil.Money.scale 4096 qq47
                                         let qq49 := qq45 + qq48
                                         let qq50 := qq42 + qq49
                                         let qq51 := qq41 + qq50
                                         let qq52 := HeckeWeil.Money.NormLemma.qp 3 0 * qq46
                                         let qq53 := Real.log qq52
                                         let qq54 := HeckeWeil.Money.scale 4096 qq53
                                         let qq55 := qq54 + (HeckeWeil.Money.scale 12288 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 73447 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
                                         let qq56 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * qq16
                                         let qq57 := Real.log qq56
                                         let qq58 := HeckeWeil.Money.scale 12288 qq57
                                         let qq59 := qq16 ^ HeckeWeil.Money.NormLemma.qp 0 99999999
                                         let qq60 := Real.log qq59
                                         let qq61 := HeckeWeil.Money.scale 819200000000 qq60
                                         let qq62 := qq58 + (qq61 + HeckeWeil.Money.scale 12288 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)))
                                         let qq63 := qq55 + qq62
                                         let qq64 := qq51 + qq63
                                         have qq65 := HeckeWeil.Money.payLeft _ _ _ qq64 _ (HeckeWeil.Money.payRight _ _ _ qq31 _ qq24)
                                         let qq66 := HeckeWeil.Money.scale 0 qq8
                                         let qq67 := HeckeWeil.Money.scale 12288 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq66
                                         have qq68 := HeckeWeil.Money.payLeft _ _ _ qq67 _ (HeckeWeil.Money.payLeaf 4108288 4096000 qq10)
                                         have qq69 := HeckeWeil.Money.payRight _ _ _ qq31 _ (HeckeWeil.Money.payRight _ _ _ qq23 _ qq68)
                                         let qq70 := qq31 + (qq23 + (HeckeWeil.Money.scale 8204288 qq10 + qq67)) + qq64
                                         have qq71 := HeckeWeil.Money.payScale 4096 1000 (qq31 + (qq23 + (qq11 + qq67)) + qq64) qq70 qq10 (HeckeWeil.Money.payLeft _ _ _ qq64 _ qq69)
                                         have qq72 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq65 qq71 (@HeckeWeil.Money.weakenEq qq8 _ (@HeckeWeil.Money.DB.powLog qq6 1000))
                                         have qq73 := HeckeWeil.Money.payRight _ _ _ qq31 _ (@HeckeWeil.Money.payRight 4108288 _ _ qq23 qq10 (@HeckeWeil.Money.payLeft 4108288 _ _ qq67 qq10 (@HeckeWeil.Money.payLeaf 4096000 4108288 qq10)))
                                         let qq74 := HeckeWeil.Money.scale 4096000 qq10
                                         let qq75 := qq23 + (qq74 + qq67)
                                         let qq76 := qq31 + qq75
                                         have qq77 := HeckeWeil.Money.payScale 4096 1003 (qq76 + qq64) qq70 qq10 (HeckeWeil.Money.payLeft _ _ _ qq64 _ qq73)
                                         have qq78 := HeckeWeil.Money.payLeft _ _ _ qq63 _ (@HeckeWeil.Money.payLeft 4096 qq41 _ qq50 qq33 (@HeckeWeil.Money.payLeft 4096 qq34 _ _ qq33 (@HeckeWeil.Money.payLeaf 4096 4096 qq33)))
                                         have qq79 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq77 (HeckeWeil.Money.payRight _ _ _ qq76 _ qq78) (@HeckeWeil.Money.flipEq qq33 _ (@HeckeWeil.Money.DB.powLog qq6 1003))
                                         have qq80 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8192 qq33) _ (@HeckeWeil.Money.payLeft 4096 _ qq37 qq40 qq36 (@HeckeWeil.Money.payLeaf 0 4096 qq36))
                                         have qq81 := HeckeWeil.Money.payLeft _ _ _ qq63 _ (HeckeWeil.Money.payLeft _ _ _ qq50 _ qq80)
                                         let qq82 := HeckeWeil.Money.scale 0 qq36
                                         let qq83 := qq82 + qq40
                                         have qq84 := HeckeWeil.Money.payLeft 4096 qq34 (HeckeWeil.Money.scale 8192 qq33) qq83 qq33 (HeckeWeil.Money.payLeaf 4096 4096 qq33)
                                         have qq85 := HeckeWeil.Money.payLeft _ _ _ qq63 _ (HeckeWeil.Money.payLeft _ _ _ qq50 _ qq84)
                                         have qq86 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq76 _ qq85)
                                         have qq87 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq76 _ qq81) qq86 (@HeckeWeil.Money.weakenEq qq36 _ (@Real.log_inv qq32))
                                         have qq88 := HeckeWeil.Money.payLeaf 819200073447 819200012288 (Real.log 1)
                                         have qq89 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 73447 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq88
                                         have qq90 := HeckeWeil.Money.payLeft _ _ _ qq75 _ (HeckeWeil.Money.payLeft _ _ _ qq30 _ qq89)
                                         let qq91 := qq34 + qq83
                                         let qq92 := qq91 + qq50
                                         let qq93 := qq92 + qq63
                                         have qq94 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 819200012288 _) (HeckeWeil.Money.payLeft _ _ _ qq93 _ qq90) (HeckeWeil.Money.flipEq _ _ Real.log_one)
                                         have qq95 := HeckeWeil.Money.payLeaf 57063 16384 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                         have qq96 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1638400077543 (Real.log 1)) _ qq95
                                         have qq97 := HeckeWeil.Money.payLeft _ _ _ qq75 _ (HeckeWeil.Money.payLeft _ _ _ qq30 _ qq96)
                                         let qq98 := HeckeWeil.Money.scale 57063 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1638400077543 (Real.log 1) + qq30
                                         let qq99 := qq98 + qq75
                                         have qq100 := HeckeWeil.Money.payScale 8192 2 (qq99 + qq93) (HeckeWeil.Money.scale 73447 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1638400077543
                                           (Real.log 1) + qq30 + qq75 + qq93) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq93 _ qq97)
                                         have qq101 := HeckeWeil.Money.payLeaf 1638400077543 8192 (Real.log 1)
                                         have qq102 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 73447 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq101
                                         have qq103 := HeckeWeil.Money.payLeft _ _ _ qq75 _ (HeckeWeil.Money.payLeft _ _ _ qq30 _ qq102)
                                         have qq104 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq100 (HeckeWeil.Money.payLeft _ _ _ qq93 _ qq103)
                                         have qq105 := HeckeWeil.Money.payLeaf 12288 8192 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                         have qq106 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 73447 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq105
                                         have qq107 := HeckeWeil.Money.payLeft _ _ _ qq62 _ (HeckeWeil.Money.payRight _ _ _ qq54 _ qq106)
                                         have qq108 := HeckeWeil.Money.payRight _ _ _ qq99 _ (HeckeWeil.Money.payRight _ _ _ qq92 _ qq107)
                                         have qq109 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq104 qq108 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl))
                                         have qq110 := HeckeWeil.Money.stepLL _ _ _ qq87 (HeckeWeil.Money.stepLL _ _ _ qq94 qq109)
                                         have qq111 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq72 qq79) qq110
                                         have qq112 := HeckeWeil.Money.payLeaf 0 12288 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                         have qq113 := HeckeWeil.Money.payRight _ _ _ qq58 _ (HeckeWeil.Money.payRight _ _ _ qq61 _ qq112)
                                         let qq114 := qq54 + (HeckeWeil.Money.scale 8192 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 73447 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
                                         have qq115 := HeckeWeil.Money.payRight _ _ _ qq92 _ (HeckeWeil.Money.payRight _ _ _ qq114 _ qq113)
                                         let qq116 := qq92 + (qq114 + (qq58 + (qq61 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)))))
                                         have qq117 := HeckeWeil.Money.payScale 12288 1 (qq99 + qq116) (qq99 + (qq92 + (qq114 + qq62))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ qq99 _ qq115)
                                         have qq118 := HeckeWeil.Money.payLeaf 8192 12288 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                         have qq119 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 73447 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq118
                                         have qq120 := HeckeWeil.Money.payLeft _ _ _ qq62 _ (HeckeWeil.Money.payRight _ _ _ qq54 _ qq119)
                                         have qq121 := HeckeWeil.Money.payRight _ _ _ qq99 _ (HeckeWeil.Money.payRight _ _ _ qq92 _ qq120)
                                         have qq122 := HeckeWeil.Money.payRight _ _ _ qq23 _ (@HeckeWeil.Money.payRight 12288 qq67 _ qq74 _ (@HeckeWeil.Money.payLeft 12288 _ _ qq66 _ (@HeckeWeil.Money.payLeaf 12288 12288 _)))
                                         have qq123 := HeckeWeil.Money.payLeft _ _ _ qq116 _ (HeckeWeil.Money.payRight _ _ _ qq98 _ qq122)
                                         have qq124 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq117 qq121) qq123 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl))
                                         have qq125 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ (HeckeWeil.Money.payLeaf 0 819200000000 qq60)
                                         have qq126 := HeckeWeil.Money.payRight _ _ _ qq114 _ (HeckeWeil.Money.payRight _ _ _ qq58 _ qq125)
                                         let qq127 := qq74 + (HeckeWeil.Money.scale 24576 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq66)
                                         let qq128 := qq23 + qq127
                                         let qq129 := qq98 + qq128
                                         have qq130 := HeckeWeil.Money.payRight _ _ _ qq129 _ (HeckeWeil.Money.payRight _ _ _ qq92 _ qq126)
                                         let qq131 := HeckeWeil.Money.scale 0 qq60
                                         let qq132 := qq131 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                         let qq133 := qq58 + qq132
                                         let qq134 := qq92 + (qq114 + qq133)
                                         let qq135 := qq129 + qq134
                                         have qq136 := HeckeWeil.Money.payScale 8192 100000000 qq135 (qq129 + qq116) qq60 qq130
                                         have qq137 := HeckeWeil.Money.payLeft _ _ _ qq29 _ (HeckeWeil.Money.payLeaf 12288 8192 qq26)
                                         have qq138 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 57063 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1638400077543 (Real.log 1)) _
                                           (HeckeWeil.Money.payRight _ _ _ qq25 _ qq137)
                                         have qq139 := HeckeWeil.Money.payLeft _ _ _ qq134 _ (HeckeWeil.Money.payLeft _ _ _ qq128 _ qq138)
                                         let qq140 := HeckeWeil.Money.scale 20480 qq26
                                         let qq141 := HeckeWeil.Money.scale 57063 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1638400077543 (Real.log 1) + (qq25 + (qq140 + qq29))
                                         let qq142 := qq141 + qq128
                                         have qq143 := HeckeWeil.Money.payScale 8192 1 qq135 (qq142 + qq134) qq26 qq139
                                         have qq144 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr qq16)
                                         have qq145 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.rpQ _ 0 99999999 qq144)
                                         have qq146 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq136 qq143 qq145
                                         have qq147 := HeckeWeil.Money.payRight _ _ _ qq92 _ (@HeckeWeil.Money.payLeft 4096 _ qq114 qq133 qq53 (@HeckeWeil.Money.payLeft 4096 _ qq54 _ qq53 (@HeckeWeil.Money.payLeaf 0 4096 qq53)))
                                         have qq148 := HeckeWeil.Money.payLeaf 8192 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                         have qq149 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 73447 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq148
                                         let qq150 := HeckeWeil.Money.scale 0 qq53
                                         have qq151 := HeckeWeil.Money.payLeft _ _ _ qq133 _ (HeckeWeil.Money.payRight _ _ _ qq150 _ qq149)
                                         have qq152 := HeckeWeil.Money.payRight _ _ _ qq142 _ (HeckeWeil.Money.payRight _ _ _ qq92 _ qq151)
                                         have qq153 := HeckeWeil.Money.payRight _ _ _ qq42 _ (@HeckeWeil.Money.payRight 4096 qq48 _ qq45 qq47 (@HeckeWeil.Money.payLeaf 4096 4096 qq47))
                                         let qq154 := qq150 + (HeckeWeil.Money.scale 12288 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 73447 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) + qq133
                                         have qq155 := HeckeWeil.Money.payLeft _ _ _ qq154 _ (HeckeWeil.Money.payRight _ _ _ qq91 _ qq153)
                                         have qq156 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq152 (HeckeWeil.Money.payRight _ _ _ qq142 _ qq155)
                                         have qq157 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr qq13)
                                         have qq158 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.nmul 2 u.dim) qq157
                                         have qq159 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq158 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.nmul _ _) (@HeckeWeil.Money.NormLemma.ticomm qq12 qq16))
                                         have qq160 := HeckeWeil.Money.NormLemma.tiass (HeckeWeil.Money.NormLemma.qp 1 0) qq13 (qq16 * qq12)
                                         have qq161 := HeckeWeil.Money.NormLemma.rr (HeckeWeil.Money.NormLemma.qp 1 0)
                                         have qq162 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq161 (@HeckeWeil.Money.NormLemma.tr _ _ qq17 (@HeckeWeil.Money.NormLemma.ticomm qq13 _)
                                           (@HeckeWeil.Money.NormLemma.tiass qq16 qq12 qq13))
                                         have qq163 := HeckeWeil.Money.NormLemma.tr _ _ _ qq159 (HeckeWeil.Money.NormLemma.tr _ _ _ qq160 qq162)
                                         have qq164 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast qq2 * Nat.cast (stride u * ParamV.t u)) _ (HeckeWeil.Money.Translate.nmul qq2 (seedBitsV u)) qq163
                                         have qq165 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ qq6 (@HeckeWeil.Money.NormLemma.co₂ _ qq5 qq5 _ _ (@HeckeWeil.Money.NormLemma.rr qq5)
                                           (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm qq5 _)) (HeckeWeil.Money.NormLemma.qp_nat 1002)
                                         have qq166 := HeckeWeil.Money.NormLemma.tr _ _ _ qq165 (HeckeWeil.Money.NormLemma.rpnat qq6 1002)
                                         have qq167 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (qq5 * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 1003)))) _ (HeckeWeil.Money.Translate.rpowN (L u) 1003) qq166
                                         have qq168 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr s) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq167)
                                         have qq169 := HeckeWeil.Money.NormLemma.tr _ _ _ qq168 (HeckeWeil.Money.NormLemma.ticomm s qq35)
                                         have qq170 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv s (L u ^ 1003)) qq169
                                         have qq171 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) qq170
                                         have qq172 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ qq6 (@HeckeWeil.Money.NormLemma.co₂ _ qq5 qq5 _ _ (@HeckeWeil.Money.NormLemma.rr qq5)
                                           (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm qq5 _)) (HeckeWeil.Money.NormLemma.qp_nat 999)
                                         have qq173 := HeckeWeil.Money.NormLemma.tr _ _ _ qq172 (HeckeWeil.Money.NormLemma.rpnat qq6 999)
                                         have qq174 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (qq5 * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 1000)))) _ (HeckeWeil.Money.Translate.rpowN (L u) 1000) qq173
                                         have qq175 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq171 qq174
                                         have qq176 := HeckeWeil.Money.NormLemma.tr _ _ _ qq175 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ _ qq7) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ qq161
                                           (@HeckeWeil.Money.NormLemma.ticomm _ qq7)))
                                         have qq177 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq164 qq176
                                         have qq178 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq161 (@HeckeWeil.Money.NormLemma.tr _ _ qq46 (@HeckeWeil.Money.NormLemma.tiass qq7 _ qq17)
                                           (@HeckeWeil.Money.NormLemma.co₂ _ qq7 qq7 _ qq43 (@HeckeWeil.Money.NormLemma.rr qq7) (@HeckeWeil.Money.NormLemma.tiass qq35 s qq17)))
                                         have qq179 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ _ qq17) qq178
                                         have qq180 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm qq17 _) qq179
                                         have qq181 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq161 qq180
                                         have qq182 := HeckeWeil.Money.NormLemma.tr _ _ _ qq181 (@HeckeWeil.Money.NormLemma.tr _ _ qq52 (@HeckeWeil.Money.NormLemma.tiass' _ _ qq46) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ qq46 qq46
                                           (@HeckeWeil.Money.NormLemma.qp_mul 1 0 1 0 3 0 rfl) (@HeckeWeil.Money.NormLemma.rr qq46)))
                                         have qq183 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ qq17 _) qq182
                                         have qq184 := HeckeWeil.Money.Translate.r_le qq4 _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ qq177 qq183) (HeckeWeil.Money.NormLemma.rr s)
                                         have qq190 := HeckeWeil.Money.payRight _ _ _ qq141 _ (@HeckeWeil.Money.payLeft 4096 _ qq23 qq127 qq14 (@HeckeWeil.Money.payLeft 4096 _ qq15 qq22 qq14 (@HeckeWeil.Money.payLeaf 0 4096 qq14)))
                                         let qq191 := qq91 + (qq42 + (qq45 + HeckeWeil.Money.scale 8192 qq47)) + qq154
                                         have qq192 := HeckeWeil.Money.payRight _ _ _ qq140 _ (HeckeWeil.Money.payLeaf 819199995904 4096 qq28)
                                         have qq193 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 57063 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1638400077543 (Real.log 1)) _
                                           (HeckeWeil.Money.payRight _ _ _ qq25 _ qq192)
                                         let qq194 := HeckeWeil.Money.scale 0 qq14
                                         let qq195 := qq194 + qq22 + qq127
                                         have qq196 := HeckeWeil.Money.payLeft _ _ _ qq191 _ (HeckeWeil.Money.payLeft _ _ _ qq195 _ qq193)
                                         have qq197 := HeckeWeil.Money.payLeaf 4096 4096 (Real.log qq13)
                                         let qq198 := HeckeWeil.Money.scale 819200000000 qq28
                                         let qq199 := qq140 + qq198
                                         have qq200 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 57063 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1638400077543 (Real.log 1)) _
                                           (HeckeWeil.Money.payLeft _ _ _ qq199 _ qq197)
                                         have qq201 := HeckeWeil.Money.payLeft _ _ _ qq191 _ (HeckeWeil.Money.payLeft _ _ _ qq195 _ qq200)
                                         have qq202 := HeckeWeil.Money.Translate.n_le _ _ 1 _ (HeckeWeil.Money.NormLemma.qp_nat 0) (HeckeWeil.Money.NormLemma.rr qq12)
                                         have qq203 := HeckeWeil.Money.Translate.yes _ _ qq202 (And.left (stride_bounds u))
                                         have qq204 := HeckeWeil.Money.stepTL _ _ _ HeckeWeil.Money.DB.onePos qq203
                                         have qq205 := HeckeWeil.Money.Translate.n_le _ _ 1 _ (HeckeWeil.Money.NormLemma.qp_nat 0) (HeckeWeil.Money.NormLemma.rr qq13)
                                         have qq206 := HeckeWeil.Money.Translate.yes _ _ qq205 (And.left (dim_bounds u))
                                         have qq207 := HeckeWeil.Money.stepTL _ _ _ HeckeWeil.Money.DB.onePos qq206
                                         have qq208 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ qq204 qq207)
                                         have qq209 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq191 _ qq190) (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq196 qq201) (HeckeWeil.Money.weakenEq _ _ qq208)
                                         have qq210 := HeckeWeil.Money.payLeft _ _ _ qq127 _ (@HeckeWeil.Money.payRight 4096 _ qq22 qq194 qq18 (@HeckeWeil.Money.payLeft 4096 _ qq19 qq21 qq18 (@HeckeWeil.Money.payLeaf 0 4096 qq18)))
                                         let qq211 := HeckeWeil.Money.scale 8192 (Real.log qq13)
                                         have qq212 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 57063 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1638400077543 (Real.log 1) + (qq211 + qq199)) _ qq210
                                         have qq213 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 57063 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1638400077543 (Real.log 1)) _
                                           (@HeckeWeil.Money.payRight 4096 qq199 _ qq211 qq26 (@HeckeWeil.Money.payLeft 4096 qq140 _ qq198 qq26 (@HeckeWeil.Money.payLeaf 20480 4096 qq26)))
                                         let qq214 := HeckeWeil.Money.scale 0 qq18 + qq21
                                         have qq215 := HeckeWeil.Money.payLeft _ _ _ (qq194 + qq214 + qq127) _ qq213
                                         let qq216 := HeckeWeil.Money.scale 57063 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1638400077543 (Real.log 1) + (qq211 + (HeckeWeil.Money.scale 24576 qq26 + qq198))
                                         have qq217 := HeckeWeil.Money.payRight _ _ _ qq216 _ (@HeckeWeil.Money.payLeft 4096 _ _ qq127 qq14 (@HeckeWeil.Money.payLeft 4096 qq194 qq15 qq214 qq14 (@HeckeWeil.Money.payLeaf 0 4096 qq14)))
                                         have qq218 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq191 _ qq215) (HeckeWeil.Money.payLeft _ _ _ qq191 _ qq217)
                                         have qq219 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                         have qq220 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                           (@HeckeWeil.Money.NormLemma.qp_nat 9) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                           (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                         have qq221 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq220
                                         have qq222 := HeckeWeil.Money.NormLemma.tr _ _ _ qq221 (@HeckeWeil.Money.NormLemma.ti1' _)
                                         have qq223 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) qq222
                                         have qq224 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ qq223) (HeckeWeil.Money.NormLemma.rr qq16)
                                         have qq225 := HeckeWeil.Money.Translate.yes _ _ qq224 (Param.t_big u.base)
                                         have qq226 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) qq225
                                         have qq227 := HeckeWeil.Money.DB.mulPP _ _ qq226 (HeckeWeil.Money.DB.mulPP _ _ qq204 qq207)
                                         have qq228 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq227)
                                         have qq229 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq191 _ qq212) qq218 qq228
                                         have qq230 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 24576 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 0 4096 qq8)
                                         let qq231 := qq15 + qq214
                                         have qq232 := HeckeWeil.Money.payRight _ _ _ qq231 _ (HeckeWeil.Money.payRight _ _ _ qq74 _ qq230)
                                         have qq233 := HeckeWeil.Money.payLeft _ _ _ (qq92 + qq154) _ (HeckeWeil.Money.payRight _ _ _ qq216 _ qq232)
                                         have qq234 := HeckeWeil.Money.payRight _ _ _ qq42 _ (@HeckeWeil.Money.payLeft 4096 qq45 _ qq48 qq44 (@HeckeWeil.Money.payLeaf 4096 4096 qq44))
                                         have qq235 := HeckeWeil.Money.payLeft _ _ _ qq154 _ (HeckeWeil.Money.payRight _ _ _ qq91 _ qq234)
                                         let qq236 := HeckeWeil.Money.scale 4096 qq8
                                         let qq237 := qq74 + (HeckeWeil.Money.scale 24576 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq236)
                                         let qq238 := qq216 + (qq231 + qq237)
                                         have qq239 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq233 (HeckeWeil.Money.payRight _ _ _ qq238 _ qq235)
                                         have qq244 := fun (qq240 : 0 < qq52) => have qq243 := (fun (qq241 : qq46 ≤ 0) => have qq242 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 3 0 qq46) qq241 :);
                                           (HeckeWeil.Money.absurdLe _ _ qq242 qq240 :) :); (HeckeWeil.Money.refuteLe _ _ qq243 :)
                                         let qq249 := HeckeWeil.Money.scale 8192 qq44 + qq48
                                         have qq250 := HeckeWeil.Money.payLeft _ _ _ (qq42 + qq249) _ (@HeckeWeil.Money.payRight 4096 _ qq83 qq34 qq39 (@HeckeWeil.Money.payRight 4096 _ qq40 qq82 qq39 (@HeckeWeil.Money.payLeaf 0 4096 qq39)))
                                         have qq251 := HeckeWeil.Money.payRight _ _ _ qq238 _ (HeckeWeil.Money.payLeft _ _ _ qq154 _ qq250)
                                         have qq252 := HeckeWeil.Money.payLeft _ _ _ qq249 _ (HeckeWeil.Money.payLeaf 4096 4096 (Real.log s))
                                         let qq253 := HeckeWeil.Money.scale 0 qq39
                                         let qq254 := qq34 + (qq82 + qq253)
                                         have qq255 := HeckeWeil.Money.payLeft _ _ _ qq154 _ (HeckeWeil.Money.payRight _ _ _ qq254 _ qq252)
                                         have qq256 := HeckeWeil.Money.payLeft _ _ _ qq21 _ (HeckeWeil.Money.payLeaf 0 4096 qq18)
                                         have qq257 := HeckeWeil.Money.payLeft _ _ _ qq237 _ (HeckeWeil.Money.payRight _ _ _ qq15 _ qq256)
                                         have qq258 := HeckeWeil.Money.payLeft _ _ _ (qq254 + (HeckeWeil.Money.scale 8192 (Real.log s) + qq249) + qq154) _ (HeckeWeil.Money.payRight _ _ _ qq216 _ qq257)
                                         have qq259 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq238 _ qq255) qq258
                                         have qq260 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq251 qq259 (@HeckeWeil.Money.weakenEq qq39 _ (@HeckeWeil.Money.DB.mulLogP s qq17 (@HeckeWeil.Money.DB.mulPP s qq17 hs qq227)))
                                         have qq261 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8192 (Real.log s)) _ (@HeckeWeil.Money.payLeft 4096 qq45 _ qq48 qq44 (@HeckeWeil.Money.payLeaf 4096 4096 qq44))
                                         have qq262 := HeckeWeil.Money.payLeft _ _ _ qq154 _ (HeckeWeil.Money.payRight _ _ _ qq254 _ qq261)
                                         let qq263 := qq216 + (qq23 + qq237)
                                         have qq264 := HeckeWeil.Money.payLeft _ _ _ qq253 _ (HeckeWeil.Money.payLeaf 0 4096 qq36)
                                         have qq265 := HeckeWeil.Money.payRight 4096 (qq82 + qq253) (qq37 + qq253) qq34 qq36 qq264
                                         let qq266 := HeckeWeil.Money.scale 8192 (Real.log s) + qq49
                                         have qq267 := HeckeWeil.Money.payLeft _ _ _ qq154 _ (HeckeWeil.Money.payLeft _ _ _ qq266 _ qq265)
                                         have qq268 := HeckeWeil.Money.payRight _ _ _ qq37 _ (HeckeWeil.Money.payLeaf 0 4096 qq39)
                                         have qq269 := HeckeWeil.Money.payRight 4096 (qq37 + qq253) (qq37 + qq40) qq34 qq39 qq268
                                         have qq270 := HeckeWeil.Money.payLeft _ _ _ qq154 _ (HeckeWeil.Money.payLeft _ _ _ qq266 _ qq269)
                                         have qq271 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq263 _ qq267) (HeckeWeil.Money.payRight _ _ _ qq263 _ qq270)
                                         have qq277 := fun (qq272 : 0 < qq46) (qq273 : 0 ≤ qq7) => have qq276 := (fun (qq274 : qq43 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ qq273 qq274) qq272 :);
                                           (HeckeWeil.Money.refuteLe _ _ qq276 :)
                                         have qq281 := HeckeWeil.Money.payLeaf 12288 12288 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                                         have qq282 := HeckeWeil.Money.payRight _ _ _ qq74 _ (HeckeWeil.Money.payLeft _ _ _ qq236 _ qq281)
                                         let qq283 := qq15 + (qq19 + HeckeWeil.Money.scale 0 qq20)
                                         have qq284 := HeckeWeil.Money.payRight _ _ _ qq216 _ (HeckeWeil.Money.payRight _ _ _ qq283 _ qq282)
                                         let qq285 := qq41 + qq266
                                         let qq286 := qq285 + qq154
                                         have qq287 := HeckeWeil.Money.payLeft _ _ _ qq237 _ (@HeckeWeil.Money.payRight 12288 _ qq22 qq15 qq20 (@HeckeWeil.Money.payRight 12288 _ qq21 qq19 qq20 (@HeckeWeil.Money.payLeaf 0 12288 qq20)))
                                         have qq288 := HeckeWeil.Money.payLeft _ _ _ qq286 _ (HeckeWeil.Money.payRight _ _ _ qq216 _ qq287)
                                         have qq289 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq286 _ qq284) qq288
                                         let qq290 := HeckeWeil.Money.scale 12288 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq236
                                         have qq291 := HeckeWeil.Money.payLeft _ _ _ qq290 _ (HeckeWeil.Money.payLeaf 4096000 12288 qq10)
                                         have qq292 := HeckeWeil.Money.payRight _ _ _ qq216 _ (HeckeWeil.Money.payRight _ _ _ qq283 _ qq291)
                                         have qq297 := fun (qq293 : 0 < qq32) => have qq296 := (fun (qq294 : qq6 ≤ 0) => have qq295 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.oddSame qq6 501) qq294 :);
                                           (HeckeWeil.Money.absurdLe _ _ qq295 qq293 :) :); (HeckeWeil.Money.refuteLe _ _ qq296 :)
                                         have qq302 := fun (qq298 : 0 < qq35) => have qq301 := (fun (qq299 : qq32 ≤ 0) => have qq300 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.invSame qq32) qq299 :);
                                           (HeckeWeil.Money.absurdLe _ _ qq300 qq298 :) :); (HeckeWeil.Money.refuteLe _ _ qq301 :)
                                         have qq308 := fun (qq303 : 0 < qq43) (qq304 : 0 ≤ qq38) => have qq307 := (fun (qq305 : qq35 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ qq305 qq304) qq303 :);
                                           (HeckeWeil.Money.refuteLe _ _ qq307 :)
                                         have qq309 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr qq12)
                                         have qq310 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr qq13)
                                         have qq311 := HeckeWeil.Money.DB.mulNN _ _ qq144 (HeckeWeil.Money.DB.mulNN _ _ qq309 qq310)
                                         have qq312 := HeckeWeil.Money.DB.mulNN _ _ (HeckeWeil.Money.relax _ _ hs) qq311
                                         have qq317 := HeckeWeil.Money.payLeaf 61159 12288 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                         have qq318 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 12288 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq317
                                         have qq319 := HeckeWeil.Money.payLeft _ _ _ qq133 _ (HeckeWeil.Money.payRight _ _ _ qq150 _ qq318)
                                         let qq320 := qq211 + (qq27 + qq198)
                                         let qq321 := qq11 + qq290
                                         let qq322 := qq283 + qq321
                                         let qq323 := HeckeWeil.Money.scale 57063 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1638400077543 (Real.log 1) + qq320 + qq322
                                         have qq324 := HeckeWeil.Money.payRight _ _ _ qq323 _ (HeckeWeil.Money.payRight _ _ _ qq285 _ qq319)
                                         have qq325 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 57063 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1638400077543 (Real.log 1)) _
                                           (@HeckeWeil.Money.payRight 12288 _ _ qq211 qq26 (@HeckeWeil.Money.payLeft 12288 qq27 _ qq198 qq26 (@HeckeWeil.Money.payLeaf 12288 12288 qq26)))
                                         have qq326 := HeckeWeil.Money.payLeft _ _ _ qq286 _ (HeckeWeil.Money.payLeft _ _ _ qq322 _ qq325)
                                         let qq327 := qq150 + (HeckeWeil.Money.scale 12288 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 61159 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
                                         have qq328 := HeckeWeil.Money.payRight _ _ _ qq327 _ (@HeckeWeil.Money.payLeft 12288 qq58 _ qq132 qq57 (@HeckeWeil.Money.payLeaf 12288 12288 qq57))
                                         have qq329 := HeckeWeil.Money.payRight _ _ _ qq323 _ (HeckeWeil.Money.payRight _ _ _ qq285 _ qq328)
                                         let qq331 := HeckeWeil.Money.scale 1 qq6
                                         let qq332 := HeckeWeil.Money.scale 100 qq5
                                         let qq334 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ qq16)
                                         let qq338 := HeckeWeil.Money.scale 0 qq6
                                         let qq339 := HeckeWeil.Money.scale 100 qq56
                                         let qq340 := qq339 + HeckeWeil.Money.scale 100 qq334
                                         let qq341 := qq332 + qq338 + qq340
                                         have qq342 := HeckeWeil.Money.payScale 1 1 qq341 (qq332 + qq331 + qq340) qq6 (@HeckeWeil.Money.payLeft 1 _ _ _ qq6 (@HeckeWeil.Money.payRight 1 _ qq331 qq332 qq6 (@HeckeWeil.Money.payLeaf 0 1 qq6)))
                                         let qq343 := HeckeWeil.Money.scale 200 qq5 + qq338
                                         have qq344 := HeckeWeil.Money.payScale 1 100 qq341 (qq343 + qq340) qq5 (@HeckeWeil.Money.payLeft 100 _ _ qq340 qq5 (@HeckeWeil.Money.payLeft 100 qq332 _ qq338 qq5
                                           (@HeckeWeil.Money.payLeaf 100 100 qq5)))
                                         have qq346 := HeckeWeil.Money.payRight _ _ _ qq339 _ (HeckeWeil.Money.payLeaf 0 100 qq334)
                                         let qq347 := HeckeWeil.Money.scale 0 qq334
                                         have qq348 := HeckeWeil.Money.payLeft _ _ _ qq347 _ (HeckeWeil.Money.payLeaf 100 100 qq56)
                                         let qq350 := HeckeWeil.Money.scale 200 qq56 + qq347
                                         have qq351 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 qq5) _ (HeckeWeil.Money.payLeaf 0 1 qq6)
                                         have qq357 := fun (qq330 : qq331 = qq332) (qq333 : qq334 = qq56) (qq335 : 0 < qq6) (qq336 : qq5 ≤ qq334) => have qq345 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq342 qq344
                                           (HeckeWeil.Money.weakenEq _ _ qq330) :); have qq349 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq343 _ qq346) (HeckeWeil.Money.payRight _ _ _ qq343 _ qq348)
                                           (HeckeWeil.Money.weakenEq _ _ qq333) :); have qq352 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payZero 1 (qq343 + qq350)) (HeckeWeil.Money.payLeft _ _ _ qq350 _ qq351) qq335 :);
                                           have qq353 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 100 _ _ _ qq5 (@HeckeWeil.Money.payLeft 100 qq332 _ qq331 qq5 (@HeckeWeil.Money.payLeaf 100 100 qq5)))
                                           (@HeckeWeil.Money.payRight 100 _ qq340 _ qq334 qq346) qq336 :); have qq356 := (fun (qq337 : qq56 ≤ 0) => have qq354 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 100 _ _ _ qq56 _
                                           (@HeckeWeil.Money.payRight 100 _ qq350 _ qq56 qq348) (@HeckeWeil.Money.payZero 100 _) qq337) qq353 :); have qq355 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq345 qq349)
                                           (HeckeWeil.Money.stepTL _ _ _ qq352 qq354) :); (HeckeWeil.Money.crash _ qq355 :) :); (HeckeWeil.Money.refuteLe _ _ qq356 :)
                                         have qq358 := HeckeWeil.Money.NormLemma.ticomm qq16 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                         have qq359 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                         have qq360 := HeckeWeil.Money.DB.rpPos _ qq16 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                         have qq361 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u.base))
                                         have qq362 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _)
                                           (@HeckeWeil.Money.NormLemma.co₂ _ _ _ qq16 qq16 (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr qq16)))
                                         have qq363 := HeckeWeil.Money.Translate.n_eq _ _ _ _ qq361 qq362
                                         have qq364 := HeckeWeil.Money.Translate.yes _ _ qq363 (Param.r_eq u.base)
                                         have qq365 := HeckeWeil.Money.stepTL _ _ _ qq360 (HeckeWeil.Money.flipEq _ _ qq364)
                                         have qq366 := HeckeWeil.Money.DB.logPosLe _ _ qq365 (HeckeWeil.Money.weakenEq _ _ qq364)
                                         have qq370 := HeckeWeil.Money.payLeaf 0 57063 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                         have qq371 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1638400077543 (Real.log 1)) _ qq370
                                         have qq372 := HeckeWeil.Money.payLeft _ _ _ qq322 _ (HeckeWeil.Money.payLeft _ _ _ qq320 _ qq371)
                                         let qq373 := HeckeWeil.Money.scale 24576 qq57
                                         let qq374 := qq285 + (qq327 + (qq373 + qq132))
                                         let qq375 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1638400077543 (Real.log 1) + qq320 + qq322
                                         let qq376 := qq375 + qq374
                                         have qq377 := HeckeWeil.Money.payScale 3 19021 qq376 (qq323 + qq374) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq374 _ qq372)
                                         have qq378 := HeckeWeil.Money.payRight _ _ _ qq285 _ (@HeckeWeil.Money.payRight 12288 _ _ qq327 _ (@HeckeWeil.Money.payRight 12288 qq132 _ qq373 _
                                           (@HeckeWeil.Money.payRight 12288 _ _ qq131 _ qq112)))
                                         let qq379 := qq131 + HeckeWeil.Money.scale 12288 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                         let qq380 := qq373 + qq379
                                         let qq381 := qq327 + qq380
                                         have qq382 := HeckeWeil.Money.payScale 3 4096 qq376 (qq375 + (qq285 + qq381)) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ qq375 _ qq378)
                                         have qq383 := HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
                                         have qq384 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq377 qq382 qq383
                                         have qq385 := HeckeWeil.Money.payLeft _ _ _ qq49 _ (HeckeWeil.Money.payLeaf 4096 4096 (Real.log s))
                                         have qq386 := HeckeWeil.Money.payLeft _ _ _ qq381 _ (HeckeWeil.Money.payRight _ _ _ qq41 _ qq385)
                                         have qq387 := HeckeWeil.Money.payRight _ _ _ qq51 _ (@HeckeWeil.Money.payLeft 4096 qq327 _ qq380 qq53 (@HeckeWeil.Money.payLeft 4096 qq150 qq54 _ qq53 (@HeckeWeil.Money.payLeaf 0 4096 qq53)))
                                         have qq390 := HeckeWeil.Money.payLeaf 0 61159 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                         have qq391 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 12288 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq390
                                         have qq392 := HeckeWeil.Money.payLeft _ _ _ qq380 _ (HeckeWeil.Money.payRight _ _ _ qq54 _ qq391)
                                         have qq393 := HeckeWeil.Money.payRight _ _ _ qq375 _ (HeckeWeil.Money.payRight _ _ _ qq51 _ qq392)
                                         have qq394 := HeckeWeil.Money.payLeaf 1638400077543 61159 (Real.log 1)
                                         have qq395 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq394
                                         have qq396 := HeckeWeil.Money.payLeft _ _ _ qq322 _ (HeckeWeil.Money.payLeft _ _ _ qq320 _ qq395)
                                         let qq397 := qq54 + (HeckeWeil.Money.scale 12288 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
                                         have qq398 := HeckeWeil.Money.payLeft _ _ _ (qq51 + (qq397 + qq380)) _ qq396
                                         have qq399 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                         have qq405 := fun (qq400 : 0 < qq56) (qq401 : 0 ≤ qq16) => have qq404 := (fun (qq402 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => HeckeWeil.Money.absurdLe _ _
                                           (HeckeWeil.Money.DB.mulBN _ _ qq402 qq401) qq400 :); (HeckeWeil.Money.refuteLe _ _ qq404 :)
                                         have qq414 := fun (qq406 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq407 : HeckeWeil.Money.scale 10000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have qq409 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3068 6931 _ _ _
                                           (@HeckeWeil.Money.payLeft 21264308 _ _ _ _ (@HeckeWeil.Money.payLeaf 10000 21264308 _))) (@HeckeWeil.Money.payScale 3068 10000 _ _ _ (@HeckeWeil.Money.payRight 30680000 _ _ _ _
                                           (@HeckeWeil.Money.payLeaf 30690000 30680000 _))) qq406 :); have qq410 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3069 10000 _ _ _ (@HeckeWeil.Money.payRight 30690000 _ _ _ _
                                           (@HeckeWeil.Money.payLeaf 30680000 30690000 _))) (@HeckeWeil.Money.payScale 3069 6932 _ _ _ (@HeckeWeil.Money.payLeft 21274308 _ _ _ _ (@HeckeWeil.Money.payLeaf 10000 21274308 _))) qq407 :);
                                           have qq413 := (fun (qq408 : 1 ≤ Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) => have qq411 := (HeckeWeil.Money.stepTL _ _ _ qq410 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _
                                           (@HeckeWeil.Money.payLeft 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 21274308 10000 _)) (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30680000 10000 _)) qq408) :);
                                           (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ qq409 qq411) :) :); (HeckeWeil.Money.refuteLe _ _ qq413 :)
                                         have qq415 := HeckeWeil.Money.protectCut _ qq414 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                         have qq418 := HeckeWeil.Money.payRight _ _ _ qq51 _ (@HeckeWeil.Money.payRight 12288 _ qq380 qq397 qq57 (@HeckeWeil.Money.payLeft 12288 qq58 qq373 qq379 qq57
                                           (@HeckeWeil.Money.payLeaf 12288 12288 qq57)))
                                         let qq419 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1638400138702 (Real.log 1) + qq320
                                         have qq420 := HeckeWeil.Money.payRight _ _ _ (qq419 + qq322) _ qq418
                                         have qq421 := HeckeWeil.Money.payLeft _ _ _ qq321 _ (@HeckeWeil.Money.payRight 12288 _ qq22 qq15 qq20 (@HeckeWeil.Money.payRight 12288 _ qq21 qq19 qq20 (@HeckeWeil.Money.payLeaf 0 12288 qq20)))
                                         let qq422 := qq58 + qq379
                                         let qq423 := qq51 + (qq397 + qq422)
                                         have qq424 := HeckeWeil.Money.payLeft _ _ _ qq423 _ (HeckeWeil.Money.payRight _ _ _ qq419 _ qq421)
                                         have qq428 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 qq334) _ (HeckeWeil.Money.payLeaf 0 1 qq56)
                                         have qq429 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq5) _ qq428
                                         have qq430 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq56) _ (HeckeWeil.Money.payLeaf 1 1 qq334)
                                         have qq431 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq5) _ qq430
                                         have qq436 := fun (qq425 : qq334 = qq56) (qq426 : qq334 ≤ qq5) => have qq432 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq429 qq431 (HeckeWeil.Money.flipEq _ _ qq425) :); have qq435 := (fun
                                           (qq427 : qq5 < qq56) => have qq433 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ qq334 qq5 qq431 (@HeckeWeil.Money.payLeft 1 _ _ _ qq5 (@HeckeWeil.Money.payLeaf 1 1 qq5)) qq426)
                                           (@HeckeWeil.Money.payLt 0 _ _ _ qq5 qq56 (@HeckeWeil.Money.payLeft 1 _ _ _ qq5 (@HeckeWeil.Money.payLeaf 1 1 qq5)) qq429 qq427) :); (HeckeWeil.Money.crash _
                                           (HeckeWeil.Money.stepLT _ _ _ qq432 qq433) :) :); (HeckeWeil.Money.refuteLt _ _ qq435 :)
                                         have qq437 := HeckeWeil.Money.DB.logPosLe _ _ qq360 (HeckeWeil.Money.flipEq _ _ qq364)
                                         have qq438 := HeckeWeil.Money.protectCut _ qq436 (HeckeWeil.Money.DB.rpLog _ _ _ qq358 qq359) qq437
                                         have qq441 := HeckeWeil.Money.payLeaf 1638400065255 73447 (Real.log 1)
                                         have qq442 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq441
                                         let qq443 := qq23 + qq321
                                         have qq444 := HeckeWeil.Money.payLeft _ _ _ qq443 _ (HeckeWeil.Money.payLeft _ _ _ qq320 _ qq442)
                                         have qq445 := HeckeWeil.Money.payLeaf 0 73447 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                         have qq446 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1638400065255 (Real.log 1)) _ qq445
                                         have qq447 := HeckeWeil.Money.payLeft _ _ _ qq443 _ (HeckeWeil.Money.payLeft _ _ _ qq320 _ qq446)
                                         let qq448 := HeckeWeil.Money.scale 73447 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1638400065255 (Real.log 1) + qq320 + qq443
                                         have qq449 := HeckeWeil.Money.payScale 73447 1 (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1638400065255 (Real.log 1) + qq320 + qq443 + qq423)
                                           (qq448 + qq423) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq423 _ qq447)
                                         have qq450 := HeckeWeil.Money.payLeaf 0 73447 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                         have qq451 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 12288 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq450
                                         have qq452 := HeckeWeil.Money.payLeft _ _ _ qq422 _ (HeckeWeil.Money.payRight _ _ _ qq54 _ qq451)
                                         have qq453 := HeckeWeil.Money.payRight _ _ _ qq448 _ (HeckeWeil.Money.payRight _ _ _ qq51 _ qq452)
                                         have qq459 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 19320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 13385692 5000 1)
                                         have qq463 := fun (qq454 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq455 : HeckeWeil.Money.scale 10000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have qq457 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1932 6931 _ _ _
                                           (@HeckeWeil.Money.payLeft 13390692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 13390692 _))) (@HeckeWeil.Money.payScale 1932 10000 _ _ _ (@HeckeWeil.Money.payRight 19320000 _ _ _ _
                                           (@HeckeWeil.Money.payLeaf 19320000 19320000 _))) qq454 :); have qq458 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1931 10000 _ _ _ (@HeckeWeil.Money.payRight 19310000 _ _ _ _
                                           (@HeckeWeil.Money.payLeaf 19330000 19310000 _))) (@HeckeWeil.Money.payScale 1931 6932 _ _ _ (@HeckeWeil.Money.payLeft 13385692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 13385692 _))) qq455 :);
                                           have qq462 := (fun (qq456 : HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) => have qq460 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 5000 2 _ _ _
                                           (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19320000 10000 _))) qq459 qq456 :); have qq461 := (HeckeWeil.Money.stepTT _ _ _ qq457
                                           (HeckeWeil.Money.stepTL _ _ _ qq458 qq460) :); (HeckeWeil.Money.crash _ qq461 :) :); (HeckeWeil.Money.refuteLe _ _ qq462 :)
                                         have qq464 := HeckeWeil.Money.protectCut _ qq463 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                         have qq465 := HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                           (HeckeWeil.Money.Bridge.dyadic _ _ _ qq399 1) HeckeWeil.Money.DB.onePos qq464
                                         have qq466 := HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq423 _ qq444) (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq449 qq453) qq465
                                         have qq468 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 73447 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1638400065255 (Real.log 1)) _
                                           (@HeckeWeil.Money.payRight 819199995904 _ _ qq211 qq28 (@HeckeWeil.Money.payRight 819199995904 _ qq198 qq27 qq28 (@HeckeWeil.Money.payLeaf 4096 819199995904 qq28)))
                                         have qq469 := HeckeWeil.Money.payLeft _ _ _ (qq51 + (qq55 + qq422)) _ (HeckeWeil.Money.payLeft _ _ _ qq443 _ qq468)
                                         have qq470 := HeckeWeil.Money.payRight _ _ _ qq55 _ (@HeckeWeil.Money.payRight 819199995904 qq379 _ qq58 qq60 (@HeckeWeil.Money.payLeft 819199995904 qq131 _ _ qq60
                                           (@HeckeWeil.Money.payLeaf 0 819199995904 qq60)))
                                         let qq471 := qq27 + HeckeWeil.Money.scale 4096 qq28
                                         have qq472 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 73447 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1638400065255 (Real.log 1) + (qq211 + qq471) + qq443) _
                                           (HeckeWeil.Money.payRight _ _ _ qq51 _ qq470)
                                         let qq474 : ℝ := Nat.cast u.Y
                                         have qq477 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 qq59) _ (HeckeWeil.Money.payLeaf 0 1 qq474)
                                         have qq478 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq12) _ qq477
                                         have qq479 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq474) _ (HeckeWeil.Money.payLeaf 1 1 qq59)
                                         have qq480 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq12) _ qq479
                                         have qq485 := fun (qq473 : qq474 ≤ qq59) (qq475 : qq12 ≤ qq474) => have qq481 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq478 qq480 qq473 :); have qq484 := (fun (qq476 : qq59 < qq12) =>
                                           have qq482 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 0 _ _ _ qq59 qq12 qq480 (@HeckeWeil.Money.payLeft 1 _ _ _ qq12 (@HeckeWeil.Money.payLeaf 1 1 qq12)) qq476)
                                           (@HeckeWeil.Money.payLe 1 _ _ _ qq12 qq474 (@HeckeWeil.Money.payLeft 1 _ _ _ qq12 (@HeckeWeil.Money.payLeaf 1 1 qq12)) qq478 qq475) :); (HeckeWeil.Money.crash _
                                           (HeckeWeil.Money.stepLT _ _ _ qq481 qq482) :) :); (HeckeWeil.Money.refuteLt _ _ qq484 :)
                                         have qq486 := HeckeWeil.Money.Translate.rdiv (Nat.cast 1) (10 ^ 8)
                                         have qq487 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 7)
                                         have qq488 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 7
                                         have qq489 := HeckeWeil.Money.NormLemma.qp_pow 9 0 8 99999999 0 rfl
                                         have qq490 := HeckeWeil.Money.NormLemma.tr _ _ _ qq487 (HeckeWeil.Money.NormLemma.tr _ _ _ qq488 qq489)
                                         have qq491 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 8) qq490
                                         have qq492 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq491) (HeckeWeil.Money.NormLemma.qp_inv 99999999 0)
                                         have qq493 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq492
                                         have qq494 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 99999999)
                                         have qq495 := HeckeWeil.Money.NormLemma.tr _ _ _ qq486 (HeckeWeil.Money.NormLemma.tr _ _ _ qq493 qq494)
                                         have qq496 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1 8) qq495
                                         have qq497 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq16) qq496
                                         have qq498 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq474) qq497
                                         have qq499 := HeckeWeil.Money.Translate.yes _ _ qq498 (y_small u)
                                         have qq500 := HeckeWeil.Money.Translate.n_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq12) (HeckeWeil.Money.NormLemma.rr qq474)
                                         have qq501 := HeckeWeil.Money.Translate.yes _ _ qq500 (And.right (stride_bounds u))
                                         have qq502 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right qq12) _ _ _ (HeckeWeil.Money.Bridge.right qq59) qq204 (HeckeWeil.Money.protectCut _ qq485 qq499 qq501)
                                         have qq503 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq469 qq472 qq502
                                         have qq504 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 73447 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1638400065255 (Real.log 1)) _
                                           (HeckeWeil.Money.payLeft _ _ _ qq471 _ qq197)
                                         have qq505 := HeckeWeil.Money.payLeft _ _ _ (qq51 + (qq55 + (qq58 + (HeckeWeil.Money.scale 819199995904 qq60 + HeckeWeil.Money.scale 12288 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)))))) _
                                           (HeckeWeil.Money.payLeft _ _ _ qq443 _ qq504)
                                         have qq506 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 12288 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ (HeckeWeil.Money.payLeaf 819199995904 4096 qq60)
                                         have qq507 := HeckeWeil.Money.payRight _ _ _ qq55 _ (HeckeWeil.Money.payRight _ _ _ qq58 _ qq506)
                                         let qq508 := qq25 + qq471
                                         have qq509 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 73447 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1638400065255 (Real.log 1) + qq508 + qq443) _
                                           (HeckeWeil.Money.payRight _ _ _ qq51 _ qq507)
                                         have qq516 := fun (qq510 : qq474 ≤ qq59) (qq511 : qq13 ≤ qq474) => have qq515 := (fun (qq512 : qq59 < qq13) => have qq513 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 0 _ _ _ qq59 qq13
                                           (@HeckeWeil.Money.payRight 1 _ _ _ qq59 qq479) (@HeckeWeil.Money.payLeft 1 _ _ _ qq13 (@HeckeWeil.Money.payLeaf 1 1 qq13)) qq512) (@HeckeWeil.Money.payLe 1 _ _ _ qq13 qq474
                                           (@HeckeWeil.Money.payLeft 1 _ _ _ qq13 (@HeckeWeil.Money.payLeaf 1 1 qq13)) (@HeckeWeil.Money.payRight 1 _ _ _ qq474 qq477) qq511) :); have qq514 := (HeckeWeil.Money.stepLT _ _ _
                                           (@HeckeWeil.Money.payLe 1 _ _ _ qq474 qq59 (@HeckeWeil.Money.payRight 1 _ _ _ qq474 qq477) (@HeckeWeil.Money.payRight 1 _ _ _ qq59 qq479) qq510) qq513 :); (HeckeWeil.Money.crash _ qq514 :) :);
                                           (HeckeWeil.Money.refuteLt _ _ qq515 :)
                                         have qq517 := HeckeWeil.Money.Translate.n_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq13) (HeckeWeil.Money.NormLemma.rr qq474)
                                         have qq518 := HeckeWeil.Money.Translate.yes _ _ qq517 (And.right (dim_bounds u))
                                         have qq519 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right qq13) _ _ _ (HeckeWeil.Money.Bridge.right qq59) qq207 (HeckeWeil.Money.protectCut _ qq516 qq499 qq518)
                                         have qq520 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq505 qq509 qq519
                                         have qq521 := HeckeWeil.Money.payLeaf 819200073447 819199991808 (Real.log 1)
                                         have qq522 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 73447 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq521
                                         have qq523 := HeckeWeil.Money.payLeft _ _ _ qq443 _ (HeckeWeil.Money.payLeft _ _ _ qq508 _ qq522)
                                         have qq524 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 73447 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 819200073447 (Real.log 1)) _
                                           (@HeckeWeil.Money.payRight 819199991808 qq471 _ qq25 qq28 (@HeckeWeil.Money.payRight 819199991808 _ qq29 qq27 qq28 (@HeckeWeil.Money.payLeaf 4096 819199991808 qq28)))
                                         have qq525 := HeckeWeil.Money.payLeft _ _ _ qq64 _ (HeckeWeil.Money.payLeft _ _ _ qq443 _ qq524)
                                         have qq526 := HeckeWeil.Money.DB.logPosLe _ _ HeckeWeil.Money.DB.onePos qq203
                                         have qq527 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq64 _ qq523) qq525 qq526
                                         have qq528 := HeckeWeil.Money.stepLL _ _ _ qq503 (HeckeWeil.Money.stepLL _ _ _ qq520 qq527)
                                         have qq531 := fun (qq1 : ¬qq4 ≤ s) => have qq185 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ qq184 qq1) :); have qq186 := (HeckeWeil.Money.stepTL _ _ _ hs
                                           (HeckeWeil.Money.relax _ _ qq185) :); have qq187 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq186) :); have qq188 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                           (HeckeWeil.Money.payRight _ _ _ qq142 _ qq147) qq156 qq187 :); have qq189 := (HeckeWeil.Money.stepLL _ _ _ qq124 (HeckeWeil.Money.stepLL _ _ _ qq146 qq188) :);
                                           have qq245 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ qq244 qq186) :); have qq246 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                           (@HeckeWeil.Money.payRight 4096 _ qq191 _ qq47 qq155) qq239 (HeckeWeil.Money.weakenEq _ _ qq245) :); have qq247 := (HeckeWeil.Money.stepLL _ _ _ qq209 (HeckeWeil.Money.stepLL _ _ _ qq229 qq246) :);
                                           have qq248 := (HeckeWeil.Money.stepLL _ _ _ qq111 (HeckeWeil.Money.stepLL _ _ _ qq189 qq247) :); have qq278 := (HeckeWeil.Money.protectCut _ qq277 (HeckeWeil.Money.protectCut _ qq244 qq186)
                                           (HeckeWeil.Money.DB.evenNN qq6 500) :); have qq279 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq278) :); have qq280 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                           (HeckeWeil.Money.payRight _ _ _ qq263 _ qq262) qq271 qq279 :); have qq313 := (HeckeWeil.Money.protectCut _ qq302 (HeckeWeil.Money.protectCut _ qq308 qq278 qq312) :);
                                           have qq314 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ qq297 qq313) :); have qq315 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq289 (HeckeWeil.Money.payLeft _ _ _ qq286 _ qq292)
                                           (HeckeWeil.Money.flipEq _ _ qq314) :); have qq316 := (HeckeWeil.Money.stepLL _ _ _ qq260 (HeckeWeil.Money.stepLL _ _ _ qq280 qq315) :); have qq367 := (HeckeWeil.Money.protectCut _ qq357
                                           (HeckeWeil.Money.DB.mulScale 99 0 qq5) (HeckeWeil.Money.DB.rpLog _ _ _ qq358 qq359) (HeckeWeil.Money.protectCut _ qq297 qq313) qq366 :); have qq368 := (HeckeWeil.Money.flipEq _ _
                                           (HeckeWeil.Money.DB.mulLogP _ _ qq367) :); have qq369 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq324 qq326) qq329 qq368 :);
                                           have qq388 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq375 _ qq386) (HeckeWeil.Money.payRight _ _ _ qq375 _ qq387) (HeckeWeil.Money.DB.logPosLt _ _ hs qq185) :);
                                           have qq389 := (HeckeWeil.Money.stepLT _ _ _ qq369 (HeckeWeil.Money.stepLT _ _ _ qq384 qq388) :); have qq416 := (HeckeWeil.Money.Bridge.cmpLt _ _ _ qq399 _ _ _ (HeckeWeil.Money.Bridge.right 1)
                                           (HeckeWeil.Money.protectCut _ qq405 qq367 qq144) qq415 :); have qq417 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq393 qq398 qq416 :); have qq439 := (HeckeWeil.Money.Bridge.cmpLe _ _ _
                                           (HeckeWeil.Money.Bridge.right qq56) _ _ _ (HeckeWeil.Money.Bridge.right qq5) qq367 qq438 :); have qq440 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq420 qq424 qq439 :);
                                           have qq467 := (HeckeWeil.Money.stepTT _ _ _ qq417 (HeckeWeil.Money.stepLT _ _ _ qq440 qq466) :); have qq529 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ qq316 qq389)
                                           (HeckeWeil.Money.stepTL _ _ _ qq467 qq528) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq248 qq529) :)
                                         exact Classical.byContradiction qq531)),e⟩,hd.trans (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                  let qq2 := 2 * u.dim
                                                                                                  let qq3 := seedErrV u + Nat.cast (qq2 * seedBitsV u) * torStepV u
                                                                                                  have qq4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                                                                                  let qq5 := Real.log (Nat.cast (Param.r u.base))
                                                                                                  let qq6 := HeckeWeil.Money.NormLemma.qp 99 0 * qq5
                                                                                                  let qq7 := qq6 ^ HeckeWeil.Money.NormLemma.qp 0 2
                                                                                                  let qq8 := Real.log qq7
                                                                                                  have qq9 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _
                                                                                                    (HeckeWeil.Money.payLeaf 12288 12288 qq8)
                                                                                                  let qq10 := Real.log qq6
                                                                                                  let qq11 := HeckeWeil.Money.scale 24576 qq10
                                                                                                  let qq12 : ℝ := Nat.cast (stride u)
                                                                                                  let qq13 : ℝ := Nat.cast u.dim
                                                                                                  let qq14 := Real.log (qq12 * qq13)
                                                                                                  let qq15 := HeckeWeil.Money.scale 12288 qq14
                                                                                                  let qq16 : ℝ := Nat.cast u.base.t
                                                                                                  let qq17 := qq16 * (qq12 * qq13)
                                                                                                  let qq18 := Real.log qq17
                                                                                                  let qq19 := HeckeWeil.Money.scale 12288 qq18
                                                                                                  let qq20 := Real.log qq5
                                                                                                  let qq21 := qq19 + HeckeWeil.Money.scale 20480 qq20
                                                                                                  let qq22 := qq15 + qq21
                                                                                                  have qq23 := HeckeWeil.Money.payRight _ _ _ qq22 _ (HeckeWeil.Money.payRight _ _ _ qq11 _ qq9)
                                                                                                  let qq24 := HeckeWeil.Money.scale 12288 (Real.log qq13)
                                                                                                  let qq25 := Real.log qq16
                                                                                                  let qq26 := HeckeWeil.Money.scale 20480 qq25
                                                                                                  let qq27 := Real.log qq12
                                                                                                  let qq28 := HeckeWeil.Money.scale 819199987712 qq27
                                                                                                  let qq29 := qq24 + (qq26 + qq28)
                                                                                                  let qq30 := HeckeWeil.Money.scale 160641 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 819200144257
                                                                                                    (Real.log 1) + qq29
                                                                                                  let qq31 := qq7⁻¹
                                                                                                  let qq32 := Real.log qq31
                                                                                                  let qq33 := HeckeWeil.Money.scale 12288 qq32
                                                                                                  let qq34 := HeckeWeil.Money.NormLemma.qp 3 0 * qq31
                                                                                                  let qq35 := Real.log qq34
                                                                                                  let qq36 := HeckeWeil.Money.scale 12288 qq35
                                                                                                  let qq37 := qq33 + qq36
                                                                                                  let qq38 := qq6 ^ 2
                                                                                                  let qq39 := Real.log qq38
                                                                                                  let qq40 := HeckeWeil.Money.scale 12288 qq39
                                                                                                  let qq41 := qq38⁻¹
                                                                                                  let qq42 := Real.log qq41
                                                                                                  let qq43 := HeckeWeil.Money.scale 12288 qq42
                                                                                                  let qq44 := HeckeWeil.Money.scale 32768 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + (qq40 + qq43)
                                                                                                  let qq45 := qq37 + qq44
                                                                                                  let qq46 := qq41 * qq17
                                                                                                  let qq47 := Real.log qq46
                                                                                                  let qq48 := HeckeWeil.Money.scale 12288 qq47
                                                                                                  let qq49 := HeckeWeil.Money.NormLemma.qp 1 0 * qq46
                                                                                                  let qq50 := Real.log qq49
                                                                                                  let qq51 := HeckeWeil.Money.scale 12288 qq50
                                                                                                  let qq52 := qq48 + (qq51 + HeckeWeil.Money.scale 136065 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
                                                                                                  let qq53 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * qq16
                                                                                                  let qq54 := Real.log qq53
                                                                                                  let qq55 := HeckeWeil.Money.scale 20480 qq54
                                                                                                  let qq56 := qq16 ^ HeckeWeil.Money.NormLemma.qp 0 99999999
                                                                                                  let qq57 := Real.log qq56
                                                                                                  let qq58 := HeckeWeil.Money.scale 819200000000 qq57
                                                                                                  let qq59 := qq52 + (qq55 + (qq58 + HeckeWeil.Money.scale 20480 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))))
                                                                                                  let qq60 := qq45 + qq59
                                                                                                  have qq61 := HeckeWeil.Money.payLeft _ _ _ qq60 _ (HeckeWeil.Money.payRight _ _ _ qq30 _ qq23)
                                                                                                  have qq62 := HeckeWeil.Money.payLeft _ _ _ qq59 _ (@HeckeWeil.Money.payLeft 12288 qq37 _ qq44 qq32
                                                                                                    (@HeckeWeil.Money.payLeft 12288 qq33 _ qq36 qq32 (@HeckeWeil.Money.payLeaf 12288 12288 qq32)))
                                                                                                  let qq63 := HeckeWeil.Money.scale 24576 qq8
                                                                                                  let qq64 := HeckeWeil.Money.scale 20480 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq63
                                                                                                  let qq65 := qq30 + (qq22 + (qq11 + qq64))
                                                                                                  have qq66 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ qq61) (HeckeWeil.Money.payRight _ _ _ qq65 _ qq62)
                                                                                                    (@HeckeWeil.Money.flipEq qq32 _ (@Real.log_inv qq7))
                                                                                                  have qq67 := HeckeWeil.Money.payRight _ _ _ qq30 _ (@HeckeWeil.Money.payRight 24576 _ _ qq22 qq10
                                                                                                    (@HeckeWeil.Money.payLeft 24576 _ qq11 qq64 qq10 (@HeckeWeil.Money.payLeaf 0 24576 qq10)))
                                                                                                  let qq68 := HeckeWeil.Money.scale 24576 qq32 + qq36
                                                                                                  let qq69 := qq68 + qq44 + qq59
                                                                                                  let qq70 := HeckeWeil.Money.scale 0 qq10
                                                                                                  let qq71 := qq22 + (qq70 + qq64)
                                                                                                  let qq72 := qq30 + qq71
                                                                                                  have qq73 := HeckeWeil.Money.payScale 12288 2 (qq72 + qq69) (qq65 + qq69) qq10 (HeckeWeil.Money.payLeft _ _ _ qq69 _ qq67)
                                                                                                  have qq74 := HeckeWeil.Money.payLeft 12288 qq40 (HeckeWeil.Money.scale 24576 qq39) qq43 qq39 (HeckeWeil.Money.payLeaf 12288 12288 qq39)
                                                                                                  have qq75 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 32768 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq74
                                                                                                  have qq76 := HeckeWeil.Money.payLeft _ _ _ qq59 _ (HeckeWeil.Money.payRight _ _ _ qq68 _ qq75)
                                                                                                  have qq77 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq73 (HeckeWeil.Money.payRight _ _ _ qq72 _ qq76) (@HeckeWeil.Money.flipEq qq39 _
                                                                                                    (@HeckeWeil.Money.DB.powLog qq6 2))
                                                                                                  have qq78 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 24576 qq39) _ (HeckeWeil.Money.payLeaf 0 12288 qq42)
                                                                                                  have qq79 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 32768 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq78
                                                                                                  have qq80 := HeckeWeil.Money.payLeft _ _ _ qq59 _ (HeckeWeil.Money.payRight _ _ _ qq68 _ qq79)
                                                                                                  let qq81 := HeckeWeil.Money.scale 0 qq42
                                                                                                  have qq82 := HeckeWeil.Money.payLeft _ _ _ qq81 _ (HeckeWeil.Money.payLeaf 12288 12288 qq39)
                                                                                                  have qq83 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 32768 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq82
                                                                                                  have qq84 := HeckeWeil.Money.payLeft _ _ _ qq59 _ (HeckeWeil.Money.payRight _ _ _ qq68 _ qq83)
                                                                                                  have qq85 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq72 _ qq84)
                                                                                                  have qq86 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq72 _ qq80) qq85 (@HeckeWeil.Money.weakenEq qq42 _
                                                                                                    (@Real.log_inv qq38))
                                                                                                  have qq87 := HeckeWeil.Money.payLeaf 819200144257 819200028672 (Real.log 1)
                                                                                                  have qq88 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 160641 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq87
                                                                                                  have qq89 := HeckeWeil.Money.payLeft _ _ _ qq71 _ (HeckeWeil.Money.payLeft _ _ _ qq29 _ qq88)
                                                                                                  let qq90 := qq40 + qq81
                                                                                                  let qq91 := HeckeWeil.Money.scale 32768 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + qq90
                                                                                                  let qq92 := qq68 + qq91 + qq59
                                                                                                  have qq93 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 819200028672 _) (HeckeWeil.Money.payLeft _ _ _ qq92 _ qq89)
                                                                                                    (HeckeWeil.Money.flipEq _ _ Real.log_one)
                                                                                                  have qq94 := HeckeWeil.Money.payLeaf 95105 65536 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                                  have qq95 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1638400140161 (Real.log 1)) _ qq94
                                                                                                  have qq96 := HeckeWeil.Money.payLeft _ _ _ qq71 _ (HeckeWeil.Money.payLeft _ _ _ qq29 _ qq95)
                                                                                                  let qq97 := HeckeWeil.Money.scale 95105 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1638400140161
                                                                                                    (Real.log 1) + qq29
                                                                                                  let qq98 := qq97 + qq71
                                                                                                  have qq99 := HeckeWeil.Money.payScale 32768 2 (qq98 + qq92) (HeckeWeil.Money.scale 160641 (Real.log
                                                                                                    (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1638400140161 (Real.log 1) + qq29 + qq71 + qq92) (Real.log
                                                                                                    (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq92 _ qq96)
                                                                                                  have qq100 := HeckeWeil.Money.payLeaf 1638400140161 32768 (Real.log 1)
                                                                                                  have qq101 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 160641 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq100
                                                                                                  have qq102 := HeckeWeil.Money.payLeft _ _ _ qq71 _ (HeckeWeil.Money.payLeft _ _ _ qq29 _ qq101)
                                                                                                  have qq103 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq99 (HeckeWeil.Money.payLeft _ _ _ qq92 _ qq102)
                                                                                                  have qq104 := HeckeWeil.Money.payLeft _ _ _ qq59 _ (@HeckeWeil.Money.payRight 32768 qq91 _ qq68 _ (@HeckeWeil.Money.payLeft 32768 _ _ qq90 _
                                                                                                    (@HeckeWeil.Money.payLeaf 32768 32768 _)))
                                                                                                  have qq105 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq103 (HeckeWeil.Money.payRight _ _ _ qq98 _ qq104) (@HeckeWeil.Money.flipEq _ _
                                                                                                    (@HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl))
                                                                                                  have qq106 := HeckeWeil.Money.stepLL _ _ _ qq86 (HeckeWeil.Money.stepLL _ _ _ qq93 qq105)
                                                                                                  have qq107 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq66 qq77) qq106
                                                                                                  have qq108 := HeckeWeil.Money.payLeaf 0 20480 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                                                                  have qq109 := HeckeWeil.Money.payRight _ _ _ qq55 _ (HeckeWeil.Money.payRight _ _ _ qq58 _ qq108)
                                                                                                  let qq110 := HeckeWeil.Money.scale 45056 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + qq90
                                                                                                  let qq111 := qq68 + qq110
                                                                                                  have qq112 := HeckeWeil.Money.payRight _ _ _ qq111 _ (HeckeWeil.Money.payRight _ _ _ qq52 _ qq109)
                                                                                                  let qq113 := qq111 + (qq52 + (qq55 + (qq58 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)))))
                                                                                                  have qq114 := HeckeWeil.Money.payScale 20480 1 (qq98 + qq113) (qq98 + (qq111 + qq59)) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                                                                    (HeckeWeil.Money.payRight _ _ _ qq98 _ qq112)
                                                                                                  have qq115 := HeckeWeil.Money.payLeaf 45056 20480 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                                                                                  have qq116 := HeckeWeil.Money.payRight _ _ _ qq68 _ (HeckeWeil.Money.payLeft _ _ _ qq90 _ qq115)
                                                                                                  have qq117 := HeckeWeil.Money.payRight _ _ _ qq98 _ (HeckeWeil.Money.payLeft _ _ _ qq59 _ qq116)
                                                                                                  have qq118 := HeckeWeil.Money.payRight _ _ _ qq22 _ (@HeckeWeil.Money.payRight 20480 qq64 _ qq70 _ (@HeckeWeil.Money.payLeft 20480 _ _ qq63 _
                                                                                                    (@HeckeWeil.Money.payLeaf 20480 20480 _)))
                                                                                                  have qq119 := HeckeWeil.Money.payLeft _ _ _ qq113 _ (HeckeWeil.Money.payRight _ _ _ qq97 _ qq118)
                                                                                                  have qq120 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq114 qq117) qq119 (@HeckeWeil.Money.flipEq _ _
                                                                                                    (@HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl))
                                                                                                  have qq121 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _
                                                                                                    (HeckeWeil.Money.payLeaf 0 819200000000 qq57)
                                                                                                  have qq122 := HeckeWeil.Money.payRight _ _ _ qq52 _ (HeckeWeil.Money.payRight _ _ _ qq55 _ qq121)
                                                                                                  let qq123 := qq70 + (HeckeWeil.Money.scale 40960 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq63)
                                                                                                  let qq124 := qq22 + qq123
                                                                                                  let qq125 := qq97 + qq124
                                                                                                  have qq126 := HeckeWeil.Money.payRight _ _ _ qq125 _ (HeckeWeil.Money.payRight _ _ _ qq111 _ qq122)
                                                                                                  let qq127 := HeckeWeil.Money.scale 0 qq57
                                                                                                  let qq128 := qq127 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                                                                  let qq129 := qq55 + qq128
                                                                                                  let qq130 := qq111 + (qq52 + qq129)
                                                                                                  let qq131 := qq125 + qq130
                                                                                                  have qq132 := HeckeWeil.Money.payScale 8192 100000000 qq131 (qq125 + qq113) qq57 qq126
                                                                                                  have qq133 := HeckeWeil.Money.payLeft _ _ _ qq28 _ (HeckeWeil.Money.payLeaf 20480 8192 qq25)
                                                                                                  have qq134 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 95105 (Real.log
                                                                                                    (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1638400140161 (Real.log 1)) _ (HeckeWeil.Money.payRight _ _ _ qq24 _ qq133)
                                                                                                  have qq135 := HeckeWeil.Money.payLeft _ _ _ qq130 _ (HeckeWeil.Money.payLeft _ _ _ qq124 _ qq134)
                                                                                                  let qq136 := HeckeWeil.Money.scale 28672 qq25
                                                                                                  let qq137 := HeckeWeil.Money.scale 95105 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1638400140161
                                                                                                    (Real.log 1) + (qq24 + (qq136 + qq28))
                                                                                                  have qq138 := HeckeWeil.Money.payScale 8192 1 qq131 (qq137 + qq124 + qq130) qq25 qq135
                                                                                                  have qq139 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr qq16)
                                                                                                  have qq140 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.rpQ _ 0 99999999 qq139)
                                                                                                  have qq141 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq132 qq138 qq140
                                                                                                  have qq142 := HeckeWeil.Money.payRight _ _ _ qq137 _ (@HeckeWeil.Money.payLeft 12288 _ qq22 qq123 qq14
                                                                                                    (@HeckeWeil.Money.payLeft 12288 _ qq15 qq21 qq14 (@HeckeWeil.Money.payLeaf 0 12288 qq14)))
                                                                                                  have qq143 := HeckeWeil.Money.payRight _ _ _ qq136 _ (HeckeWeil.Money.payLeaf 819199987712 12288 qq27)
                                                                                                  have qq144 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 95105 (Real.log
                                                                                                    (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1638400140161 (Real.log 1)) _ (HeckeWeil.Money.payRight _ _ _ qq24 _ qq143)
                                                                                                  let qq145 := HeckeWeil.Money.scale 0 qq14
                                                                                                  let qq146 := qq145 + qq21 + qq123
                                                                                                  have qq147 := HeckeWeil.Money.payLeft _ _ _ qq130 _ (HeckeWeil.Money.payLeft _ _ _ qq146 _ qq144)
                                                                                                  have qq148 := HeckeWeil.Money.payLeaf 12288 12288 (Real.log qq13)
                                                                                                  let qq149 := HeckeWeil.Money.scale 819200000000 qq27
                                                                                                  let qq150 := qq136 + qq149
                                                                                                  have qq151 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 95105 (Real.log
                                                                                                    (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1638400140161 (Real.log 1)) _ (HeckeWeil.Money.payLeft _ _ _ qq150 _ qq148)
                                                                                                  have qq152 := HeckeWeil.Money.payLeft _ _ _ qq130 _ (HeckeWeil.Money.payLeft _ _ _ qq146 _ qq151)
                                                                                                  have qq153 := HeckeWeil.Money.Translate.n_le _ _ 1 _ (HeckeWeil.Money.NormLemma.qp_nat 0) (HeckeWeil.Money.NormLemma.rr qq12)
                                                                                                  have qq154 := HeckeWeil.Money.Translate.yes _ _ qq153 (And.left (stride_bounds u))
                                                                                                  have qq155 := HeckeWeil.Money.stepTL _ _ _ HeckeWeil.Money.DB.onePos qq154
                                                                                                  have qq156 := HeckeWeil.Money.Translate.n_le _ _ 1 _ (HeckeWeil.Money.NormLemma.qp_nat 0) (HeckeWeil.Money.NormLemma.rr qq13)
                                                                                                  have qq157 := HeckeWeil.Money.Translate.yes _ _ qq156 (And.left (dim_bounds u))
                                                                                                  have qq158 := HeckeWeil.Money.stepTL _ _ _ HeckeWeil.Money.DB.onePos qq157
                                                                                                  have qq159 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ qq155 qq158)
                                                                                                  have qq160 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq130 _ qq142)
                                                                                                    (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq147 qq152) (HeckeWeil.Money.weakenEq _ _ qq159)
                                                                                                  have qq161 := HeckeWeil.Money.stepLL _ _ _ qq120 (HeckeWeil.Money.stepLL _ _ _ qq141 qq160)
                                                                                                  have qq162 := HeckeWeil.Money.payLeft _ _ _ qq123 _ (@HeckeWeil.Money.payRight 12288 _ qq21 qq145 qq18
                                                                                                    (@HeckeWeil.Money.payLeft 12288 _ qq19 _ qq18 (@HeckeWeil.Money.payLeaf 0 12288 qq18)))
                                                                                                  let qq163 := HeckeWeil.Money.scale 24576 (Real.log qq13)
                                                                                                  have qq164 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 95105 (Real.log
                                                                                                    (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1638400140161 (Real.log 1) + (qq163 + qq150)) _ qq162
                                                                                                  have qq165 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 95105 (Real.log
                                                                                                    (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1638400140161 (Real.log 1)) _
                                                                                                    (@HeckeWeil.Money.payRight 12288 qq150 _ qq163 qq25 (@HeckeWeil.Money.payLeft 12288 qq136 _ qq149 qq25
                                                                                                    (@HeckeWeil.Money.payLeaf 28672 12288 qq25)))
                                                                                                  let qq166 := HeckeWeil.Money.scale 0 qq18
                                                                                                  let qq167 := qq166 + HeckeWeil.Money.scale 20480 qq20
                                                                                                  have qq168 := HeckeWeil.Money.payLeft _ _ _ (qq145 + qq167 + qq123) _ qq165
                                                                                                  have qq169 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 95105 (Real.log
                                                                                                    (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1638400140161
                                                                                                    (Real.log 1) + (qq163 + (HeckeWeil.Money.scale 40960 qq25 + qq149))) _ (@HeckeWeil.Money.payLeft 12288 _ _ qq123 qq14
                                                                                                    (@HeckeWeil.Money.payLeft 12288 qq145 qq15 qq167 qq14 (@HeckeWeil.Money.payLeaf 0 12288 qq14)))
                                                                                                  have qq170 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq130 _ qq168) (HeckeWeil.Money.payLeft _ _ _ qq130 _ qq169)
                                                                                                  have qq171 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                                                                  have qq172 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _
                                                                                                    (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9) (@HeckeWeil.Money.NormLemma.qp_nat 99))
                                                                                                    (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                                                                                    (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                                                                                  have qq173 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq172
                                                                                                  have qq174 := HeckeWeil.Money.NormLemma.tr _ _ _ qq173 (@HeckeWeil.Money.NormLemma.ti1' _)
                                                                                                  have qq175 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) qq174
                                                                                                  have qq176 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ qq175) (HeckeWeil.Money.NormLemma.rr qq16)
                                                                                                  have qq177 := HeckeWeil.Money.Translate.yes _ _ qq176 (Param.t_big u.base)
                                                                                                  have qq178 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) qq177
                                                                                                  have qq179 := HeckeWeil.Money.DB.mulPP _ _ qq178 (HeckeWeil.Money.DB.mulPP _ _ qq155 qq158)
                                                                                                  have qq180 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq179)
                                                                                                  have qq181 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq130 _ qq164) qq170 qq180
                                                                                                  have qq182 := HeckeWeil.Money.payLeaf 115585 20480 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                                                  have qq183 := HeckeWeil.Money.payRight _ _ _ qq48 _ (HeckeWeil.Money.payRight _ _ _ qq51 _ qq182)
                                                                                                  have qq184 := HeckeWeil.Money.payRight _ _ _ qq111 _ (HeckeWeil.Money.payLeft _ _ _ qq129 _ qq183)
                                                                                                  let qq185 := qq163 + (qq26 + qq149)
                                                                                                  let qq186 := HeckeWeil.Money.scale 95105 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1638400140161
                                                                                                    (Real.log 1) + qq185
                                                                                                  let qq187 := qq15 + qq167
                                                                                                  let qq188 := qq187 + qq123
                                                                                                  let qq189 := qq186 + qq188
                                                                                                  have qq190 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 95105 (Real.log
                                                                                                    (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1638400140161 (Real.log 1)) _ (@HeckeWeil.Money.payRight 20480 _ _ qq163 qq25
                                                                                                    (@HeckeWeil.Money.payLeft 20480 qq26 _ qq149 qq25 (@HeckeWeil.Money.payLeaf 20480 20480 qq25)))
                                                                                                  have qq191 := HeckeWeil.Money.payLeft _ _ _ qq130 _ (HeckeWeil.Money.payLeft _ _ _ qq188 _ qq190)
                                                                                                  have qq192 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq189 _ qq184) qq191
                                                                                                  let qq193 := qq51 + HeckeWeil.Money.scale 115585 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                                                  let qq194 := qq48 + qq193
                                                                                                  have qq195 := HeckeWeil.Money.payRight _ _ _ qq194 _ (@HeckeWeil.Money.payLeft 20480 qq55 _ qq128 qq54
                                                                                                    (@HeckeWeil.Money.payLeaf 20480 20480 qq54))
                                                                                                  have qq196 := HeckeWeil.Money.payRight _ _ _ qq189 _ (HeckeWeil.Money.payRight _ _ _ qq111 _ qq195)
                                                                                                  have qq205 := fun (qq197 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                                                    (qq198 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) =>
                                                                                                    have qq200 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                                                                                                    (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _
                                                                                                    (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) qq197 :); have qq201 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                                                                                    (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _)))
                                                                                                    (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) qq198 :);
                                                                                                    have qq204 := (fun (qq199 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have qq202 := (HeckeWeil.Money.stepTL _ _ _ qq201
                                                                                                    (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _))
                                                                                                    (@HeckeWeil.Money.payZero 10000 _) qq199) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ qq200 qq202) :) :);
                                                                                                    (HeckeWeil.Money.refuteLe _ _ qq204 :)
                                                                                                  have qq206 := HeckeWeil.Money.protectCut _ qq205 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                                                                  have qq207 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ qq206 qq178)
                                                                                                  have qq208 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq192 qq196 (HeckeWeil.Money.flipEq _ _ qq207)
                                                                                                  have qq209 := HeckeWeil.Money.payRight _ _ _ qq186 _ (@HeckeWeil.Money.payRight 12288 _ qq123 qq187 qq8
                                                                                                    (@HeckeWeil.Money.payRight 12288 _ _ qq70 qq8 (@HeckeWeil.Money.payRight 12288 _ qq63 _ qq8 (HeckeWeil.Money.payLeaf 12288 12288 qq8))))
                                                                                                  let qq210 := HeckeWeil.Money.scale 40960 qq54
                                                                                                  let qq211 := qq210 + qq128
                                                                                                  let qq212 := qq194 + qq211
                                                                                                  let qq213 := qq111 + qq212
                                                                                                  let qq214 := HeckeWeil.Money.scale 12288 qq8
                                                                                                  let qq215 := HeckeWeil.Money.scale 40960 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq214
                                                                                                  let qq216 := qq186 + (qq187 + (qq70 + qq215)) + qq213
                                                                                                  have qq217 := HeckeWeil.Money.payScale 4096 3 qq216 (qq189 + qq213) qq8 (HeckeWeil.Money.payLeft _ _ _ qq213 _ qq209)
                                                                                                  have qq218 := HeckeWeil.Money.payRight _ _ _ qq186 _ (@HeckeWeil.Money.payRight 4096 _ _ qq187 qq10
                                                                                                    (@HeckeWeil.Money.payLeft 4096 qq70 _ qq215 qq10 (@HeckeWeil.Money.payLeaf 0 4096 qq10)))
                                                                                                  let qq219 := HeckeWeil.Money.scale 4096 qq10
                                                                                                  let qq220 := qq219 + qq215
                                                                                                  have qq221 := HeckeWeil.Money.payScale 4096 1 qq216 (qq186 + (qq187 + qq220) + qq213) qq10 (HeckeWeil.Money.payLeft _ _ _ qq213 _ qq218)
                                                                                                  let qq224 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ qq16)
                                                                                                  let qq227 := HeckeWeil.Money.scale 1 qq6
                                                                                                  let qq228 := HeckeWeil.Money.scale 100 qq5
                                                                                                  let qq230 := HeckeWeil.Money.scale 100 qq224
                                                                                                  let qq231 := HeckeWeil.Money.scale 100 qq53 + qq230
                                                                                                  let qq232 := HeckeWeil.Money.scale 0 qq5 + qq227 + qq231
                                                                                                  let qq233 := qq228 + qq227
                                                                                                  have qq234 := HeckeWeil.Money.payScale 1 100 qq232 (qq233 + qq231) qq5 (@HeckeWeil.Money.payLeft 100 _ _ _ qq5
                                                                                                    (@HeckeWeil.Money.payLeft 100 _ qq228 qq227 qq5 (@HeckeWeil.Money.payLeaf 0 100 qq5)))
                                                                                                  let qq235 := HeckeWeil.Money.scale 0 qq5 + HeckeWeil.Money.scale 2 qq6
                                                                                                  have qq236 := HeckeWeil.Money.payScale 1 1 qq232 (qq235 + qq231) qq6 (@HeckeWeil.Money.payLeft 1 _ _ qq231 qq6
                                                                                                    (@HeckeWeil.Money.payRight 1 qq227 _ _ qq6 (@HeckeWeil.Money.payLeaf 1 1 qq6)))
                                                                                                  have qq238 := HeckeWeil.Money.payLeft _ _ _ qq230 _ (HeckeWeil.Money.payLeaf 0 100 qq53)
                                                                                                  let qq239 := HeckeWeil.Money.scale 0 qq53
                                                                                                  have qq240 := HeckeWeil.Money.payRight _ _ _ qq239 _ (HeckeWeil.Money.payLeaf 100 100 qq224)
                                                                                                  let qq243 := qq239 + qq230
                                                                                                  have qq244 := HeckeWeil.Money.payLeft _ _ _ qq243 _ (@HeckeWeil.Money.payRight 1 qq227 _ qq228 qq6 (@HeckeWeil.Money.payLeaf 1 1 qq6))
                                                                                                  have qq249 := fun (qq222 : 0 < qq53) (qq223 : qq224 ≤ qq5) (qq225 : qq224 = qq53) (qq226 : qq227 = qq228) =>
                                                                                                    have qq237 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq234 qq236 (HeckeWeil.Money.flipEq _ _ qq226) :);
                                                                                                    have qq241 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq235 _ qq238)
                                                                                                    (HeckeWeil.Money.payRight _ _ _ qq235 _ qq240) (HeckeWeil.Money.flipEq _ _ qq225) :); have qq242 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                                                                    (HeckeWeil.Money.payRight _ _ _ qq235 _ qq240) (@HeckeWeil.Money.payLeft 100 qq235 _ _ qq5 (@HeckeWeil.Money.payLeft 100 _ qq228 _ qq5
                                                                                                    (@HeckeWeil.Money.payLeaf 0 100 qq5))) qq223 :); have qq248 := (fun (qq229 : qq6 < 0) =>
                                                                                                    have qq245 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq244 (HeckeWeil.Money.payZero 1 (qq233 + qq243)) qq229 :);
                                                                                                    have qq246 := (HeckeWeil.Money.stepTT _ _ _ qq245 (@HeckeWeil.Money.payLt 99 _ _ _ _ qq53 (@HeckeWeil.Money.payZero 100 _)
                                                                                                    (@HeckeWeil.Money.payRight 100 qq243 qq231 qq233 qq53 qq238) qq222) :); have qq247 := (HeckeWeil.Money.stepLT _ _ _
                                                                                                    (HeckeWeil.Money.stepLL _ _ _ qq237 qq241) (HeckeWeil.Money.stepLT _ _ _ qq242 qq246) :); (HeckeWeil.Money.crash _ qq247 :) :);
                                                                                                    (HeckeWeil.Money.refuteLt _ _ qq248 :)
                                                                                                  have qq250 := HeckeWeil.Money.DB.rpPos _ qq16 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                                                                  have qq251 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u.base))
                                                                                                  have qq252 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _
                                                                                                    (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ qq16 qq16 (@HeckeWeil.Money.NormLemma.qp_nat 1)
                                                                                                    (HeckeWeil.Money.NormLemma.rr qq16)))
                                                                                                  have qq253 := HeckeWeil.Money.Translate.n_eq _ _ _ _ qq251 qq252
                                                                                                  have qq254 := HeckeWeil.Money.Translate.yes _ _ qq253 (Param.r_eq u.base)
                                                                                                  have qq255 := HeckeWeil.Money.DB.logPosLe _ _ qq250 (HeckeWeil.Money.flipEq _ _ qq254)
                                                                                                  have qq256 := HeckeWeil.Money.NormLemma.ticomm qq16 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                                  have qq257 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                                                                  have qq258 := HeckeWeil.Money.protectCut _ qq249 (HeckeWeil.Money.DB.mulPP _ _ qq206 qq178) qq255 (HeckeWeil.Money.DB.rpLog _ _ _ qq256 qq257)
                                                                                                    (HeckeWeil.Money.DB.mulScale 99 0 qq5)
                                                                                                  have qq259 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.rpQ _ 0 2 qq258)
                                                                                                  have qq260 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq217 qq221 qq259
                                                                                                  have qq261 := HeckeWeil.Money.stepLL _ _ _ qq181 (HeckeWeil.Money.stepLL _ _ _ qq208 qq260)
                                                                                                  have qq262 := HeckeWeil.Money.stepLL _ _ _ qq107 (HeckeWeil.Money.stepLL _ _ _ qq161 qq261)
                                                                                                  have qq263 := HeckeWeil.Money.payLeaf 20480 20480 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                                                                                                  have qq264 := HeckeWeil.Money.payRight _ _ _ qq219 _ (HeckeWeil.Money.payLeft _ _ _ qq214 _ qq263)
                                                                                                  let qq265 := HeckeWeil.Money.scale 0 qq20
                                                                                                  let qq266 := qq15 + (qq166 + qq265)
                                                                                                  have qq267 := HeckeWeil.Money.payRight _ _ _ qq186 _ (HeckeWeil.Money.payRight _ _ _ qq266 _ qq264)
                                                                                                  have qq268 := HeckeWeil.Money.payLeft _ _ _ qq220 _ (@HeckeWeil.Money.payRight 20480 _ qq167 qq15 qq20
                                                                                                    (@HeckeWeil.Money.payRight 20480 qq265 _ qq166 qq20 (@HeckeWeil.Money.payLeaf 0 20480 qq20)))
                                                                                                  have qq269 := HeckeWeil.Money.payLeft _ _ _ qq213 _ (HeckeWeil.Money.payRight _ _ _ qq186 _ qq268)
                                                                                                  have qq270 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq213 _ qq267) qq269
                                                                                                  let qq271 := HeckeWeil.Money.scale 20480 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq214
                                                                                                  have qq272 := HeckeWeil.Money.payLeft _ _ _ qq271 _ (HeckeWeil.Money.payLeaf 4096 20480 qq10)
                                                                                                  have qq273 := HeckeWeil.Money.payRight _ _ _ qq186 _ (HeckeWeil.Money.payRight _ _ _ qq266 _ qq272)
                                                                                                  have qq284 := fun (qq274 : qq227 = qq228) (qq275 : qq224 = qq53) (qq276 : qq224 ≤ qq5) (qq277 : 0 < qq53) =>
                                                                                                    have qq279 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq235 _ qq240)
                                                                                                    (@HeckeWeil.Money.payLeft 100 qq235 _ qq243 qq5 (@HeckeWeil.Money.payLeft 100 _ qq228 _ qq5 (@HeckeWeil.Money.payLeaf 0 100 qq5))) qq276 :);
                                                                                                    have qq283 := (fun (qq278 : qq6 ≤ 0) => have qq280 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 qq233 _ qq231 qq6
                                                                                                    (@HeckeWeil.Money.payRight 1 qq227 _ qq228 qq6 (@HeckeWeil.Money.payLeaf 1 1 qq6))) (@HeckeWeil.Money.payZero 1 _) qq278 :);
                                                                                                    have qq281 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 99 _ _ _ _ qq53 (@HeckeWeil.Money.payZero 100 _)
                                                                                                    (@HeckeWeil.Money.payRight 100 qq243 qq231 _ qq53 qq238) qq277) qq280 :); have qq282 := (HeckeWeil.Money.stepLT _ _ _
                                                                                                    (@HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 1 _ qq232 _ qq228 qq227 qq234 qq236 (@HeckeWeil.Money.flipEq qq227 qq228 qq274))
                                                                                                    (@HeckeWeil.Money.payLe 100 _ _ _ qq53 qq224 (HeckeWeil.Money.payRight _ _ _ qq235 _ qq238) (HeckeWeil.Money.payRight _ _ _ qq235 _ qq240)
                                                                                                    (@HeckeWeil.Money.flipEq qq224 qq53 qq275))) (HeckeWeil.Money.stepLT _ _ _ qq279 qq281) :); (HeckeWeil.Money.crash _ qq282 :) :);
                                                                                                    (HeckeWeil.Money.refuteLe _ _ qq283 :)
                                                                                                  have qq285 := HeckeWeil.Money.protectCut _ qq284 (HeckeWeil.Money.DB.mulScale 99 0 qq5) (HeckeWeil.Money.DB.rpLog _ _ _ qq256 qq257) qq255
                                                                                                    (HeckeWeil.Money.DB.mulPP _ _ qq206 qq178)
                                                                                                  have qq286 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq285)
                                                                                                  have qq287 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq270 (HeckeWeil.Money.payLeft _ _ _ qq213 _ qq273) qq286
                                                                                                  have qq288 := HeckeWeil.Money.payLeaf 32768 12288 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                                                                                  have qq289 := HeckeWeil.Money.payRight _ _ _ qq37 _ (HeckeWeil.Money.payLeft _ _ _ qq90 _ qq288)
                                                                                                  have qq290 := HeckeWeil.Money.payLeft 12288 (qq37 + qq91) (qq37 + qq110) qq212 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) qq289
                                                                                                  let qq291 := qq11 + qq271
                                                                                                  let qq292 := qq186 + (qq266 + qq291)
                                                                                                  have qq293 := HeckeWeil.Money.payLeft _ _ _ qq110 _ (@HeckeWeil.Money.payLeft 12288 qq33 _ qq36 qq32
                                                                                                    (@HeckeWeil.Money.payLeaf 12288 12288 qq32))
                                                                                                  have qq294 := HeckeWeil.Money.payLeft 12288 (qq37 + qq110) qq111 qq212 qq32 qq293
                                                                                                  have qq295 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq292 _ qq290)
                                                                                                    (HeckeWeil.Money.payRight _ _ _ qq292 _ qq294)
                                                                                                  have qq296 := HeckeWeil.Money.payLeft _ _ _ qq212 _ (@HeckeWeil.Money.payLeft 12288 qq37 _ qq91 qq35
                                                                                                    (@HeckeWeil.Money.payRight 12288 qq36 _ qq33 qq35 (@HeckeWeil.Money.payLeaf 12288 12288 qq35)))
                                                                                                  have qq297 := HeckeWeil.Money.DB.rpPos _ (HeckeWeil.Money.NormLemma.qp 0 2) qq285
                                                                                                  have qq298 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame qq7) qq297
                                                                                                  have qq299 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 3 0 qq31) qq298
                                                                                                  have qq300 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq299)
                                                                                                  have qq301 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq295 (HeckeWeil.Money.payRight _ _ _ qq292 _ qq296) qq300
                                                                                                  let qq302 := qq33 + HeckeWeil.Money.scale 24576 qq35
                                                                                                  have qq303 := HeckeWeil.Money.payRight _ _ _ (qq302 + qq91) _ (@HeckeWeil.Money.payLeft 12288 _ qq194 qq211 qq47
                                                                                                    (@HeckeWeil.Money.payLeft 12288 _ qq48 qq193 qq47 (@HeckeWeil.Money.payLeaf 0 12288 qq47)))
                                                                                                  have qq304 := HeckeWeil.Money.payRight _ _ _ qq40 _ (HeckeWeil.Money.payLeaf 0 12288 qq42)
                                                                                                  have qq305 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 32768 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq304
                                                                                                  let qq306 := HeckeWeil.Money.scale 0 qq47
                                                                                                  let qq307 := qq306 + qq193 + qq211
                                                                                                  have qq308 := HeckeWeil.Money.payLeft _ _ _ qq307 _ (HeckeWeil.Money.payRight _ _ _ qq302 _ qq305)
                                                                                                  have qq309 := HeckeWeil.Money.payLeft _ _ _ qq265 _ (HeckeWeil.Money.payLeaf 0 12288 qq18)
                                                                                                  have qq310 := HeckeWeil.Money.payRight 12288 (qq166 + qq265) (qq19 + qq265) qq15 qq18 qq309
                                                                                                  have qq311 := HeckeWeil.Money.payRight _ _ _ qq186 _ (HeckeWeil.Money.payLeft _ _ _ qq291 _ qq310)
                                                                                                  let qq312 := qq302 + qq44
                                                                                                  have qq313 := HeckeWeil.Money.payLeft _ _ _ (qq312 + qq307) _ qq311
                                                                                                  have qq314 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq292 _ qq308) qq313
                                                                                                  have qq315 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame qq38) (HeckeWeil.Money.DB.evenPos _ 2 qq285)
                                                                                                  have qq316 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ qq315 qq179)
                                                                                                  have qq317 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq292 _ qq303) qq314 (HeckeWeil.Money.weakenEq _ _ qq316)
                                                                                                  have qq318 := HeckeWeil.Money.stepLL _ _ _ qq287 (HeckeWeil.Money.stepLL _ _ _ qq301 qq317)
                                                                                                  have qq319 := HeckeWeil.Money.payLeft _ _ _ qq211 _ (@HeckeWeil.Money.payRight 12288 _ qq193 qq306 qq50
                                                                                                    (@HeckeWeil.Money.payLeft 12288 _ qq51 _ qq50 (@HeckeWeil.Money.payLeaf 0 12288 qq50)))
                                                                                                  let qq320 := qq15 + (qq19 + qq265) + qq291
                                                                                                  have qq321 := HeckeWeil.Money.payRight _ _ _ (qq186 + qq320) _ (HeckeWeil.Money.payRight _ _ _ qq312 _ qq319)
                                                                                                  have qq322 := HeckeWeil.Money.payLeaf 95105 12288 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                                  have qq323 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1638400140161 (Real.log 1)) _ qq322
                                                                                                  have qq324 := HeckeWeil.Money.payLeft _ _ _ qq320 _ (HeckeWeil.Money.payLeft _ _ _ qq185 _ qq323)
                                                                                                  let qq325 := HeckeWeil.Money.scale 0 qq50
                                                                                                  let qq326 := qq325 + HeckeWeil.Money.scale 115585 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                                                  have qq327 := HeckeWeil.Money.payLeft _ _ _ (qq312 + (qq306 + qq326 + qq211)) _ qq324
                                                                                                  have qq328 := HeckeWeil.Money.payRight _ _ _ qq312 _ (@HeckeWeil.Money.payLeft 12288 _ _ qq211 qq47
                                                                                                    (@HeckeWeil.Money.payLeft 12288 qq306 qq48 qq326 qq47 (@HeckeWeil.Money.payLeaf 0 12288 qq47)))
                                                                                                  let qq329 := HeckeWeil.Money.scale 107393 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1638400140161
                                                                                                    (Real.log 1) + qq185 + qq320
                                                                                                  have qq330 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq327 (HeckeWeil.Money.payRight _ _ _ qq329 _ qq328)
                                                                                                  have qq331 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 1 0 qq46) (HeckeWeil.Money.DB.mulPP _ _ qq315 qq179)
                                                                                                  have qq332 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq331)
                                                                                                  have qq333 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq321 qq330 qq332
                                                                                                  have qq334 := HeckeWeil.Money.payLeaf 12288 95105 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                                  have qq335 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1638400140161 (Real.log 1)) _ qq334
                                                                                                  have qq336 := HeckeWeil.Money.payLeft _ _ _ qq320 _ (HeckeWeil.Money.payLeft _ _ _ qq185 _ qq335)
                                                                                                  let qq337 := qq48 + qq326
                                                                                                  let qq338 := qq312 + (qq337 + qq211)
                                                                                                  let qq339 := HeckeWeil.Money.scale 12288 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1638400140161
                                                                                                    (Real.log 1) + qq185 + qq320
                                                                                                  let qq340 := qq339 + qq338
                                                                                                  have qq341 := HeckeWeil.Money.payScale 5 19021 qq340 (qq329 + qq338) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                                    (HeckeWeil.Money.payLeft _ _ _ qq338 _ qq336)
                                                                                                  have qq342 := HeckeWeil.Money.payRight _ _ _ qq312 _ (@HeckeWeil.Money.payRight 20480 qq211 _ qq337 _
                                                                                                    (@HeckeWeil.Money.payRight 20480 qq128 _ qq210 _ (@HeckeWeil.Money.payRight 20480 _ _ qq127 _ qq108)))
                                                                                                  let qq343 := qq127 + HeckeWeil.Money.scale 20480 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                                                                  let qq344 := qq210 + qq343
                                                                                                  have qq345 := HeckeWeil.Money.payScale 5 4096 qq340 (qq339 + (qq312 + (qq337 + qq344))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                                                                    (HeckeWeil.Money.payRight _ _ _ qq339 _ qq342)
                                                                                                  have qq346 := HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
                                                                                                  have qq347 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq341 qq345 qq346
                                                                                                  have qq348 := HeckeWeil.Money.payLeft _ _ _ qq344 _ (@HeckeWeil.Money.payRight 115585 _ qq326 qq48 _
                                                                                                    (@HeckeWeil.Money.payRight 115585 _ _ qq325 _ (@HeckeWeil.Money.payLeaf 0 115585 _)))
                                                                                                  have qq349 := HeckeWeil.Money.payRight _ _ _ qq339 _ (HeckeWeil.Money.payRight _ _ _ qq312 _ qq348)
                                                                                                  have qq350 := HeckeWeil.Money.payLeaf 1638400140161 115585 (Real.log 1)
                                                                                                  have qq351 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 12288 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq350
                                                                                                  have qq352 := HeckeWeil.Money.payLeft _ _ _ qq320 _ (HeckeWeil.Money.payLeft _ _ _ qq185 _ qq351)
                                                                                                  let qq353 := qq48 + (qq325 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
                                                                                                  have qq354 := HeckeWeil.Money.payLeft _ _ _ (qq312 + (qq353 + qq344)) _ qq352
                                                                                                  have qq355 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                                  have qq364 := fun (qq356 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                                                    (qq357 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) =>
                                                                                                    have qq359 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3068 6931 _ _ _ (@HeckeWeil.Money.payLeft 21264308 _ _ _ _
                                                                                                    (@HeckeWeil.Money.payLeaf 10000 21264308 _))) (@HeckeWeil.Money.payScale 3068 10000 _ _ _ (@HeckeWeil.Money.payRight 30680000 _ _ _ _
                                                                                                    (@HeckeWeil.Money.payLeaf 30690000 30680000 _))) qq356 :); have qq360 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                                                                                    (@HeckeWeil.Money.payScale 3069 10000 _ _ _ (@HeckeWeil.Money.payRight 30690000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30680000 30690000 _)))
                                                                                                    (@HeckeWeil.Money.payScale 3069 6932 _ _ _ (@HeckeWeil.Money.payLeft 21274308 _ _ _ _
                                                                                                    (@HeckeWeil.Money.payLeaf 10000 21274308 _))) qq357 :); have qq363 := (fun (qq358 : 1 ≤ Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) =>
                                                                                                    have qq361 := (HeckeWeil.Money.stepTL _ _ _ qq360 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payLeft 10000 _ _ _ _
                                                                                                    (@HeckeWeil.Money.payLeaf 21274308 10000 _)) (@HeckeWeil.Money.payRight 10000 _ _ _ _
                                                                                                    (@HeckeWeil.Money.payLeaf 30680000 10000 _)) qq358) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ qq359 qq361) :) :);
                                                                                                    (HeckeWeil.Money.refuteLe _ _ qq363 :)
                                                                                                  have qq365 := HeckeWeil.Money.protectCut _ qq364 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                                                                  have qq366 := HeckeWeil.Money.Bridge.cmpLt _ _ _ qq355 _ _ _ (HeckeWeil.Money.Bridge.right 1) qq206 qq365
                                                                                                  have qq367 := HeckeWeil.Money.payLt _ _ _ _ _ _ qq349 qq354 qq366
                                                                                                  have qq368 := HeckeWeil.Money.stepLT _ _ _ qq333 (HeckeWeil.Money.stepLT _ _ _ qq347 qq367)
                                                                                                  have qq369 := HeckeWeil.Money.payRight _ _ _ qq312 _ (@HeckeWeil.Money.payRight 20480 _ qq344 qq353 qq54
                                                                                                    (@HeckeWeil.Money.payLeft 20480 qq55 qq210 qq343 qq54 (@HeckeWeil.Money.payLeaf 20480 20480 qq54)))
                                                                                                  let qq370 := HeckeWeil.Money.scale 12288 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1638400255746
                                                                                                    (Real.log 1) + qq185
                                                                                                  have qq371 := HeckeWeil.Money.payRight _ _ _ (qq370 + qq320) _ qq369
                                                                                                  have qq372 := HeckeWeil.Money.payLeft _ _ _ qq291 _ (@HeckeWeil.Money.payRight 20480 _ qq21 qq15 qq20
                                                                                                    (@HeckeWeil.Money.payRight 20480 qq265 _ qq19 qq20 (@HeckeWeil.Money.payLeaf 0 20480 qq20)))
                                                                                                  let qq373 := qq55 + qq343
                                                                                                  let qq374 := qq353 + qq373
                                                                                                  have qq375 := HeckeWeil.Money.payLeft _ _ _ (qq312 + qq374) _ (HeckeWeil.Money.payRight _ _ _ qq370 _ qq372)
                                                                                                  have qq379 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 qq224) _ (HeckeWeil.Money.payLeaf 0 1 qq53)
                                                                                                  have qq380 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq5) _ qq379
                                                                                                  have qq381 := HeckeWeil.Money.payRight _ _ _ qq239 _ (HeckeWeil.Money.payLeaf 1 1 qq224)
                                                                                                  have qq382 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq5) _ qq381
                                                                                                  have qq387 := fun (qq376 : qq224 = qq53) (qq377 : qq224 ≤ qq5) => have qq383 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq380 qq382
                                                                                                    (HeckeWeil.Money.flipEq _ _ qq376) :); have qq386 := (fun (qq378 : qq5 < qq53) => have qq384 := (HeckeWeil.Money.stepLT _ _ _
                                                                                                    (@HeckeWeil.Money.payLe 1 _ _ _ qq224 qq5 qq382 (@HeckeWeil.Money.payLeft 1 _ _ _ qq5 (@HeckeWeil.Money.payLeaf 1 1 qq5)) qq377)
                                                                                                    (@HeckeWeil.Money.payLt 0 _ _ _ qq5 qq53 (@HeckeWeil.Money.payLeft 1 _ _ _ qq5 (@HeckeWeil.Money.payLeaf 1 1 qq5)) qq380 qq378) :);
                                                                                                    (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq383 qq384) :) :); (HeckeWeil.Money.refuteLt _ _ qq386 :)
                                                                                                  have qq388 := HeckeWeil.Money.protectCut _ qq387 (HeckeWeil.Money.DB.rpLog _ _ _ qq256 qq257) qq255
                                                                                                  have qq389 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right qq53) _ _ _ (HeckeWeil.Money.Bridge.right qq5)
                                                                                                    (HeckeWeil.Money.DB.mulPP _ _ qq206 qq178) qq388
                                                                                                  have qq390 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq371 qq375 qq389
                                                                                                  have qq391 := HeckeWeil.Money.payLeft _ _ _ qq44 _ (@HeckeWeil.Money.payRight 12288 qq36 _ qq33 qq35
                                                                                                    (@HeckeWeil.Money.payLeaf 12288 12288 qq35))
                                                                                                  let qq392 := qq22 + qq291
                                                                                                  let qq393 := qq370 + qq392
                                                                                                  have qq394 := HeckeWeil.Money.payRight _ _ _ qq393 _ (HeckeWeil.Money.payLeft _ _ _ qq374 _ qq391)
                                                                                                  have qq395 := HeckeWeil.Money.payLeaf 12288 12288 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                                  have qq396 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1638400255746 (Real.log 1)) _ qq395
                                                                                                  have qq397 := HeckeWeil.Money.payLeft _ _ _ qq392 _ (HeckeWeil.Money.payLeft _ _ _ qq185 _ qq396)
                                                                                                  let qq398 := qq45 + qq374
                                                                                                  let qq399 := HeckeWeil.Money.scale 24576 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1638400255746
                                                                                                    (Real.log 1) + qq185 + qq392
                                                                                                  have qq400 := HeckeWeil.Money.payScale 12288 1 (qq393 + qq398) (qq399 + qq398) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                                    (HeckeWeil.Money.payLeft _ _ _ qq398 _ qq397)
                                                                                                  have qq401 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _
                                                                                                    (HeckeWeil.Money.payLeaf 0 12288 qq50)
                                                                                                  have qq402 := HeckeWeil.Money.payLeft _ _ _ qq373 _ (HeckeWeil.Money.payRight _ _ _ qq48 _ qq401)
                                                                                                  have qq403 := HeckeWeil.Money.payRight _ _ _ qq399 _ (HeckeWeil.Money.payRight _ _ _ qq45 _ qq402)
                                                                                                  let qq405 := HeckeWeil.Money.scale 1 qq34
                                                                                                  let qq406 := HeckeWeil.Money.scale 4 qq31
                                                                                                  let qq408 := qq31 + qq49
                                                                                                  let qq412 := HeckeWeil.Money.scale 2 qq49
                                                                                                  let qq413 := HeckeWeil.Money.scale 0 qq31 + qq412
                                                                                                  let qq414 := HeckeWeil.Money.scale 2 qq408
                                                                                                  let qq415 := qq414 + HeckeWeil.Money.scale 2 qq34
                                                                                                  let qq416 := qq413 + qq415
                                                                                                  let qq417 := qq406 + qq412
                                                                                                  have qq418 := HeckeWeil.Money.payScale 1 4 qq416 (qq417 + qq415) qq31 (@HeckeWeil.Money.payLeft 4 _ _ _ qq31
                                                                                                    (@HeckeWeil.Money.payLeft 4 _ qq406 qq412 qq31 (@HeckeWeil.Money.payLeaf 0 4 qq31)))
                                                                                                  let qq419 := HeckeWeil.Money.scale 3 qq34
                                                                                                  have qq420 := HeckeWeil.Money.payScale 1 1 qq416 (qq413 + (qq414 + qq419)) qq34 (@HeckeWeil.Money.payRight 1 qq415 _ qq413 qq34
                                                                                                    (@HeckeWeil.Money.payRight 1 _ _ qq414 qq34 (@HeckeWeil.Money.payLeaf 2 1 qq34)))
                                                                                                  let qq422 := HeckeWeil.Money.scale 0 qq408
                                                                                                  let qq423 := qq422 + qq419
                                                                                                  have qq424 := HeckeWeil.Money.payLeft _ _ _ qq423 _ (@HeckeWeil.Money.payLeft 2 _ _ qq412 qq31 (@HeckeWeil.Money.payLeaf 0 2 qq31))
                                                                                                  let qq425 := HeckeWeil.Money.scale 2 qq31
                                                                                                  have qq426 := HeckeWeil.Money.payRight _ _ _ qq425 _ (HeckeWeil.Money.payLeaf 2 2 qq49)
                                                                                                  have qq427 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq424 (HeckeWeil.Money.payLeft _ _ _ qq423 _ qq426)
                                                                                                  have qq429 := HeckeWeil.Money.payRight _ _ _ qq422 _ (HeckeWeil.Money.payLeaf 1 2 qq34)
                                                                                                  let qq430 := HeckeWeil.Money.scale 4 qq49
                                                                                                  let qq431 := qq425 + qq430
                                                                                                  have qq432 := HeckeWeil.Money.payRight 2 (qq422 + qq405) qq423 qq431 qq34 qq429
                                                                                                  have qq433 := HeckeWeil.Money.payLeft _ _ _ qq405 _ (HeckeWeil.Money.payLeaf 0 2 qq408)
                                                                                                  let qq435 := qq414 + qq405
                                                                                                  have qq436 := HeckeWeil.Money.payLeft _ _ _ qq430 _ (HeckeWeil.Money.payLeaf 2 2 qq31)
                                                                                                  have qq437 := HeckeWeil.Money.payLeft 2 qq431 (qq406 + qq430) qq435 qq31 qq436
                                                                                                  have qq439 := HeckeWeil.Money.payRight _ _ _ qq417 _ (@HeckeWeil.Money.payRight 1 qq405 _ qq414 qq34 (@HeckeWeil.Money.payLeaf 1 1 qq34))
                                                                                                  have qq444 := fun (qq404 : qq405 = qq406) (qq407 : qq408 = qq408) (qq409 : qq34 < qq408) (qq410 : 0 < qq31) =>
                                                                                                    have qq421 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq418 qq420 (HeckeWeil.Money.flipEq _ _ qq404) :);
                                                                                                    have qq428 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2 _ _ qq413 qq408
                                                                                                    (@HeckeWeil.Money.payLeft 2 _ qq414 qq419 qq408 (@HeckeWeil.Money.payLeaf 0 2 qq408))) qq427 (HeckeWeil.Money.weakenEq _ _ qq407) :);
                                                                                                    have qq434 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq432 (HeckeWeil.Money.payRight _ _ _ qq431 _ qq433) qq409 :);
                                                                                                    have qq438 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payZero 2 (qq431 + qq435)) qq437 qq410 :); have qq443 := (fun
                                                                                                    (qq411 : qq412 ≤ qq34) => have qq440 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 2 _ _ qq49
                                                                                                    (@HeckeWeil.Money.payLeft 2 qq417 _ qq435 qq49 (@HeckeWeil.Money.payRight 2 qq412 qq430 qq406 qq49
                                                                                                    (HeckeWeil.Money.payLeaf 2 2 qq49)))) qq439 qq411 :); have qq441 := (HeckeWeil.Money.stepTT _ _ _ qq434
                                                                                                    (HeckeWeil.Money.stepTL _ _ _ qq438 qq440) :); have qq442 := (HeckeWeil.Money.stepLT _ _ _
                                                                                                    (HeckeWeil.Money.stepLL _ _ _ qq421 qq428) qq441 :); (HeckeWeil.Money.crash _ qq442 :) :); (HeckeWeil.Money.refuteLe _ _ qq443 :)
                                                                                                  have qq445 := HeckeWeil.Money.Translate.rdiv 1 (@HPow.hPow ℝ ℝ ℝ _ (L u) (1 / 3))
                                                                                                  have qq446 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (HeckeWeil.Money.NormLemma.qp_nat 2)
                                                                                                  have qq447 := HeckeWeil.Money.NormLemma.tr _ _ _ qq446 (HeckeWeil.Money.NormLemma.qp_inv 2 0)
                                                                                                  have qq448 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) qq447
                                                                                                  have qq449 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 2)
                                                                                                  have qq450 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 1 3) (HeckeWeil.Money.NormLemma.tr _ _ _ qq448 qq449)
                                                                                                  have qq451 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ qq6
                                                                                                    (@HeckeWeil.Money.NormLemma.co₂ _ qq5 qq5 _ _ (@HeckeWeil.Money.NormLemma.rr qq5) (@HeckeWeil.Money.NormLemma.qp_nat 99))
                                                                                                    (@HeckeWeil.Money.NormLemma.ticomm qq5 _)) qq450
                                                                                                  have qq452 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1)
                                                                                                    (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq451)
                                                                                                  have qq453 := HeckeWeil.Money.NormLemma.tr _ _ _ qq452 (HeckeWeil.Money.NormLemma.ti1' qq31)
                                                                                                  have qq454 := HeckeWeil.Money.NormLemma.tr _ (@HMul.hMul ℝ ℝ ℝ _ 1 (@Inv.inv ℝ _ (@HPow.hPow ℝ ℝ ℝ _ (qq5 * 100) (1 / 3)))) _ qq445 qq453
                                                                                                  have qq455 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr qq13)
                                                                                                  have qq456 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.nmul 2 u.dim) qq455
                                                                                                  have qq457 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq456 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.nmul _ _)
                                                                                                    (@HeckeWeil.Money.NormLemma.ticomm qq12 qq16))
                                                                                                  have qq458 := HeckeWeil.Money.NormLemma.tiass (HeckeWeil.Money.NormLemma.qp 1 0) qq13 (qq16 * qq12)
                                                                                                  have qq459 := HeckeWeil.Money.NormLemma.rr (HeckeWeil.Money.NormLemma.qp 1 0)
                                                                                                  have qq460 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq459 (@HeckeWeil.Money.NormLemma.tr _ _ qq17
                                                                                                    (@HeckeWeil.Money.NormLemma.ticomm qq13 _) (@HeckeWeil.Money.NormLemma.tiass qq16 qq12 qq13))
                                                                                                  have qq461 := HeckeWeil.Money.NormLemma.tr _ _ _ qq457 (HeckeWeil.Money.NormLemma.tr _ _ _ qq458 qq460)
                                                                                                  have qq462 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast qq2 * Nat.cast (stride u * ParamV.t u)) _ (HeckeWeil.Money.Translate.nmul qq2
                                                                                                    (seedBitsV u)) qq461
                                                                                                  have qq463 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ qq6
                                                                                                    (@HeckeWeil.Money.NormLemma.co₂ _ qq5 qq5 _ _ (@HeckeWeil.Money.NormLemma.rr qq5) (@HeckeWeil.Money.NormLemma.qp_nat 99))
                                                                                                    (@HeckeWeil.Money.NormLemma.ticomm qq5 _)) (HeckeWeil.Money.NormLemma.qp_nat 1)
                                                                                                  have qq464 := HeckeWeil.Money.NormLemma.tr _ _ _ qq463 (HeckeWeil.Money.NormLemma.rpnat qq6 1)
                                                                                                  have qq465 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (qq5 * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 2)))) _
                                                                                                    (HeckeWeil.Money.Translate.rpowN (L u) 2) qq464
                                                                                                  have qq466 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1)
                                                                                                    (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq465)
                                                                                                  have qq467 := HeckeWeil.Money.NormLemma.tr _ _ _ qq466 (HeckeWeil.Money.NormLemma.ti1' qq41)
                                                                                                  have qq468 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 1 (L u ^ 2)) qq467
                                                                                                  have qq469 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq462 qq468
                                                                                                  have qq470 := HeckeWeil.Money.NormLemma.tr _ _ _ qq469 (@HeckeWeil.Money.NormLemma.tr _ _ qq49 (@HeckeWeil.Money.NormLemma.tiass _ qq17 qq41)
                                                                                                    (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ qq46 qq459 (@HeckeWeil.Money.NormLemma.ticomm qq17 qq41)))
                                                                                                  have qq471 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ qq454 qq470
                                                                                                  have qq472 := HeckeWeil.Money.Translate.r_le qq3 (4 * seedErrV u) _ _ qq471 (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ qq31
                                                                                                    (@HeckeWeil.Money.NormLemma.qp_nat 3) qq454)
                                                                                                  have qq477 := HeckeWeil.Money.payLeaf 1638400119681 136065 (Real.log 1)
                                                                                                  have qq478 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 24576 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq477
                                                                                                  have qq479 := HeckeWeil.Money.payLeft _ _ _ qq392 _ (HeckeWeil.Money.payLeft _ _ _ qq185 _ qq478)
                                                                                                  let qq480 := qq45 + (qq48 + (qq51 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) + qq373)
                                                                                                  have qq481 := HeckeWeil.Money.payLeaf 24576 136065 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                                  have qq482 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1638400119681 (Real.log 1)) _ qq481
                                                                                                  have qq483 := HeckeWeil.Money.payLeft _ _ _ qq392 _ (HeckeWeil.Money.payLeft _ _ _ qq185 _ qq482)
                                                                                                  let qq484 := HeckeWeil.Money.scale 160641 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1638400119681
                                                                                                    (Real.log 1) + qq185 + qq392
                                                                                                  have qq485 := HeckeWeil.Money.payScale 136065 1 (HeckeWeil.Money.scale 24576 (Real.log
                                                                                                    (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1638400119681 (Real.log 1) + qq185 + qq392 + qq480) (qq484 + qq480) (Real.log
                                                                                                    (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq480 _ qq483)
                                                                                                  have qq486 := HeckeWeil.Money.payLeaf 0 136065 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                                                  have qq487 := HeckeWeil.Money.payRight _ _ _ qq48 _ (HeckeWeil.Money.payRight _ _ _ qq51 _ qq486)
                                                                                                  have qq488 := HeckeWeil.Money.payRight _ _ _ qq45 _ (HeckeWeil.Money.payLeft _ _ _ qq373 _ qq487)
                                                                                                  have qq489 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq485 (HeckeWeil.Money.payRight _ _ _ qq484 _ qq488)
                                                                                                  have qq495 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 19320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                                                                                    (HeckeWeil.Money.payLeaf 13385692 5000 1)
                                                                                                  have qq499 := fun (qq490 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                                                    (qq491 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) =>
                                                                                                    have qq493 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1932 6931 _ _ _ (@HeckeWeil.Money.payLeft 13390692 _ _ _ _
                                                                                                    (@HeckeWeil.Money.payLeaf 0 13390692 _))) (@HeckeWeil.Money.payScale 1932 10000 _ _ _ (@HeckeWeil.Money.payRight 19320000 _ _ _ _
                                                                                                    (@HeckeWeil.Money.payLeaf 19320000 19320000 _))) qq490 :); have qq494 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                                                                                    (@HeckeWeil.Money.payScale 1931 10000 _ _ _ (@HeckeWeil.Money.payRight 19310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19330000 19310000 _)))
                                                                                                    (@HeckeWeil.Money.payScale 1931 6932 _ _ _ (@HeckeWeil.Money.payLeft 13385692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 13385692 _))) qq491 :);
                                                                                                    have qq498 := (fun (qq492 : HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) =>
                                                                                                    have qq496 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 5000 2 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
                                                                                                    (@HeckeWeil.Money.payLeaf 19320000 10000 _))) qq495 qq492 :); have qq497 := (HeckeWeil.Money.stepTT _ _ _ qq493
                                                                                                    (HeckeWeil.Money.stepTL _ _ _ qq494 qq496) :); (HeckeWeil.Money.crash _ qq497 :) :); (HeckeWeil.Money.refuteLe _ _ qq498 :)
                                                                                                  have qq500 := HeckeWeil.Money.protectCut _ qq499 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                                                                  have qq501 := HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 2 (Real.log
                                                                                                    (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ qq355 1) HeckeWeil.Money.DB.onePos qq500
                                                                                                  have qq502 := HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq480 _ qq479) qq489 qq501
                                                                                                  have qq504 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 160641 (Real.log
                                                                                                    (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1638400119681 (Real.log 1)) _
                                                                                                    (@HeckeWeil.Money.payRight 819199987712 _ _ qq163 qq27 (@HeckeWeil.Money.payRight 819199987712 _ qq149 qq26 qq27
                                                                                                    (@HeckeWeil.Money.payLeaf 12288 819199987712 qq27)))
                                                                                                  have qq505 := HeckeWeil.Money.payLeft _ _ _ (qq45 + (qq52 + qq373)) _ (HeckeWeil.Money.payLeft _ _ _ qq392 _ qq504)
                                                                                                  have qq506 := HeckeWeil.Money.payRight _ _ _ qq52 _ (@HeckeWeil.Money.payRight 819199987712 qq343 _ qq55 qq57
                                                                                                    (@HeckeWeil.Money.payLeft 819199987712 qq127 _ _ qq57 (@HeckeWeil.Money.payLeaf 0 819199987712 qq57)))
                                                                                                  let qq507 := qq26 + HeckeWeil.Money.scale 12288 qq27
                                                                                                  have qq508 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 160641 (Real.log
                                                                                                    (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1638400119681 (Real.log 1) + (qq163 + qq507) + qq392) _
                                                                                                    (HeckeWeil.Money.payRight _ _ _ qq45 _ qq506)
                                                                                                  let qq510 : ℝ := Nat.cast u.Y
                                                                                                  have qq513 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 qq56) _ (HeckeWeil.Money.payLeaf 0 1 qq510)
                                                                                                  have qq514 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq12) _ qq513
                                                                                                  have qq515 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq510) _ (HeckeWeil.Money.payLeaf 1 1 qq56)
                                                                                                  have qq516 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq12) _ qq515
                                                                                                  have qq521 := fun (qq509 : qq510 ≤ qq56) (qq511 : qq12 ≤ qq510) => have qq517 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq514 qq516 qq509 :);
                                                                                                    have qq520 := (fun (qq512 : qq56 < qq12) => have qq518 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 0 _ _ _ qq56 qq12 qq516
                                                                                                    (@HeckeWeil.Money.payLeft 1 _ _ _ qq12 (@HeckeWeil.Money.payLeaf 1 1 qq12)) qq512) (@HeckeWeil.Money.payLe 1 _ _ _ qq12 qq510
                                                                                                    (@HeckeWeil.Money.payLeft 1 _ _ _ qq12 (@HeckeWeil.Money.payLeaf 1 1 qq12)) qq514 qq511) :); (HeckeWeil.Money.crash _
                                                                                                    (HeckeWeil.Money.stepLT _ _ _ qq517 qq518) :) :); (HeckeWeil.Money.refuteLt _ _ qq520 :)
                                                                                                  have qq522 := HeckeWeil.Money.Translate.rdiv (Nat.cast 1) (10 ^ 8)
                                                                                                  have qq523 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 7)
                                                                                                  have qq524 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 7
                                                                                                  have qq525 := HeckeWeil.Money.NormLemma.qp_pow 9 0 8 99999999 0 rfl
                                                                                                  have qq526 := HeckeWeil.Money.NormLemma.tr _ _ _ qq523 (HeckeWeil.Money.NormLemma.tr _ _ _ qq524 qq525)
                                                                                                  have qq527 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 8) qq526
                                                                                                  have qq528 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq527)
                                                                                                    (HeckeWeil.Money.NormLemma.qp_inv 99999999 0)
                                                                                                  have qq529 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq528
                                                                                                  have qq530 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 99999999)
                                                                                                  have qq531 := HeckeWeil.Money.NormLemma.tr _ _ _ qq522 (HeckeWeil.Money.NormLemma.tr _ _ _ qq529 qq530)
                                                                                                  have qq532 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1 8) qq531
                                                                                                  have qq533 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq16) qq532
                                                                                                  have qq534 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq510) qq533
                                                                                                  have qq535 := HeckeWeil.Money.Translate.yes _ _ qq534 (y_small u)
                                                                                                  have qq536 := HeckeWeil.Money.Translate.n_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq12) (HeckeWeil.Money.NormLemma.rr qq510)
                                                                                                  have qq537 := HeckeWeil.Money.Translate.yes _ _ qq536 (And.right (stride_bounds u))
                                                                                                  have qq538 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right qq12) _ _ _ (HeckeWeil.Money.Bridge.right qq56) qq155
                                                                                                    (HeckeWeil.Money.protectCut _ qq521 qq535 qq537)
                                                                                                  have qq539 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq505 qq508 qq538
                                                                                                  have qq540 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 160641 (Real.log
                                                                                                    (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1638400119681 (Real.log 1)) _ (HeckeWeil.Money.payLeft _ _ _ qq507 _ qq148)
                                                                                                  have qq541 := HeckeWeil.Money.payLeft _ _ _ (qq45 + (qq52 + (qq55 + (HeckeWeil.Money.scale 819199987712 qq57 + HeckeWeil.Money.scale 20480
                                                                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)))))) _ (HeckeWeil.Money.payLeft _ _ _ qq392 _ qq540)
                                                                                                  have qq542 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _
                                                                                                    (HeckeWeil.Money.payLeaf 819199987712 12288 qq57)
                                                                                                  have qq543 := HeckeWeil.Money.payRight _ _ _ qq52 _ (HeckeWeil.Money.payRight _ _ _ qq55 _ qq542)
                                                                                                  let qq544 := qq24 + qq507
                                                                                                  have qq545 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 160641 (Real.log
                                                                                                    (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1638400119681 (Real.log 1) + qq544 + qq392) _
                                                                                                    (HeckeWeil.Money.payRight _ _ _ qq45 _ qq543)
                                                                                                  have qq552 := fun (qq546 : qq510 ≤ qq56) (qq547 : qq13 ≤ qq510) => have qq551 := (fun (qq548 : qq56 < qq13) =>
                                                                                                    have qq549 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 0 _ _ _ qq56 qq13 (@HeckeWeil.Money.payRight 1 _ _ _ qq56 qq515)
                                                                                                    (@HeckeWeil.Money.payLeft 1 _ _ _ qq13 (@HeckeWeil.Money.payLeaf 1 1 qq13)) qq548) (@HeckeWeil.Money.payLe 1 _ _ _ qq13 qq510
                                                                                                    (@HeckeWeil.Money.payLeft 1 _ _ _ qq13 (@HeckeWeil.Money.payLeaf 1 1 qq13)) (@HeckeWeil.Money.payRight 1 _ _ _ qq510 qq513) qq547) :);
                                                                                                    have qq550 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ qq510 qq56 (@HeckeWeil.Money.payRight 1 _ _ _ qq510 qq513)
                                                                                                    (@HeckeWeil.Money.payRight 1 _ _ _ qq56 qq515) qq546) qq549 :); (HeckeWeil.Money.crash _ qq550 :) :); (HeckeWeil.Money.refuteLt _ _ qq551 :)
                                                                                                  have qq553 := HeckeWeil.Money.Translate.n_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq13) (HeckeWeil.Money.NormLemma.rr qq510)
                                                                                                  have qq554 := HeckeWeil.Money.Translate.yes _ _ qq553 (And.right (dim_bounds u))
                                                                                                  have qq555 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right qq13) _ _ _ (HeckeWeil.Money.Bridge.right qq56) qq158
                                                                                                    (HeckeWeil.Money.protectCut _ qq552 qq535 qq554)
                                                                                                  have qq556 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq541 qq545 qq555
                                                                                                  have qq557 := HeckeWeil.Money.payLeaf 819200144257 819199975424 (Real.log 1)
                                                                                                  have qq558 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 160641 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq557
                                                                                                  have qq559 := HeckeWeil.Money.payLeft _ _ _ qq392 _ (HeckeWeil.Money.payLeft _ _ _ qq544 _ qq558)
                                                                                                  have qq560 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 160641 (Real.log
                                                                                                    (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 819200144257 (Real.log 1)) _
                                                                                                    (@HeckeWeil.Money.payRight 819199975424 qq507 _ qq24 qq27 (@HeckeWeil.Money.payRight 819199975424 _ qq28 qq26 qq27
                                                                                                    (@HeckeWeil.Money.payLeaf 12288 819199975424 qq27)))
                                                                                                  have qq561 := HeckeWeil.Money.payLeft _ _ _ qq60 _ (HeckeWeil.Money.payLeft _ _ _ qq392 _ qq560)
                                                                                                  have qq562 := HeckeWeil.Money.DB.logPosLe _ _ HeckeWeil.Money.DB.onePos qq154
                                                                                                  have qq563 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq60 _ qq559) qq561 qq562
                                                                                                  have qq564 := HeckeWeil.Money.stepLL _ _ _ qq539 (HeckeWeil.Money.stepLL _ _ _ qq556 qq563)
                                                                                                  have qq567 := fun (qq1 : ¬qq3 ≤ 4 * seedErrV u) => have qq473 := (HeckeWeil.Money.refuteLe _ _
                                                                                                    (HeckeWeil.Money.Translate.no _ _ qq472 qq1) :); have qq474 := (HeckeWeil.Money.protectCut _ qq444 (HeckeWeil.Money.DB.mulScale 3 0 qq31)
                                                                                                    (HeckeWeil.Money.NormLemma.rr qq408) qq473 qq298 :); have qq475 := (HeckeWeil.Money.Bridge.cmpLt _ _ _
                                                                                                    (HeckeWeil.Money.Bridge.right qq34) _ qq412 _ (@HeckeWeil.Money.Bridge.dyadic _ qq49 qq50
                                                                                                    (@HeckeWeil.Money.Bridge.right qq49) 1) qq299 qq474 :); have qq476 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq394
                                                                                                    (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq400 qq403) qq475 :); have qq503 := (HeckeWeil.Money.stepLT _ _ _ qq390
                                                                                                    (HeckeWeil.Money.stepTT _ _ _ qq476 qq502) :); have qq565 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ qq318 qq368)
                                                                                                    (HeckeWeil.Money.stepTL _ _ _ qq503 qq564) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq262 qq565) :)
                                                                                                  exact Classical.byContradiction qq567))⟩
  refine scheduleV (seedGrid_dvdV u) (seedBits_specV u) (l.y.relabel D.arena.iso.toEquiv) P ?_ ?_
  · have hb : m.Ch l.y.bits (m.f u.base (baseV D l)) :=
      m.ch_f u.base (base_balV (D := D) l) ((center_depV ..).map _)
    obtain ⟨z,hz,he⟩ := hb
    refine ⟨m.f u.base (baseV D l),⟨z,1,hz,.one,.one,by simp, by rw [t.act_one,warp_one]; exact he.symm⟩,?_⟩
    rw [Nat.cast_zero,zero_mul,add_zero]
    exact c.startV hm l
  · rintro n p hg hb ⟨Y,⟨z,f,hz,hf,hq,hc,e⟩,hd⟩ x
    obtain ⟨x,rfl⟩ := D.arena.iso.surjective x
    let g := (FrameV.tor J q x).test p.gate
    have hv := FrameV.tor_valid J q (seedGrid_dvdV u) (seed_fitsV u hs).1 hj x
    have ha : t.Auto l.y.bits g := hv.auto t hg
    have hon : OnPort q g := ⟨_,FrameV.tor_eq ..⟩
    refine ⟨warp (t.act g) Y, ⟨z,g*f,hz,ha.mul hf,hon.mul hq,
      (ha.good.cost_mul_le hf.good).trans ((add_le_add (hv.test_cost p.gate) hc).trans
        (le_of_eq (by push_cast; ring))), ?_⟩, ?_⟩
    · rw [e,t.act_mul ha.rat hf.rat,warp_mul ha.bij hf.bij]

    · have h := c.dist_torV hm J (dvd_seedGridV u) le_rfl p (C := 1) zero_lt_one
        (fun w => by exact_mod_cast hb w) (seed_fitsV u hs)
        (by (set_option backward.isDefEq.respectTransparency false in
             have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
             let qq3 := 2 * seedScaleV u s * L u ^ 1000
             let qq4 : ℝ := Nat.cast (rowsV u)
             let qq5 : ℝ := Nat.cast (cellsV u)
             have qq6 := HeckeWeil.Money.payLeaf 40960000 40960000 (Real.log qq5)
             let qq7 := Real.log (Nat.cast (Param.r u.base))
             let qq8 := Real.log qq7
             let qq9 := HeckeWeil.Money.scale 79175680000 qq8
             let qq10 := qq5⁻¹
             let qq11 := Real.log qq10
             let qq12 := HeckeWeil.Money.scale 158351360000 (Real.log 1) + HeckeWeil.Money.scale 40960000 qq11
             have qq13 := HeckeWeil.Money.payRight _ _ _ qq12 _ (HeckeWeil.Money.payLeft _ _ _ qq9 _ qq6)
             have qq14 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5488458137600000000000000000000000000000000000000000000000000000000000000000000000000000000000000001766130858550492 1 + (HeckeWeil.Money.scale 79175680000
               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 7917568000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002548320110600000
               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq13
             let qq15 := HeckeWeil.Money.NormLemma.qp 99 0 * qq7
             let qq16 := Real.log qq15
             let qq17 := HeckeWeil.Money.scale 123002880000 qq16 + HeckeWeil.Money.scale 79175680000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
             let qq18 := qq15 ^ 2000
             let qq19 := Real.log qq18
             let qq20 := qq4 * s
             let qq21 := Real.log qq20
             let qq22 := HeckeWeil.Money.scale 40960000 qq21
             let qq23 := HeckeWeil.Money.scale 40960000 qq19 + qq22
             let qq24 := qq17 + qq23
             let qq25 := HeckeWeil.Money.scale 40960000 (Real.log qq4) + HeckeWeil.Money.scale 40960000 (Real.log s)
             let qq26 := qq18 * qq20
             let qq27 := Real.log qq26
             let qq28 := HeckeWeil.Money.scale 40960000 qq27
             let qq29 := Real.log (qq10 * qq26)
             let qq30 := HeckeWeil.Money.scale 40960000 qq29
             let qq31 := qq28 + qq30
             let qq32 := qq25 + qq31
             let qq33 := qq24 + qq32
             let qq34 := qq15 ^ 1000
             let qq35 := Real.log qq34
             let qq36 := HeckeWeil.Money.scale 40960000 qq35
             let qq37 := qq15 ^ 1003
             let qq38 := Real.log qq37
             let qq39 := HeckeWeil.Money.scale 40960000 qq38
             let qq40 := qq37⁻¹
             let qq41 := Real.log qq40
             let qq42 := qq39 + HeckeWeil.Money.scale 40960000 qq41
             let qq43 := qq36 + qq42
             let qq44 := qq40 * s
             let qq45 := Real.log qq44
             let qq46 := qq34 * qq44
             let qq47 := HeckeWeil.Money.scale 40960000 (Real.log qq46)
             let qq48 := HeckeWeil.Money.scale 40960000 qq45 + qq47
             let qq49 := HeckeWeil.Money.NormLemma.qp 1 0 * qq46
             let qq50 := Real.log qq49
             let qq51 := HeckeWeil.Money.scale 40960000 qq50
             let qq52 := qq48 + (qq51 + HeckeWeil.Money.scale 79175680000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
             let qq53 := qq43 + qq52
             let qq54 : ℝ := Nat.cast u.base.t
             let qq55 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * qq54
             let qq56 := Real.log qq55
             let qq57 := HeckeWeil.Money.scale 79175680000 qq56
             let qq58 := Real.log qq54
             let qq59 := qq57 + HeckeWeil.Money.scale 79175680000 qq58
             let qq60 := qq15 ^ 70
             let qq61 := Real.log qq60
             let qq62 := HeckeWeil.Money.scale 40960000 qq61
             let qq63 := qq60 * qq4
             let qq64 := Real.log qq63
             let qq65 := HeckeWeil.Money.scale 40960000 qq64
             let qq66 := qq62 + qq65
             let qq67 := qq59 + qq66
             let qq68 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 * qq63)
             let qq69 := HeckeWeil.Money.scale 40960000 qq68
             let qq70 := qq69 + HeckeWeil.Money.scale 79175680000 (Real.log (Real.exp
               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 79175680000 (Real.log
               (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 79175680000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))
             let qq71 := qq67 + qq70
             let qq72 := qq53 + qq71
             have qq73 := HeckeWeil.Money.payLeft _ _ _ qq72 _ (HeckeWeil.Money.payLeft _ _ _ qq33 _ qq14)
             have qq74 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 158351360000 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 40960000 40960000 qq11)
             let qq75 := HeckeWeil.Money.scale 81920000 (Real.log qq5)
             let qq76 := qq75 + qq9
             have qq77 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5488458137600000000000000000000000000000000000000000000000000000000000000000000000000000000000000001766130858550492 1 + (HeckeWeil.Money.scale 79175680000
               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 7917568000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002548320110600000
               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ qq76 _ qq74)
             have qq78 := HeckeWeil.Money.payLeft _ _ _ qq72 _ (HeckeWeil.Money.payLeft _ _ _ qq33 _ qq77)
             have qq79 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ qq73) qq78 (HeckeWeil.Money.flipEq _ _ (Real.log_inv qq5))
             have qq80 := HeckeWeil.Money.payLeaf 41082880000 81920000000 qq16
             have qq81 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 79175680000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ qq80
             have qq82 := HeckeWeil.Money.payLeft _ _ _ qq32 _ (HeckeWeil.Money.payLeft _ _ _ qq23 _ qq81)
             let qq83 := HeckeWeil.Money.scale 81920000 qq11
             let qq84 := HeckeWeil.Money.scale 158351360000 (Real.log 1) + qq83 + qq76
             let qq85 := HeckeWeil.Money.scale 5488458137600000000000000000000000000000000000000000000000000000000000000000000000000000000000000001766130858550492 1 + (HeckeWeil.Money.scale 79175680000
               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 7917568000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002548320110600000
               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq84
             have qq86 := HeckeWeil.Money.payLeft _ _ _ qq72 _ (HeckeWeil.Money.payRight _ _ _ qq85 _ qq82)
             let qq87 := HeckeWeil.Money.scale 41082880000 qq16 + HeckeWeil.Money.scale 79175680000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
             have qq88 := HeckeWeil.Money.payScale 40960000 2000 (qq85 + (qq87 + qq23 + qq32) + qq72) (qq85 + qq33 + qq72) qq16 qq86
             have qq89 := HeckeWeil.Money.payLeft _ _ _ qq32 _ (@HeckeWeil.Money.payRight 40960000 qq23 _ qq87 qq19 (@HeckeWeil.Money.payLeft 40960000 _ _ qq22 qq19 (@HeckeWeil.Money.payLeaf 40960000 40960000 qq19)))
             have qq90 := HeckeWeil.Money.payLeft _ _ _ qq72 _ (HeckeWeil.Money.payRight _ _ _ qq85 _ qq89)
             have qq91 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq88 qq90 (@HeckeWeil.Money.flipEq qq19 _ (@HeckeWeil.Money.DB.powLog qq15 2000))
             have qq92 := HeckeWeil.Money.payLeft _ _ _ qq71 _ (@HeckeWeil.Money.payLeft 40960000 _ qq43 qq52 qq35 (@HeckeWeil.Money.payLeft 40960000 _ qq36 qq42 qq35 (@HeckeWeil.Money.payLeaf 0 40960000 qq35)))
             let qq93 := HeckeWeil.Money.scale 81920000 qq19
             let qq94 := qq93 + qq22
             let qq95 := qq85 + (qq87 + qq94 + qq32)
             have qq96 := HeckeWeil.Money.payLeft _ _ _ qq32 _ (@HeckeWeil.Money.payLeft 40960000000 qq87 _ qq94 qq16 (@HeckeWeil.Money.payLeft 40960000000 _ _ _ qq16 (@HeckeWeil.Money.payLeaf 41082880000 40960000000 qq16)))
             let qq97 := HeckeWeil.Money.scale 0 qq35
             let qq98 := qq97 + qq42 + qq52 + qq71
             have qq99 := HeckeWeil.Money.payLeft _ _ _ qq98 _ (HeckeWeil.Money.payRight _ _ _ qq85 _ qq96)
             let qq100 := qq85 + (HeckeWeil.Money.scale 82042880000 qq16 + HeckeWeil.Money.scale 79175680000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq94 + qq32) + qq98
             have qq101 := HeckeWeil.Money.payScale 40960000 1000 (qq95 + qq98) qq100 qq16 qq99
             have qq102 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq95 _ qq92) qq101 (@HeckeWeil.Money.weakenEq qq35 _ (@HeckeWeil.Money.DB.powLog qq15 1000))
             have qq103 := HeckeWeil.Money.stepLL _ _ _ qq79 (HeckeWeil.Money.stepLL _ _ _ qq91 qq102)
             have qq104 := HeckeWeil.Money.payLeaf 40960000000 41082880000 qq16
             have qq105 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 79175680000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ qq104
             have qq106 := HeckeWeil.Money.payLeft _ _ _ qq32 _ (HeckeWeil.Money.payLeft _ _ _ qq94 _ qq105)
             have qq107 := HeckeWeil.Money.payLeft _ _ _ qq98 _ (HeckeWeil.Money.payRight _ _ _ qq85 _ qq106)
             let qq108 := qq85 + (HeckeWeil.Money.scale 40960000000 qq16 + HeckeWeil.Money.scale 79175680000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq94 + qq32)
             have qq109 := HeckeWeil.Money.payScale 40960000 1003 (qq108 + qq98) qq100 qq16 qq107
             have qq110 := HeckeWeil.Money.payLeft _ _ _ qq52 _ (@HeckeWeil.Money.payRight 40960000 qq42 _ qq97 qq38 (@HeckeWeil.Money.payLeft 40960000 qq39 _ _ qq38 (@HeckeWeil.Money.payLeaf 40960000 40960000 qq38)))
             have qq111 := HeckeWeil.Money.payRight _ _ _ qq108 _ (HeckeWeil.Money.payLeft _ _ _ qq71 _ qq110)
             have qq112 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq109 qq111 (@HeckeWeil.Money.flipEq qq38 _ (@HeckeWeil.Money.DB.powLog qq15 1003))
             have qq113 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 qq38) _ (HeckeWeil.Money.payLeaf 0 40960000 qq41)
             have qq114 := HeckeWeil.Money.payLeft _ _ _ qq52 _ (HeckeWeil.Money.payRight _ _ _ qq97 _ qq113)
             have qq115 := HeckeWeil.Money.payRight _ _ _ qq108 _ (HeckeWeil.Money.payLeft _ _ _ qq71 _ qq114)
             let qq116 := HeckeWeil.Money.scale 0 qq41
             have qq117 := HeckeWeil.Money.payLeft 40960000 qq39 (HeckeWeil.Money.scale 81920000 qq38) qq116 qq38 (HeckeWeil.Money.payLeaf 40960000 40960000 qq38)
             have qq118 := HeckeWeil.Money.payLeft _ _ _ qq52 _ (HeckeWeil.Money.payRight _ _ _ qq97 _ qq117)
             have qq119 := HeckeWeil.Money.payRight _ _ _ qq108 _ (HeckeWeil.Money.payLeft _ _ _ qq71 _ qq118)
             have qq120 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq115 (HeckeWeil.Money.payNeg _ _ _ _ qq119) (@HeckeWeil.Money.weakenEq qq41 _ (@Real.log_inv qq37))
             have qq121 := HeckeWeil.Money.payLeft _ _ _ qq70 _ (@HeckeWeil.Money.payRight 40960000 _ qq66 qq59 qq61 (@HeckeWeil.Money.payLeft 40960000 _ qq62 qq65 qq61 (@HeckeWeil.Money.payLeaf 0 40960000 qq61)))
             let qq122 := qq39 + qq116
             let qq123 := qq97 + qq122
             let qq124 := qq123 + qq52
             have qq125 := HeckeWeil.Money.payRight _ _ _ qq108 _ (HeckeWeil.Money.payRight _ _ _ qq124 _ qq121)
             have qq126 := HeckeWeil.Money.payLeaf 40960000000 2867200000 qq16
             have qq127 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 79175680000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ qq126
             have qq128 := HeckeWeil.Money.payLeft _ _ _ qq32 _ (HeckeWeil.Money.payLeft _ _ _ qq94 _ qq127)
             let qq129 := HeckeWeil.Money.scale 0 qq61
             let qq130 := qq59 + (qq129 + qq65)
             let qq131 := qq124 + (qq130 + qq70)
             have qq132 := HeckeWeil.Money.payLeft _ _ _ qq131 _ (HeckeWeil.Money.payRight _ _ _ qq85 _ qq128)
             let qq133 := HeckeWeil.Money.scale 43827200000 qq16
             let qq134 := qq133 + HeckeWeil.Money.scale 79175680000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq94 + qq32
             let qq135 := qq85 + qq134 + qq131
             have qq136 := HeckeWeil.Money.payScale 40960000 70 (qq108 + qq131) qq135 qq16 qq132
             have qq137 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq125 qq136 (@HeckeWeil.Money.weakenEq qq61 _ (@HeckeWeil.Money.DB.powLog qq15 70))
             have qq138 := HeckeWeil.Money.payLeaf 5487666380800000000000000000000000000000000000000000000000000000000000000000000000000000000000000001766130858550492 791756800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
             have qq139 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 79175680000
               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 7917568000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002548320110600000
               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq138
             have qq140 := HeckeWeil.Money.payLeft _ _ _ qq134 _ (HeckeWeil.Money.payLeft _ _ _ qq84 _ qq139)
             let qq141 := HeckeWeil.Money.scale 5487666380800000000000000000000000000000000000000000000000000000000000000000000000000000000000000001766130858550492 1 + (HeckeWeil.Money.scale 79175680000
               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 7917568000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002548320110600000
               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq84 + qq134
             let qq142 := qq141 + qq131
             have qq143 := HeckeWeil.Money.payScale 79175680000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 qq142 qq135 1 (HeckeWeil.Money.payLeft _ _ _ qq131 _ qq140)
             have qq144 := HeckeWeil.Money.payLeaf 79175680000 79175680000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
             have qq145 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7917568000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002548320110600000 (Real.log
               (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq144
             have qq146 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5487666380800000000000000000000000000000000000000000000000000000000000000000000000000000000000000001766130858550492 1) _ qq145
             have qq147 := HeckeWeil.Money.payLeft _ _ _ qq134 _ (HeckeWeil.Money.payLeft _ _ _ qq84 _ qq146)
             have qq148 := HeckeWeil.Money.payScale 79175680000 1 qq142
               (HeckeWeil.Money.scale 5487666380800000000000000000000000000000000000000000000000000000000000000000000000000000000000000001766130858550492 1 + (HeckeWeil.Money.scale 158351360000
               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 7917568000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002548320110600000
               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq84 + qq134 + qq131) (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
               (HeckeWeil.Money.payLeft _ _ _ qq131 _ qq147)
             have qq149 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq143 qq148 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
             have qq150 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq112 qq120) (HeckeWeil.Money.stepLL _ _ _ qq137 qq149)
             have qq151 := HeckeWeil.Money.payLeaf 79175680000 79175680000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
             have qq152 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 79175680000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 79175680000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _
               (HeckeWeil.Money.payRight _ _ _ qq69 _ qq151)
             have qq153 := HeckeWeil.Money.payRight _ _ _ qq124 _ (HeckeWeil.Money.payRight _ _ _ qq130 _ qq152)
             have qq154 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq131 _ qq147) (HeckeWeil.Money.payRight _ _ _ qq141 _ qq153) (@HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
             have qq155 := HeckeWeil.Money.payLeaf 158351360000 158351360000 (Real.log 1)
             have qq156 := HeckeWeil.Money.payLeft _ _ _ qq76 _ (HeckeWeil.Money.payLeft _ _ _ qq83 _ qq155)
             have qq157 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5487666380800000000000000000000000000000000000000000000000000000000000000000000000000000000000000001766130858550492 1 + (HeckeWeil.Money.scale 79175680000
               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 7917568000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002548320110600000
               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq156
             let qq158 := qq69 + HeckeWeil.Money.scale 158351360000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
             have qq159 := HeckeWeil.Money.payLeft _ _ _ (qq124 + (qq130 + (qq158 + (HeckeWeil.Money.scale 79175680000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 79175680000 (Real.log
               (HeckeWeil.Money.NormLemma.qp 3 0)))))) _ (HeckeWeil.Money.payLeft _ _ _ qq134 _ qq157)
             have qq160 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 158351360000 _) qq159 (HeckeWeil.Money.flipEq _ _ Real.log_one)
             have qq161 := HeckeWeil.Money.payLeaf 0 79175680000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
             have qq162 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq161
             have qq163 := HeckeWeil.Money.payRight _ _ _ qq130 _ (HeckeWeil.Money.payRight _ _ _ qq158 _ qq162)
             let qq164 := HeckeWeil.Money.scale 5487666380800000000000000000000000000000000000000000000000000000000000000000000000000000000000000001766130858550492 1 + (HeckeWeil.Money.scale 79175680000
               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 7917568000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002548320110600000
               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 316702720000 (Real.log 1) + qq83 + qq76)
             let qq165 := qq164 + qq134
             have qq166 := HeckeWeil.Money.payRight _ _ _ qq165 _ (HeckeWeil.Money.payRight _ _ _ qq124 _ qq163)
             let qq167 := qq124 + (qq130 + (qq158 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
             have qq168 := HeckeWeil.Money.payScale 79175680000 1 (qq165 + qq167) (qq165 + (qq124 + (qq130 + (qq158 + (HeckeWeil.Money.scale 79175680000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0 (Real.log
               (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) qq166
             have qq169 := HeckeWeil.Money.payLeaf 0 79175680000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
             have qq170 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 79175680000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ qq169
             have qq171 := HeckeWeil.Money.payRight _ _ _ qq130 _ (HeckeWeil.Money.payRight _ _ _ qq158 _ qq170)
             have qq172 := HeckeWeil.Money.payRight _ _ _ qq165 _ (HeckeWeil.Money.payRight _ _ _ qq124 _ qq171)
             have qq173 := HeckeWeil.Money.payLeaf 79175680000 79175680000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
             have qq174 := HeckeWeil.Money.payLeft _ _ _ qq94 _ (HeckeWeil.Money.payRight _ _ _ qq133 _ qq173)
             have qq175 := HeckeWeil.Money.payRight _ _ _ qq164 _ (HeckeWeil.Money.payLeft _ _ _ qq32 _ qq174)
             have qq176 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq168 qq172) (HeckeWeil.Money.payLeft _ _ _ qq167 _ qq175) (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl))
             have qq177 := HeckeWeil.Money.stepLL _ _ _ qq154 (HeckeWeil.Money.stepLL _ _ _ qq160 qq176)
             have qq178 := HeckeWeil.Money.payLeaf 7917568000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002548161759240000 158351360000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
             have qq179 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 79175680000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq178
             have qq180 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5487666380800000000000000000000000000000000000000000000000000000000000000000000000000000000000000001766130858550492 1) _ qq179
             let qq181 := HeckeWeil.Money.scale 237527040000 (Real.log 1) + qq83
             let qq182 := qq181 + qq76
             let qq183 := qq133 + HeckeWeil.Money.scale 158351360000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
             let qq184 := qq183 + qq94
             let qq185 := qq184 + qq32
             have qq186 := HeckeWeil.Money.payLeft _ _ _ qq185 _ (HeckeWeil.Money.payLeft _ _ _ qq182 _ qq180)
             let qq187 := HeckeWeil.Money.scale 5487666380800000000000000000000000000000000000000000000000000000000000000000000000000000000000000001766130858550492 1 + (HeckeWeil.Money.scale 79175680000
               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 7917568000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002548161759240000
               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq182 + qq185
             have qq188 := HeckeWeil.Money.payScale 79175680000 2 (qq187 + qq167)
               (HeckeWeil.Money.scale 5487666380800000000000000000000000000000000000000000000000000000000000000000000000000000000000000001766130858550492 1 + (HeckeWeil.Money.scale 79175680000
               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 7917568000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002548320110600000
               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq182 + qq185 + qq167) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq167 _ qq186)
             have qq189 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5487666380800000000000000000000000000000000000000000000000000000000000000000000000000000000000000001766130858550492 1 + (HeckeWeil.Money.scale 79175680000
               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 7917568000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002548320110600000
               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@HeckeWeil.Money.payLeft 79175680000 qq181 _ qq76 _ (@HeckeWeil.Money.payLeft 79175680000 _ _ qq83 _ (@HeckeWeil.Money.payLeaf 237527040000 79175680000 _)))
             have qq190 := HeckeWeil.Money.payLeft _ _ _ qq167 _ (HeckeWeil.Money.payLeft _ _ _ qq185 _ qq189)
             have qq191 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ qq169
             have qq192 := HeckeWeil.Money.payRight _ _ _ qq130 _ (HeckeWeil.Money.payRight _ _ _ qq158 _ qq191)
             have qq193 := HeckeWeil.Money.payRight _ _ _ qq187 _ (HeckeWeil.Money.payRight _ _ _ qq124 _ qq192)
             have qq194 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq188 qq190) qq193 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl))
             have qq195 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 79175680000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeaf 0 40960000 qq50)
             have qq196 := HeckeWeil.Money.payRight _ _ _ qq123 _ (HeckeWeil.Money.payRight _ _ _ qq48 _ qq195)
             let qq197 := qq158 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 79175680000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))
             let qq198 := qq130 + qq197
             have qq199 := HeckeWeil.Money.payRight _ _ _ qq187 _ (HeckeWeil.Money.payLeft _ _ _ qq198 _ qq196)
             have qq200 := HeckeWeil.Money.payLeaf 7917568000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002548161759240000 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
             have qq201 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 79175680000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq200
             have qq202 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5487666380800000000000000000000000000000000000000000000000000000000000000000000000000000000000000001766130858550492 1) _ qq201
             have qq203 := HeckeWeil.Money.payLeft _ _ _ qq185 _ (HeckeWeil.Money.payLeft _ _ _ qq182 _ qq202)
             let qq204 := HeckeWeil.Money.scale 0 qq50
             let qq205 := qq204 + HeckeWeil.Money.scale 79175680000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
             let qq206 := qq48 + qq205
             have qq207 := HeckeWeil.Money.payLeft _ _ _ (qq123 + qq206 + qq198) _ qq203
             have qq208 := HeckeWeil.Money.payRight _ _ _ qq123 _ (@HeckeWeil.Money.payLeft 40960000 qq48 _ qq205 _ (@HeckeWeil.Money.payRight 40960000 qq47 _ _ _ (@HeckeWeil.Money.payLeaf 40960000 40960000 _)))
             let qq209 := HeckeWeil.Money.scale 5487666380800000000000000000000000000000000000000000000000000000000000000000000000000000000000000001766130858550492 1 + (HeckeWeil.Money.scale 79175680000
               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 7917568000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002548161800200000
               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq182
             let qq210 := qq209 + qq185
             have qq211 := HeckeWeil.Money.payRight _ _ _ qq210 _ (HeckeWeil.Money.payLeft _ _ _ qq198 _ qq208)
             have qq212 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr qq5)
             have qq213 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame qq5) qq212
             have qq214 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr qq4)
             have qq215 := HeckeWeil.Money.DB.mulNN _ _ qq214 (HeckeWeil.Money.relax _ _ hs)
             have qq216 := HeckeWeil.Money.DB.mulNN _ _ (HeckeWeil.Money.DB.evenNN qq15 1000) qq215
             have qq217 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ qq15 (@HeckeWeil.Money.NormLemma.co₂ _ qq7 qq7 _ _ (@HeckeWeil.Money.NormLemma.rr qq7) (@HeckeWeil.Money.NormLemma.qp_nat 99))
               (@HeckeWeil.Money.NormLemma.ticomm qq7 _)) (HeckeWeil.Money.NormLemma.qp_nat 1002)
             have qq218 := HeckeWeil.Money.NormLemma.tr _ _ _ qq217 (HeckeWeil.Money.NormLemma.rpnat qq15 1002)
             let qq219 := qq7 * 100
             have qq220 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) qq219 (Nat.cast (OfNat.ofNat (nat_lit 1003)))) _ (HeckeWeil.Money.Translate.rpowN (L u) 1003) qq218
             have qq221 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr s) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq220)
             have qq222 := HeckeWeil.Money.NormLemma.tr _ _ _ qq221 (HeckeWeil.Money.NormLemma.ticomm s qq40)
             have qq223 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv s (L u ^ 1003)) qq222
             have qq224 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) qq223
             have qq225 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr qq219 _ qq15 (@HeckeWeil.Money.NormLemma.co₂ _ qq7 qq7 _ _ (@HeckeWeil.Money.NormLemma.rr qq7) (@HeckeWeil.Money.NormLemma.qp_nat 99))
               (@HeckeWeil.Money.NormLemma.ticomm qq7 _)) (HeckeWeil.Money.NormLemma.qp_nat 999)
             have qq226 := HeckeWeil.Money.NormLemma.tr _ _ _ qq225 (HeckeWeil.Money.NormLemma.rpnat qq15 999)
             have qq227 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) qq219 (Nat.cast (OfNat.ofNat (nat_lit 1000)))) _ (HeckeWeil.Money.Translate.rpowN (L u) 1000) qq226
             have qq228 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq224 qq227
             have qq229 := HeckeWeil.Money.NormLemma.tr _ _ _ qq228 (@HeckeWeil.Money.NormLemma.tr _ _ qq49 (@HeckeWeil.Money.NormLemma.tiass _ qq44 qq34) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ qq46 (@HeckeWeil.Money.NormLemma.rr _)
               (@HeckeWeil.Money.NormLemma.ticomm qq44 qq34)))
             have qq230 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr qq219 _ qq15 (@HeckeWeil.Money.NormLemma.co₂ _ qq7 qq7 _ _ (@HeckeWeil.Money.NormLemma.rr qq7) (@HeckeWeil.Money.NormLemma.qp_nat 99))
               (@HeckeWeil.Money.NormLemma.ticomm qq7 _)) (HeckeWeil.Money.NormLemma.qp_nat 1999)
             have qq231 := HeckeWeil.Money.NormLemma.tr _ _ _ qq230 (HeckeWeil.Money.NormLemma.rpnat qq15 1999)
             have qq232 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) qq219 (Nat.cast (OfNat.ofNat (nat_lit 2000)))) _ (HeckeWeil.Money.Translate.rpowN (L u) 2000) qq231
             have qq233 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr s) qq232
             have qq234 := HeckeWeil.Money.NormLemma.tr _ _ _ qq233 (HeckeWeil.Money.NormLemma.ticomm s qq18)
             have qq235 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq234 (HeckeWeil.Money.NormLemma.rr qq10)
             have qq236 := HeckeWeil.Money.NormLemma.tr _ _ _ qq235 (@HeckeWeil.Money.NormLemma.ticomm _ qq10)
             have qq237 := HeckeWeil.Money.NormLemma.tr _ (s * L u ^ 2000 * qq10) _ (HeckeWeil.Money.Translate.rdiv (widthV u s) qq5) qq236
             have qq238 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq4) qq237
             have qq239 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq10) (@HeckeWeil.Money.NormLemma.tr _ _ qq26 (@HeckeWeil.Money.NormLemma.tiass qq18 s qq4)
               (@HeckeWeil.Money.NormLemma.co₂ _ qq18 qq18 _ qq20 (@HeckeWeil.Money.NormLemma.rr qq18) (@HeckeWeil.Money.NormLemma.ticomm s qq4)))
             have qq240 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass qq10 _ qq4) qq239
             have qq241 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm qq4 _) qq240
             have qq242 := HeckeWeil.Money.Translate.r_le qq3 _ _ _ qq229 (HeckeWeil.Money.NormLemma.tr _ _ _ qq238 qq241)
             have qq247 := HeckeWeil.Money.payLeft _ _ _ qq198 _ (@HeckeWeil.Money.payLeft 40960000 qq123 _ qq206 qq35 (@HeckeWeil.Money.payLeft 40960000 qq97 qq36 qq122 qq35 (@HeckeWeil.Money.payLeaf 0 40960000 qq35)))
             let qq248 := qq36 + qq122
             have qq249 := HeckeWeil.Money.payRight _ _ _ qq248 _ (@HeckeWeil.Money.payLeft 40960000 qq48 _ qq205 qq45 (@HeckeWeil.Money.payLeft 40960000 _ _ qq47 qq45 (@HeckeWeil.Money.payLeaf 40960000 40960000 qq45)))
             have qq250 := HeckeWeil.Money.payRight _ _ _ qq210 _ (HeckeWeil.Money.payLeft _ _ _ qq198 _ qq249)
             have qq251 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq210 _ qq247) qq250
             have qq256 := fun (qq252 : 0 < qq49) => have qq255 := (fun (qq253 : qq46 ≤ 0) => have qq254 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 1 0 qq46) qq253 :); (HeckeWeil.Money.absurdLe _ _ qq254 qq252 :) :);
               (HeckeWeil.Money.refuteLe _ _ qq255 :)
             have qq259 := HeckeWeil.Money.payLeaf 0 40960000 (Real.log qq4)
             have qq260 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log s)) _ qq259
             have qq261 := HeckeWeil.Money.payRight _ _ _ qq184 _ (HeckeWeil.Money.payLeft _ _ _ qq31 _ qq260)
             let qq262 := qq248 + (HeckeWeil.Money.scale 81920000 qq45 + qq47 + qq205) + qq198
             have qq263 := HeckeWeil.Money.payLeft _ _ _ qq262 _ (HeckeWeil.Money.payRight _ _ _ qq209 _ qq261)
             have qq264 := HeckeWeil.Money.payRight _ _ _ qq184 _ (@HeckeWeil.Money.payLeft 40960000 _ qq25 qq31 _ (@HeckeWeil.Money.payRight 40960000 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 40960000 _)))
             have qq265 := HeckeWeil.Money.payLeft _ _ _ qq262 _ (HeckeWeil.Money.payRight _ _ _ qq209 _ qq264)
             let qq266 := HeckeWeil.Money.scale 0 (Real.log qq4)
             let qq267 := qq266 + HeckeWeil.Money.scale 0 (Real.log s) + qq31
             have qq268 := HeckeWeil.Money.payLeft _ _ _ qq267 _ (@HeckeWeil.Money.payRight 40960000 qq94 _ qq183 qq21 (@HeckeWeil.Money.payRight 40960000 qq22 _ qq93 qq21 (@HeckeWeil.Money.payLeaf 40960000 40960000 qq21)))
             have qq269 := HeckeWeil.Money.payLeft _ _ _ qq262 _ (HeckeWeil.Money.payRight _ _ _ qq209 _ qq268)
             have qq270 := HeckeWeil.Money.DB.rpPos _ qq54 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
             have qq271 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u.base))
             have qq272 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ qq54 qq54
               (HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr qq54)))
             have qq273 := HeckeWeil.Money.Translate.n_eq _ _ _ _ qq271 qq272
             have qq274 := HeckeWeil.Money.Translate.yes _ _ qq273 (Param.r_eq u.base)
             have qq275 := HeckeWeil.Money.stepTL _ _ _ qq270 (HeckeWeil.Money.flipEq _ _ qq274)
             have qq276 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (α := ℝ) (β := ℝ) (Nat.cast (Param.r u.base)) (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (X u) 100) (@HeckeWeil.Money.NormLemma.tr _ _ _
               (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ qq271 (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat _ 99))
             have qq277 := HeckeWeil.Money.Translate.r_le _ _ _ _ qq276 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
             have qq278 := HeckeWeil.Money.Translate.yes _ _ qq277 (@And.left _ _ (@P_bounds u))
             have qq279 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 100 qq275) qq278
             have qq280 := HeckeWeil.Money.Translate.rpowN (ParamV.P u) (45 * A)
             have qq281 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 44) (HeckeWeil.Money.NormLemma.qp_nat 1999)
             have qq282 := HeckeWeil.Money.NormLemma.qp_mul 44 0 1999 0 89999 0 rfl
             have qq283 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 45 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 45 A) (HeckeWeil.Money.NormLemma.tr _ _ _ qq281 qq282)
             have qq284 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (ParamV.P u)) qq283
             have qq285 := HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 89999
             have qq286 := HeckeWeil.Money.NormLemma.tr _ _ _ qq280 (HeckeWeil.Money.NormLemma.tr _ _ _ qq284 qq285)
             have qq287 := HeckeWeil.Money.Translate.r_le _ _ _ _ qq286 (HeckeWeil.Money.NormLemma.rr qq4)
             have qq288 := HeckeWeil.Money.Translate.yes _ _ qq287 (@And.left _ _ (@rows_boundsV u))
             have qq289 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 90000 qq279) qq288
             have qq290 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ qq289 hs)
             have qq291 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq263 qq265) qq269 (HeckeWeil.Money.flipEq _ _ qq290)
             have qq294 := HeckeWeil.Money.payRight _ _ _ qq36 _ (@HeckeWeil.Money.payRight 40960000 qq116 _ qq39 qq41 (HeckeWeil.Money.payLeaf 0 40960000 qq41))
             have qq295 := HeckeWeil.Money.payLeft _ _ _ qq198 _ (HeckeWeil.Money.payLeft _ _ _ qq206 _ qq294)
             let qq296 := qq93 + HeckeWeil.Money.scale 81920000 qq21
             let qq297 := qq183 + qq296
             have qq298 := HeckeWeil.Money.payRight _ _ _ (qq209 + (qq297 + qq267)) _ qq295
             have qq299 := HeckeWeil.Money.payRight _ _ _ qq266 _ (HeckeWeil.Money.payLeaf 0 40960000 (Real.log s))
             have qq300 := HeckeWeil.Money.payRight _ _ _ qq297 _ (HeckeWeil.Money.payLeft _ _ _ qq31 _ qq299)
             let qq301 := qq43 + qq206
             let qq302 := qq301 + qq198
             have qq303 := HeckeWeil.Money.payLeft _ _ _ qq302 _ (HeckeWeil.Money.payRight _ _ _ qq209 _ qq300)
             have qq309 := fun (qq304 : 0 < qq46) (qq305 : 0 ≤ qq34) => have qq308 := (fun (qq306 : qq44 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ qq305 qq306) qq304 :); (HeckeWeil.Money.refuteLe _ _ qq308 :)
             have qq313 := HeckeWeil.Money.payLeft _ _ _ qq296 _ (HeckeWeil.Money.payRight _ _ _ qq133 _ qq173)
             let qq314 := qq266 + HeckeWeil.Money.scale 40960000 (Real.log s)
             let qq315 := qq314 + qq31
             let qq316 := qq75 + HeckeWeil.Money.scale 0 qq8
             let qq317 := qq181 + qq316
             let qq318 := HeckeWeil.Money.scale 5487666380800000000000000000000000000000000000000000000000000000000000000000000000000000000000000001766130858550492 1 + (HeckeWeil.Money.scale 79175680000
               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 7917568000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002548161800200000
               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq317
             have qq319 := HeckeWeil.Money.payRight _ _ _ qq318 _ (HeckeWeil.Money.payLeft _ _ _ qq315 _ qq313)
             have qq320 := HeckeWeil.Money.payRight _ _ _ qq75 _ (HeckeWeil.Money.payLeaf 0 79175680000 qq8)
             have qq321 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5487666380800000000000000000000000000000000000000000000000000000000000000000000000000000000000000001766130858550492 1 + (HeckeWeil.Money.scale 79175680000
               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 7917568000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002548161800200000
               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payRight _ _ _ qq181 _ qq320)
             have qq322 := HeckeWeil.Money.payLeft _ _ _ (qq297 + qq315) _ qq321
             have qq323 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq302 _ qq319) (HeckeWeil.Money.payLeft _ _ _ qq302 _ qq322)
             have qq324 := HeckeWeil.Money.payLeaf 43827200000 79175680000 qq16
             have qq325 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 79175680000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ qq324
             have qq326 := HeckeWeil.Money.payLeft _ _ _ qq315 _ (HeckeWeil.Money.payLeft _ _ _ qq296 _ qq325)
             have qq327 := HeckeWeil.Money.payLeft _ _ _ qq302 _ (HeckeWeil.Money.payRight _ _ _ qq318 _ qq326)
             have qq332 := fun (qq328 : 0 < qq37) => have qq331 := (fun (qq329 : qq15 ≤ 0) => have qq330 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.oddSame qq15 501) qq329 :); (HeckeWeil.Money.absurdLe _ _ qq330 qq328 :) :);
               (HeckeWeil.Money.refuteLe _ _ qq331 :)
             have qq337 := fun (qq333 : 0 < qq40) => have qq336 := (fun (qq334 : qq37 ≤ 0) => have qq335 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.invSame qq37) qq334 :); (HeckeWeil.Money.absurdLe _ _ qq335 qq333 :) :);
               (HeckeWeil.Money.refuteLe _ _ qq336 :)
             have qq343 := fun (qq338 : 0 < qq44) (qq339 : 0 ≤ s) => have qq342 := (fun (qq340 : qq40 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ qq340 qq339) qq338 :); (HeckeWeil.Money.refuteLe _ _ qq342 :)
             have qq348 := HeckeWeil.Money.payLeft _ _ _ qq22 _ (HeckeWeil.Money.payLeaf 40960000 40960000 qq19)
             have qq349 := HeckeWeil.Money.payLeft 40960000 qq24 (qq17 + qq94) qq315 qq19 (HeckeWeil.Money.payRight _ _ _ qq17 _ qq348)
             have qq350 := HeckeWeil.Money.payLeft _ _ _ qq302 _ (HeckeWeil.Money.payRight _ _ _ qq318 _ qq349)
             have qq351 := HeckeWeil.Money.payRight _ _ _ qq17 _ (@HeckeWeil.Money.payRight 40960000 qq22 _ qq93 qq21 (@HeckeWeil.Money.payLeaf 40960000 40960000 qq21))
             have qq352 := HeckeWeil.Money.payLeft 40960000 (qq17 + qq94) (qq17 + qq296) qq315 qq21 qq351
             have qq353 := HeckeWeil.Money.payLeft _ _ _ qq302 _ (HeckeWeil.Money.payRight _ _ _ qq318 _ qq352)
             have qq354 := HeckeWeil.Money.payRight _ _ _ qq24 _ (@HeckeWeil.Money.payRight 40960000 qq31 _ qq314 qq27 (@HeckeWeil.Money.payLeft 40960000 qq28 _ qq30 qq27 (@HeckeWeil.Money.payLeaf 40960000 40960000 qq27)))
             have qq355 := HeckeWeil.Money.payLeft _ _ _ qq302 _ (HeckeWeil.Money.payRight _ _ _ qq318 _ qq354)
             have qq360 := HeckeWeil.Money.payRight _ _ _ qq129 _ (HeckeWeil.Money.payLeaf 0 40960000 qq64)
             have qq361 := HeckeWeil.Money.payLeft _ _ _ qq197 _ (HeckeWeil.Money.payRight _ _ _ qq59 _ qq360)
             let qq362 := HeckeWeil.Money.scale 81920000 qq27 + qq30
             let qq363 := qq318 + (qq24 + (qq314 + qq362))
             have qq364 := HeckeWeil.Money.payRight _ _ _ qq363 _ (HeckeWeil.Money.payRight _ _ _ qq301 _ qq361)
             let qq365 := HeckeWeil.Money.scale 0 qq64
             have qq366 := HeckeWeil.Money.payLeft _ _ _ qq365 _ (HeckeWeil.Money.payLeaf 0 40960000 qq61)
             have qq367 := HeckeWeil.Money.payLeft _ _ _ qq197 _ (HeckeWeil.Money.payRight _ _ _ qq59 _ qq366)
             have qq368 := HeckeWeil.Money.payRight _ _ _ qq363 _ (HeckeWeil.Money.payRight _ _ _ qq301 _ qq367)
             have qq369 := HeckeWeil.Money.payRight _ _ _ qq318 _ (@HeckeWeil.Money.payRight 40960000 _ _ qq24 _ (@HeckeWeil.Money.payLeft 40960000 qq314 qq25 qq362 _ (@HeckeWeil.Money.payLeft 40960000 qq266 _ _ _ qq259)))
             let qq370 := qq59 + (qq62 + qq365)
             have qq371 := HeckeWeil.Money.payLeft _ _ _ (qq301 + (qq370 + qq197)) _ qq369
             have qq375 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 158351360000 (Real.log (Real.exp
               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ (HeckeWeil.Money.payLeaf 0 40960000 qq68)
             have qq376 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 79175680000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq375
             have qq377 := HeckeWeil.Money.payRight _ _ _ qq301 _ (HeckeWeil.Money.payRight _ _ _ qq370 _ qq376)
             let qq378 := qq24 + (qq25 + qq362)
             have qq379 := HeckeWeil.Money.payRight _ _ _ (qq318 + qq378) _ qq377
             have qq380 := HeckeWeil.Money.payLeaf 7917568000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002548161800200000 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
             have qq381 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 79175680000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq380
             have qq382 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5487666380800000000000000000000000000000000000000000000000000000000000000000000000000000000000000001766130858550492 1) _ qq381
             have qq383 := HeckeWeil.Money.payLeft _ _ _ qq378 _ (HeckeWeil.Money.payLeft _ _ _ qq317 _ qq382)
             let qq384 := HeckeWeil.Money.scale 0 qq68
             let qq385 := qq384 + HeckeWeil.Money.scale 158351360000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
             let qq386 := qq385 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 79175680000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))
             have qq387 := HeckeWeil.Money.payLeft _ _ _ (qq301 + (qq370 + qq386)) _ qq383
             have qq388 := HeckeWeil.Money.payLeft _ _ _ qq386 _ (@HeckeWeil.Money.payRight 40960000 _ qq66 qq59 qq64 (@HeckeWeil.Money.payRight 40960000 qq365 qq65 qq62 qq64 (HeckeWeil.Money.payLeaf 0 40960000 qq64)))
             let qq389 := HeckeWeil.Money.scale 5487666380800000000000000000000000000000000000000000000000000000000000000000000000000000000000000001766130858550492 1 + (HeckeWeil.Money.scale 79175680000
               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 7917568000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002548161841160000
               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq317
             have qq390 := HeckeWeil.Money.payRight _ _ _ (qq389 + qq378) _ (HeckeWeil.Money.payRight _ _ _ qq301 _ qq388)
             have qq393 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5487666380800000000000000000000000000000000000000000000000000000000000000000000000000000000000000001766130858550492 1 + (HeckeWeil.Money.scale 79175680000
               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 7917568000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002548161841160000
               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@HeckeWeil.Money.payLeft 40960000 _ qq181 qq316 qq11 (@HeckeWeil.Money.payRight 40960000 _ qq83 _ qq11 (HeckeWeil.Money.payLeaf 40960000 40960000 qq11)))
             let qq394 := qq301 + (qq67 + qq386)
             have qq395 := HeckeWeil.Money.payLeft _ _ _ qq394 _ (HeckeWeil.Money.payLeft _ _ _ qq33 _ qq393)
             have qq396 := HeckeWeil.Money.payRight _ _ _ qq25 _ (@HeckeWeil.Money.payLeft 40960000 qq28 _ qq30 qq27 (@HeckeWeil.Money.payLeaf 40960000 40960000 qq27))
             have qq397 := HeckeWeil.Money.payRight _ _ _ qq389 _ (HeckeWeil.Money.payRight _ _ _ qq24 _ qq396)
             have qq398 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq395 (HeckeWeil.Money.payLeft _ _ _ qq394 _ qq397)
             have qq399 := HeckeWeil.Money.payRight _ _ _ qq24 _ (@HeckeWeil.Money.payRight 40960000 qq31 _ qq25 qq29 (@HeckeWeil.Money.payRight 40960000 qq30 _ qq28 qq29 (@HeckeWeil.Money.payLeaf 40960000 40960000 qq29)))
             let qq400 := HeckeWeil.Money.scale 237527040000 (Real.log 1) + HeckeWeil.Money.scale 40960000 qq11 + qq316
             let qq401 := HeckeWeil.Money.scale 5487666380800000000000000000000000000000000000000000000000000000000000000000000000000000000000000001766130858550492 1 + (HeckeWeil.Money.scale 79175680000
               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 7917568000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002548161841160000
               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq400
             have qq402 := HeckeWeil.Money.payLeft _ _ _ qq394 _ (HeckeWeil.Money.payRight _ _ _ qq401 _ qq399)
             have qq403 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr qq219 _ qq15 (@HeckeWeil.Money.NormLemma.co₂ _ qq7 qq7 _ _ (@HeckeWeil.Money.NormLemma.rr qq7) (@HeckeWeil.Money.NormLemma.qp_nat 99))
               (@HeckeWeil.Money.NormLemma.ticomm qq7 _)) (HeckeWeil.Money.NormLemma.qp_nat 69)
             have qq404 := HeckeWeil.Money.NormLemma.tr _ _ _ qq403 (HeckeWeil.Money.NormLemma.rpnat qq15 69)
             have qq405 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) qq219 (Nat.cast (OfNat.ofNat (nat_lit 70)))) _ (HeckeWeil.Money.Translate.rpowN (L u) 70) qq404
             have qq406 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq4) qq405
             have qq407 := HeckeWeil.Money.NormLemma.tr _ _ _ qq406 (HeckeWeil.Money.NormLemma.ticomm qq4 qq60)
             have qq408 := HeckeWeil.Money.Translate.r_le _ _ _ _ qq407 (HeckeWeil.Money.NormLemma.rr qq5)
             have qq409 := HeckeWeil.Money.Translate.yes _ _ qq408 (@And.left _ _ (@cells_boundsV u))
             have qq413 := HeckeWeil.Money.payRight _ _ _ qq43 _ (@HeckeWeil.Money.payRight 79175680000 _ qq205 qq48 _ (@HeckeWeil.Money.payRight 79175680000 _ _ qq204 _ (@HeckeWeil.Money.payLeaf 0 79175680000 _)))
             let qq414 := HeckeWeil.Money.scale 0 qq58
             have qq415 := HeckeWeil.Money.payLeft _ _ _ (qq57 + qq414 + qq66 + qq386) _ qq413
             let qq416 := qq24 + (qq25 + (qq28 + HeckeWeil.Money.scale 81920000 qq29))
             let qq417 := qq401 + qq416
             have qq418 := HeckeWeil.Money.payLeft _ _ _ qq386 _ (@HeckeWeil.Money.payLeft 79175680000 _ qq59 qq66 qq58 (@HeckeWeil.Money.payRight 79175680000 qq414 _ qq57 qq58 (@HeckeWeil.Money.payLeaf 0 79175680000 qq58)))
             have qq419 := HeckeWeil.Money.payRight _ _ _ qq417 _ (HeckeWeil.Money.payRight _ _ _ qq301 _ qq418)
             have qq420 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq417 _ qq415) qq419
             have qq421 := HeckeWeil.Money.payLeaf 79175680000 79175680000 qq56
             have qq422 := HeckeWeil.Money.payLeft _ _ _ qq66 _ (HeckeWeil.Money.payLeft _ _ _ qq414 _ qq421)
             let qq423 := qq43 + (qq48 + (qq204 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))))
             have qq424 := HeckeWeil.Money.payRight _ _ _ qq423 _ (HeckeWeil.Money.payLeft _ _ _ qq386 _ qq422)
             let qq426 := HeckeWeil.Money.scale 1 qq15
             let qq427 := HeckeWeil.Money.scale 100 qq7
             let qq429 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ qq54)
             let qq433 := HeckeWeil.Money.scale 0 qq15
             let qq434 := HeckeWeil.Money.scale 100 qq55
             let qq435 := qq434 + HeckeWeil.Money.scale 100 qq429
             let qq436 := qq427 + qq433 + qq435
             have qq437 := HeckeWeil.Money.payScale 1 1 qq436 (qq427 + qq426 + qq435) qq15 (@HeckeWeil.Money.payLeft 1 _ _ _ qq15 (@HeckeWeil.Money.payRight 1 _ qq426 qq427 qq15 (@HeckeWeil.Money.payLeaf 0 1 qq15)))
             let qq438 := HeckeWeil.Money.scale 200 qq7 + qq433
             have qq439 := HeckeWeil.Money.payScale 1 100 qq436 (qq438 + qq435) qq7 (@HeckeWeil.Money.payLeft 100 _ _ qq435 qq7 (@HeckeWeil.Money.payLeft 100 qq427 _ qq433 qq7 (@HeckeWeil.Money.payLeaf 100 100 qq7)))
             have qq441 := HeckeWeil.Money.payRight _ _ _ qq434 _ (HeckeWeil.Money.payLeaf 0 100 qq429)
             let qq442 := HeckeWeil.Money.scale 0 qq429
             have qq443 := HeckeWeil.Money.payLeft _ _ _ qq442 _ (HeckeWeil.Money.payLeaf 100 100 qq55)
             let qq445 := HeckeWeil.Money.scale 200 qq55 + qq442
             have qq446 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 qq7) _ (HeckeWeil.Money.payLeaf 0 1 qq15)
             have qq452 := fun (qq425 : qq426 = qq427) (qq428 : qq429 = qq55) (qq430 : 0 < qq15) (qq431 : qq7 ≤ qq429) => have qq440 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq437 qq439 (HeckeWeil.Money.weakenEq _ _ qq425) :);
               have qq444 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq438 _ qq441) (HeckeWeil.Money.payRight _ _ _ qq438 _ qq443) (HeckeWeil.Money.weakenEq _ _ qq428) :);
               have qq447 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payZero 1 (qq438 + qq445)) (HeckeWeil.Money.payLeft _ _ _ qq445 _ qq446) qq430 :); have qq448 := (HeckeWeil.Money.payLe _ _ _ _ _ _
               (@HeckeWeil.Money.payLeft 100 _ _ _ qq7 (@HeckeWeil.Money.payLeft 100 qq427 _ qq426 qq7 (@HeckeWeil.Money.payLeaf 100 100 qq7))) (@HeckeWeil.Money.payRight 100 _ qq435 _ qq429 qq441) qq431 :); have qq451 := (fun
               (qq432 : qq55 ≤ 0) => have qq449 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 100 _ _ _ qq55 _ (@HeckeWeil.Money.payRight 100 _ qq445 _ qq55 qq443) (@HeckeWeil.Money.payZero 100 _) qq432) qq448 :);
               have qq450 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq440 qq444) (HeckeWeil.Money.stepTL _ _ _ qq447 qq449) :); (HeckeWeil.Money.crash _ qq450 :) :); (HeckeWeil.Money.refuteLe _ _ qq451 :)
             have qq453 := HeckeWeil.Money.NormLemma.ticomm qq54 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
             have qq454 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
             have qq455 := HeckeWeil.Money.DB.logPosLe _ _ qq275 (HeckeWeil.Money.weakenEq _ _ qq274)
             have qq460 := HeckeWeil.Money.payLeaf 0 5487666380800000000000000000000000000000000000000000000000000000000000000000000000000000000000000001766130858550492 1
             have qq461 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 79175680000
               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 7917568000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002548161841160000
               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq460
             have qq462 := HeckeWeil.Money.payLeft _ _ _ qq416 _ (HeckeWeil.Money.payLeft _ _ _ qq400 _ qq461)
             let qq463 := HeckeWeil.Money.scale 158351360000 qq56
             let qq464 := qq463 + qq414 + qq66
             let qq465 := qq423 + (qq464 + qq386)
             let qq466 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 79175680000
               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 7917568000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002548161841160000
               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq400 + qq416 + qq465
             have qq467 := HeckeWeil.Money.payScale 791756800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000254816167732 6931 qq466 (qq417 + qq465) 1 (HeckeWeil.Money.payLeft _ _ _ qq465 _ qq462)
             have qq468 := HeckeWeil.Money.payLeaf 7917568000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002548161841160000 7917568000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002548161677320000
               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
             have qq469 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 79175680000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq468
             have qq470 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ qq469
             have qq471 := HeckeWeil.Money.payLeft _ _ _ qq416 _ (HeckeWeil.Money.payLeft _ _ _ qq400 _ qq470)
             let qq472 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 79175680000
               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 15835136000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005096323518480000
               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq400 + qq416 + qq465
             have qq473 := HeckeWeil.Money.payScale 791756800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000254816167732 10000 qq466 qq472 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
               (HeckeWeil.Money.payLeft _ _ _ qq465 _ qq471)
             have qq474 := HeckeWeil.Money.payLt _ _ _ _ _ _ qq467 qq473 HeckeWeil.Money.LogConst.lower
             have qq475 := HeckeWeil.Money.payLeaf 7917568000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002548529435170000 7917568000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002547794083310000
               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
             have qq476 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 79175680000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq475
             have qq477 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ qq476
             have qq478 := HeckeWeil.Money.payLeft _ _ _ qq416 _ (HeckeWeil.Money.payLeft _ _ _ qq400 _ qq477)
             let qq479 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 79175680000
               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 7917568000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002548529435170000
               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq400 + qq416 + qq465
             have qq480 := HeckeWeil.Money.payScale 791756800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000254779408331 10000 qq479 qq472 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
               (HeckeWeil.Money.payLeft _ _ _ qq465 _ qq478)
             have qq481 := HeckeWeil.Money.payLeaf 0 5488458137600000000000000000000000000000000000000000000000000000000000000000000000000000000000000001766130858550492 1
             have qq482 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 79175680000
               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 7917568000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002548529435170000
               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq481
             have qq483 := HeckeWeil.Money.payLeft _ _ _ qq416 _ (HeckeWeil.Money.payLeft _ _ _ qq400 _ qq482)
             let qq484 := HeckeWeil.Money.scale 5488458137600000000000000000000000000000000000000000000000000000000000000000000000000000000000000001766130858550492 1 + (HeckeWeil.Money.scale 79175680000
               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 7917568000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002548529435170000
               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq400 + qq416 + qq465
             have qq485 := HeckeWeil.Money.payScale 791756800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000254779408331 6932 qq479 qq484 1 (HeckeWeil.Money.payLeft _ _ _ qq465 _ qq483)
             have qq486 := HeckeWeil.Money.payLt _ _ _ _ _ _ qq480 qq485 HeckeWeil.Money.LogConst.upper
             have qq487 := HeckeWeil.Money.payLeaf 7917568000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002548161759240000 367675930000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
             have qq488 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 79175680000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq487
             have qq489 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5488458137600000000000000000000000000000000000000000000000000000000000000000000000000000000000000001766130858550492 1) _ qq488
             have qq490 := HeckeWeil.Money.payLeft _ _ _ qq416 _ (HeckeWeil.Money.payLeft _ _ _ qq400 _ qq489)
             let qq491 := HeckeWeil.Money.scale 5488458137600000000000000000000000000000000000000000000000000000000000000000000000000000000000000001766130858550492 1 + (HeckeWeil.Money.scale 79175680000
               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 7917568000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002548161759240000
               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq400
             let qq492 := qq491 + qq416
             let qq493 := qq492 + qq465
             have qq494 := HeckeWeil.Money.payScale 19330000 19021 qq493 qq484 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq465 _ qq490)
             have qq495 := HeckeWeil.Money.payRight _ _ _ qq423 _ (@HeckeWeil.Money.payRight 79175680000 qq386 _ qq464 _ (@HeckeWeil.Money.payRight 79175680000 _ _ qq385 _ (@HeckeWeil.Money.payLeft 79175680000 _ _ _ _ qq161)))
             have qq496 := HeckeWeil.Money.payScale 19330000 4096 qq493 (qq492 + (qq423 + (qq464 + (qq385 + (HeckeWeil.Money.scale 79175680000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 79175680000 (Real.log
               (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ qq492 _ qq495)
             have qq497 := HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
             have qq498 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq494 qq496 qq497
             have qq499 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 79175680000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 79175680000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _
               (@HeckeWeil.Money.payRight 79175680000 _ _ qq384 _ qq151)
             have qq500 := HeckeWeil.Money.payRight _ _ _ qq423 _ (HeckeWeil.Money.payRight _ _ _ qq464 _ qq499)
             let qq501 := qq384 + HeckeWeil.Money.scale 79175680000 (Real.log (Real.exp
               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 79175680000 (Real.log
               (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 79175680000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))
             have qq502 := HeckeWeil.Money.payLeft _ _ _ qq501 _ (@HeckeWeil.Money.payLeft 79175680000 _ _ qq66 qq58 (@HeckeWeil.Money.payRight 79175680000 qq414 _ qq463 qq58 (@HeckeWeil.Money.payLeaf 0 79175680000 qq58)))
             have qq503 := HeckeWeil.Money.payRight _ _ _ qq492 _ (HeckeWeil.Money.payRight _ _ _ qq423 _ qq502)
             have qq504 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
             have qq505 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
               (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
               (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
             have qq506 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq505
             have qq507 := HeckeWeil.Money.NormLemma.tr _ _ _ qq506 (@HeckeWeil.Money.NormLemma.ti1' _)
             have qq508 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) qq507
             have qq509 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ qq508) (HeckeWeil.Money.NormLemma.rr qq54)
             have qq510 := HeckeWeil.Money.Translate.yes _ _ qq509 (Param.t_big u.base)
             have qq511 := HeckeWeil.Money.DB.logPosLe _ _ (@Real.exp_pos _) qq510
             have qq512 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq492 _ qq500) qq503 qq511
             have qq513 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepTT _ _ _ qq474 qq486) (HeckeWeil.Money.stepLL _ _ _ qq498 qq512)
             have qq514 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeaf 0 40960000 qq50)
             have qq515 := HeckeWeil.Money.payRight _ _ _ qq43 _ (HeckeWeil.Money.payRight _ _ _ qq48 _ qq514)
             have qq516 := HeckeWeil.Money.payLeft _ _ _ (qq463 + HeckeWeil.Money.scale 79175680000 qq58 + qq66 + qq501) _ qq515
             let qq517 := qq491 + qq33
             let qq519 := qq43 + (qq48 + (qq51 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))))
             have qq520 := HeckeWeil.Money.payRight _ _ _ qq519 _ (@HeckeWeil.Money.payLeft 79175680000 qq67 _ qq501 qq56 (@HeckeWeil.Money.payLeft 79175680000 qq59 _ qq66 qq56
               (@HeckeWeil.Money.payLeft 79175680000 qq57 qq463 _ qq56 qq421)))
             let qq521 := qq67 + qq501
             let qq522 := qq519 + qq521
             have qq523 := HeckeWeil.Money.payLeft _ _ _ qq522 _ (@HeckeWeil.Money.payLeft 79175680000 qq491 _ qq33 qq8 (@HeckeWeil.Money.payRight 79175680000 qq400 _ _ qq8 (@HeckeWeil.Money.payRight 79175680000 qq316 qq76 _ qq8 qq320)))
             have qq527 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 qq429) _ (HeckeWeil.Money.payLeaf 0 1 qq55)
             have qq528 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq7) _ qq527
             have qq529 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq55) _ (HeckeWeil.Money.payLeaf 1 1 qq429)
             have qq530 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq7) _ qq529
             have qq535 := fun (qq524 : qq429 = qq55) (qq525 : qq429 ≤ qq7) => have qq531 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq528 qq530 (HeckeWeil.Money.flipEq _ _ qq524) :); have qq534 := (fun (qq526 : qq7 < qq55) =>
               have qq532 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ qq429 qq7 qq530 (@HeckeWeil.Money.payLeft 1 _ _ _ qq7 (@HeckeWeil.Money.payLeaf 1 1 qq7)) qq525) (@HeckeWeil.Money.payLt 0 _ _ _ qq7 qq55
               (@HeckeWeil.Money.payLeft 1 _ _ _ qq7 (@HeckeWeil.Money.payLeaf 1 1 qq7)) qq528 qq526) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq531 qq532) :) :); (HeckeWeil.Money.refuteLt _ _ qq534 :)
             have qq536 := HeckeWeil.Money.DB.logPosLe _ _ qq270 (HeckeWeil.Money.flipEq _ _ qq274)
             have qq537 := HeckeWeil.Money.protectCut _ qq535 (HeckeWeil.Money.DB.rpLog _ _ _ qq453 qq454) qq536
             have qq540 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5488458137600000000000000000000000000000000000000000000000000000000000000000000000000000000000000001766130858550492 1 + (HeckeWeil.Money.scale 79175680000
               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 7917568000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002548161759240000
               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@HeckeWeil.Money.payLeft 79175680000 qq12 _ qq76 _ (@HeckeWeil.Money.payLeft 79175680000 _ _ _ _ (@HeckeWeil.Money.payLeaf 158351360000 79175680000 _)))
             have qq541 := HeckeWeil.Money.payLeft _ _ _ qq522 _ (HeckeWeil.Money.payLeft _ _ _ qq33 _ qq540)
             have qq542 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5488458137600000000000000000000000000000000000000000000000000000000000000000000000000000000000000001766130858550492 1) _ qq179
             let qq543 := qq12 + qq76
             have qq544 := HeckeWeil.Money.payLeft _ _ _ qq33 _ (HeckeWeil.Money.payLeft _ _ _ qq543 _ qq542)
             let qq545 := HeckeWeil.Money.scale 5488458137600000000000000000000000000000000000000000000000000000000000000000000000000000000000000001766130858550492 1 + (HeckeWeil.Money.scale 79175680000
               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 7917568000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002548320110600000
               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq543 + qq33
             have qq546 := HeckeWeil.Money.payScale 79175680000 2
               (HeckeWeil.Money.scale 5488458137600000000000000000000000000000000000000000000000000000000000000000000000000000000000000001766130858550492 1 + (HeckeWeil.Money.scale 79175680000
               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 7917568000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002548161759240000
               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq543 + qq33 + qq522) (qq545 + qq522) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq522 _ qq544)
             have qq547 := HeckeWeil.Money.payLeaf 0 79175680000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
             have qq548 := HeckeWeil.Money.payRight _ _ _ qq48 _ (HeckeWeil.Money.payRight _ _ _ qq51 _ qq547)
             have qq549 := HeckeWeil.Money.payLeft _ _ _ qq521 _ (HeckeWeil.Money.payRight _ _ _ qq43 _ qq548)
             have qq550 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq546 (HeckeWeil.Money.payRight _ _ _ qq545 _ qq549)
             have qq551 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
             have qq557 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 30715692 2500 1)
             have qq561 := fun (qq552 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq553 : HeckeWeil.Money.scale 10000 (Real.log
               (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have qq555 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _ (@HeckeWeil.Money.payLeft 30718192 _ _ _ _
               (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) qq552 :);
               have qq556 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4431 10000 _ _ _ (@HeckeWeil.Money.payRight 44310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44330000 44310000 _)))
               (@HeckeWeil.Money.payScale 4431 6932 _ _ _ (@HeckeWeil.Money.payLeft 30715692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 30715692 _))) qq553 :); have qq560 := (fun (qq554 : HeckeWeil.Money.scale 4 (Real.log
               (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have qq558 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 2500 4 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
               (@HeckeWeil.Money.payLeaf 44320000 10000 _))) qq557 qq554 :); have qq559 := (HeckeWeil.Money.stepTT _ _ _ qq555 (HeckeWeil.Money.stepTT _ _ _ qq556 qq558) :); (HeckeWeil.Money.crash _ qq559 :) :);
               (HeckeWeil.Money.refuteLt _ _ qq560 :)
             have qq562 := HeckeWeil.Money.protectCut _ qq561 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
             have qq563 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
               (HeckeWeil.Money.Bridge.dyadic _ _ _ qq551 2) HeckeWeil.Money.DB.onePos qq562
             have qq564 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq541 qq550 qq563
             have qq565 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 79175680000 (Real.log (Real.exp
               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ (HeckeWeil.Money.payLeaf 0 40960000 qq68)
             have qq566 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 79175680000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 79175680000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq565
             have qq567 := HeckeWeil.Money.payRight _ _ _ qq53 _ (HeckeWeil.Money.payRight _ _ _ qq67 _ qq566)
             have qq568 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5488458137600000000000000000000000000000000000000000000000000000000000000000000000000000000000000001766130858550492 1 + (HeckeWeil.Money.scale 79175680000
               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 7917568000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002548320110600000
               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (qq12 + (HeckeWeil.Money.scale 40960000 (Real.log qq5) + qq9)) + qq33) _ qq567
             have qq574 := fun (qq1 : ¬qq3 ≤ qq4 * (widthV u s / qq5)) => have qq243 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ qq242 qq1) :); have qq244 := (HeckeWeil.Money.stepLT _ _ _
               (HeckeWeil.Money.DB.mulNN _ _ qq213 qq216) qq243 :); have qq245 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq244) :); have qq246 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq199
               (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq207 qq211) qq245 :); have qq257 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ qq256 qq244) :); have qq258 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq211 qq251
               (HeckeWeil.Money.weakenEq _ _ qq257) :); have qq292 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq194 qq246) (HeckeWeil.Money.stepLL _ _ _ qq258 qq291) :); have qq293 := (HeckeWeil.Money.stepLL _ _ _
               (HeckeWeil.Money.stepLL _ _ _ qq103 qq150) (HeckeWeil.Money.stepLL _ _ _ qq177 qq292) :); have qq310 := (HeckeWeil.Money.protectCut _ qq309 (HeckeWeil.Money.protectCut _ qq256 qq244) (HeckeWeil.Money.DB.evenNN qq15 500) :);
               have qq311 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq310) :); have qq312 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 40960000 _ qq262 _ qq45
               (HeckeWeil.Money.payLeft _ _ _ qq198 _ qq249)) (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq298 qq303) qq311 :); have qq344 := (HeckeWeil.Money.protectCut _ qq343 qq310 (HeckeWeil.Money.relax _ _ hs) :);
               have qq345 := (HeckeWeil.Money.protectCut _ qq332 (HeckeWeil.Money.protectCut _ qq337 qq344) :); have qq346 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq345) :);
               have qq347 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq323 qq327 qq346 :); have qq356 := (HeckeWeil.Money.DB.mulPP _ _ (HeckeWeil.Money.DB.evenPos _ 2000 qq345) (HeckeWeil.Money.DB.mulPP _ _ qq289 hs) :);
               have qq357 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq356) :); have qq358 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq350 qq353) qq355 qq357 :);
               have qq359 := (HeckeWeil.Money.stepLL _ _ _ qq312 (HeckeWeil.Money.stepLL _ _ _ qq347 qq358) :); have qq372 := (HeckeWeil.Money.DB.mulPP _ _ (HeckeWeil.Money.DB.evenPos _ 70 qq345) qq289 :);
               have qq373 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq372) :); have qq374 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq364 (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq368 qq371) qq373 :);
               have qq391 := (HeckeWeil.Money.DB.mulLogP _ _ (@HeckeWeil.Money.DB.Same.pos qq63 _ (@HeckeWeil.Money.DB.scaleSame 1 0 qq63) qq372) :); have qq392 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq379
               (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq387 qq390) (HeckeWeil.Money.weakenEq _ _ qq391) :); have qq410 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame qq5) (HeckeWeil.Money.stepTL _ _ _ qq372 qq409) :);
               have qq411 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ qq410 qq356) :); have qq412 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq398 qq402 (HeckeWeil.Money.flipEq _ _ qq411) :);
               have qq456 := (HeckeWeil.Money.protectCut _ qq452 (HeckeWeil.Money.DB.mulScale 99 0 qq7) (HeckeWeil.Money.DB.rpLog _ _ _ qq453 qq454) qq345 qq455 :); have qq457 := (HeckeWeil.Money.flipEq _ _
               (HeckeWeil.Money.DB.mulLogP _ _ qq456) :); have qq458 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq420 (HeckeWeil.Money.payRight _ _ _ qq417 _ qq424) qq457 :); have qq459 := (HeckeWeil.Money.stepLL _ _ _
               (HeckeWeil.Money.stepLL _ _ _ qq374 qq392) (HeckeWeil.Money.stepLL _ _ _ qq412 qq458) :); have qq518 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 40960000 _ qq492 _ qq29
               (@HeckeWeil.Money.payRight 40960000 qq33 qq416 qq491 qq29 qq399)) (HeckeWeil.Money.payRight _ _ _ qq517 _ qq516) (@HeckeWeil.Money.DB.logPosLt _ qq49 (HeckeWeil.Money.DB.mulPP _ _ qq410 qq356) qq243) :);
               have qq538 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right qq55) _ _ _ (HeckeWeil.Money.Bridge.right qq7) qq456 qq537 :); have qq539 := (HeckeWeil.Money.payLe _ _ _ _ _ _
               (HeckeWeil.Money.payRight _ _ _ qq517 _ qq520) qq523 qq538 :); have qq569 := (HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.stepTL _ _ _ qq372 qq409) (@HeckeWeil.Money.Translate.yes _ _
               (@HeckeWeil.Money.Translate.r_le qq5 _ qq5 _ (HeckeWeil.Money.NormLemma.rr qq5) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ qq63 (HeckeWeil.Money.NormLemma.qp_nat 1) qq407)) (@And.right _ _ (@cells_boundsV u))) :);
               have qq570 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 40960000 _ qq545 _ _ (HeckeWeil.Money.payLeft _ _ _ qq33 _ qq14)) qq568 qq569 :); have qq571 := (HeckeWeil.Money.stepTL _ _ _
               (HeckeWeil.Money.stepTL _ _ _ qq518 qq539) (HeckeWeil.Money.stepLL _ _ _ qq564 qq570) :); have qq572 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq359 qq459) (HeckeWeil.Money.stepTT _ _ _ qq513 qq571) :);
               (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq293 qq572) :)
             exact @_root_.id (qq3 ≤ span c (rowsV u)) (Classical.byContradiction qq574))) q hj x
      refine (dist_triangle ..).trans ((add_le_add ((dist_comm ..).trans_le h)
        ((dist_warp ..).trans_le hd)).trans (le_of_eq (by push_cast; ring)))

omit J

variable {A B : NSA.Obj.{0}} {q : HP D.S B} {l} {Y : F t.Cut} {b : ℝ}

omit hm [t.Valid] in
lemma SourceV.recipe (h : SourceV m l q Y b) (r) :
    t.Recipe m l.y.bits (cut Y r) := by
  obtain ⟨z,f,hz,hf,-,-,rfl⟩ := h
  rw [cut_warp hf.bij]
  exact .map hf (.ray hz r)

lemma SourceV.ht (h : SourceV m l q Y b) (hb : 0 ≤ b) (r) :
    t.ht (cut Y r) ≤ b := by
  obtain ⟨z,f,-,hf,-,hc,rfl⟩ := h
  rw [cut_warp hf.bij]
  have he := hm.cheap_eval z r
  refine (t.ht_map_le hf.good he.small).trans ?_
  rw [he.ht,zero_add]
  nth_rw 1 [show b = b * 1 from (mul_one b).symm]
  exact mul_le_mul hc ((len_mono le_top).trans_eq t.len_top) (Cut.len_nonneg _) hb

lemma SourceV.fresh [HIdx A] [HIdx B] (h : SourceV m l q Y b) {p : HP D.S A}
    (ho : hpOrth p q) (r) :
    t.Fresh p (cut Y r) := by
  obtain ⟨z,f,-,hf,hq,-,rfl⟩ := h
  rw [cut_warp hf.bij]
  exact ((hm.inv_eval z r).fresh p).map hf.rat hq ho

end Canvas
end OAI.NumberTheory.ShaFiniteness.Arch
