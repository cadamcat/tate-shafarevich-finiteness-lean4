-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.Activation.Railing
public import OAI.NumberTheory.ShaFiniteness.Activation.Path

/- Modified from ShaFiniteness.Activation.Path; see also credits in ShaFiniteness. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits EC Pas ParamV Stage Obj OAI.NumberTheory.HeckeWeil.AR Jets

namespace Tape

variable {D : Script} {S : Square D} (t : Tape S)

variable [t.Register] {f g : D.R}

variable {t}

variable [FlagTheory.{1}]

lemma Turn.nearV (h : t.Turn f) (k : t.Turn g) {u : ParamV}
    (e : Low D.n (tinyV u) (f-g)) {x : F t.Cut} (c : InCap (-C0 + -r0) C0 x) :
    dist (warp (t.act f) x) (warp (t.act g) x) ≤ 1 / u.P ^ (8*A) := by
  exact h.near k (u := u.big) e c

end Tape

namespace Arch.PreparedV

variable [FlagTheory.{1}] {u : ParamV} {D : ActDataV u} {s : ℝ}
    {S : Square D.script} {t : Tape S} [t.Valid] {m : Meter (F t.Cut)} {J : ArchKitV D.arena}
    {W : WorkshopV D s} {M : Type} {l : LayoutV u M}
    {N : ℕ} [NeZero N] {y z : F t.Cut}

variable (p : PreparedV t m J W l N y z) {R R' : D.script.R}

variable (fine : u.P ^ (100*A) ≤ N) {swt : SwitchV D.arena M}

include fine

lemma step (h : Eligible D.n l.safe R) (h' : Eligible D.n l.safe R')
    (tx : TriV W R) (k : StepV W J l swt R R') :
    gap (unwarp (t.act R) p.padOffset) (unwarp (t.act R') p.padOffset) ≤
      1 / u.P ^ (7*A) := by
  rcases k with ⟨i,axis,P,Q,a,b,e⟩ | ⟨Q,a,b,c,d,e,f⟩
  · rw [← gap_warp (t.act R'), warp_unwarp]
    refine (gap_le_d1 ..).trans ((d1_le ..).trans ?_)
    rw [t.rate_cut, Real.sqrt_one, one_mul]
    have s := t.turn_plain a.toPlain
    have q := t.turn_plain b.toPlain
    have j := t.turn_eligible (W.testO_eligible J l i (swt.β (some i)) axis)
    have r := t.turn_eligible h
    have near := (t.turn_eligible h').nearV (((s.mul j).mul q).mul r)
      e (p.padOffset_cap.unwarp (t.act R))
    rw [((s.mul j).mul q).warp_mul r, warp_unwarp, (s.mul j).warp_mul q, p.warp_side b,
      s.warp_mul j] at near
    have le := (dist_warp (t.act P) _ _).trans_le
      (p.test_pad i _ (swt.β_bound (some i)) axis)
    rw [p.warp_side a] at le
    exact (dist_triangle ..).trans ((add_le_add near le).trans (by (set_option backward.isDefEq.respectTransparency false in
                                                                    let qq2 := 1 / ParamV.P u ^ (8 * A)
                                                                    let qq3 : ℝ := Nat.cast u.base.t
                                                                    let qq4 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * qq3
                                                                    let qq5 := HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999985545349504985607573617388075670377206487449426700 qq4
                                                                    let qq6 := HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000004388961968546264301750605686654946391359488
                                                                      (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq5
                                                                    let qq7 := ParamV.P u ^ 14000
                                                                    let qq8 := Real.log qq7
                                                                    have qq9 := HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 qq8
                                                                    let qq10 := qq7⁻¹
                                                                    let qq11 := Real.log qq10
                                                                    let qq12 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 qq11
                                                                    have qq13 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log 1)) _ (HeckeWeil.Money.payLeft _ _ _ qq12 _ qq9)
                                                                    let qq14 := Real.log (ParamV.P u)
                                                                    let qq15 : ℝ := Nat.cast (Param.r u.base)
                                                                    let qq16 := Real.log qq15
                                                                    let qq17 := HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999985545349504985607573617388075670377206487449426700 qq16 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                                    let qq18 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 136112946768375385385349842972707284582399999999999999999999999999999999999999999999999999999999998843627960398848605889391046053630176518995968000 qq14 + qq17
                                                                    have qq19 := HeckeWeil.Money.payRight _ _ _ qq18 _ (HeckeWeil.Money.payRight _ _ _ qq6 _ qq13)
                                                                    let qq20 := Real.log (ParamV.P u ^ 16000)
                                                                    let qq21 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 qq20
                                                                    let qq22 := (ParamV.P u ^ 16000)⁻¹
                                                                    let qq23 := Real.log qq22
                                                                    let qq24 := qq21 + HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 qq23
                                                                    let qq25 := Real.log (qq15 ^ 100)
                                                                    let qq26 := HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999855453495049856075736173880756703772064874494267 qq25
                                                                    let qq27 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log qq16)
                                                                    let qq28 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log qq14) + qq27
                                                                    let qq29 := qq26 + qq28
                                                                    let qq30 := qq24 + qq29
                                                                    let qq31 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ qq3)
                                                                    let qq32 := HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999985545349504985607573617388075670377206487449426700 qq31
                                                                    let qq33 := qq32 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                    let qq34 := Real.log qq4
                                                                    let qq35 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 qq34
                                                                    let qq36 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log qq3)
                                                                    let qq37 := qq36 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log (Real.exp
                                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                                    let qq38 := qq35 + qq37
                                                                    let qq39 := qq33 + qq38
                                                                    let qq40 := qq30 + qq39
                                                                    let qq41 := qq6 + (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log 1) + (HeckeWeil.Money.scale 0 qq8 + qq12))
                                                                    have qq42 := HeckeWeil.Money.payLeaf 136112946768375385385349842972707284582399999999999999999999999999999999999999999999999999999999998843627960398848605889391046053630176518995968000 119098828422328462212181112601118874009599999999999999999999999999999999999999999999999999999999998988174465348992530153217165296926404454121472000 qq14
                                                                    have qq43 := HeckeWeil.Money.payRight _ _ _
                                                                      (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1) _ qq42
                                                                    have qq44 := HeckeWeil.Money.payLeft _ _ _ qq41 _ (HeckeWeil.Money.payLeft _ _ _ qq17 _ qq43)
                                                                    let qq45 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999999999999999999999999999999999999999999999999999997831802425747841136042608211350556580973117440000 qq14 + qq17
                                                                    have qq46 := HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 14000
                                                                      (qq18 + qq41 + qq40) (qq45 + qq41 + qq40) qq14 (HeckeWeil.Money.payLeft _ _ _ qq40 _ qq44)
                                                                    have qq47 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog (ParamV.P u) 14000)
                                                                    have qq48 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq40 _ qq19) qq46 qq47
                                                                    have qq49 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 qq11
                                                                    let qq50 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 qq8
                                                                    have qq51 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log 1)) _ (HeckeWeil.Money.payRight _ _ _ qq50 _ qq49)
                                                                    have qq52 := HeckeWeil.Money.payRight _ _ _ qq45 _ (HeckeWeil.Money.payRight _ _ _ qq6 _ qq51)
                                                                    have qq53 := HeckeWeil.Money.payLe _ _ _ _ _ _
                                                                      (@HeckeWeil.Money.payNeg 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 _ _ qq8
                                                                      (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 _ _ qq40 qq8
                                                                      (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 qq41 _ qq45 qq8
                                                                      (HeckeWeil.Money.payRight _ _ _ qq6 _ qq13)))) (HeckeWeil.Money.payLeft _ _ _ qq40 _ qq52) (HeckeWeil.Money.flipEq _ _ (Real.log_inv qq7))
                                                                    let qq54 := qq50 + HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999855453495049856075736173880756703772064874496 qq11
                                                                    let qq55 := qq6 + (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log 1) + qq54)
                                                                    have qq56 := HeckeWeil.Money.payLeaf 119098828422328462212181112601118874009599999999999999999999999999999999999999999999999999999999998988174465348992530153217165296926404454121472000 136112946768375385385349842972707284582399999999999999999999999999999999999999999999999999999999998843627960398848605889391046053630176518995968000 qq14
                                                                    have qq57 := HeckeWeil.Money.payRight _ _ _
                                                                      (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1) _ qq56
                                                                    have qq58 := HeckeWeil.Money.payLeft _ _ _ qq55 _ (HeckeWeil.Money.payLeft _ _ _ qq17 _ qq57)
                                                                    let qq59 := HeckeWeil.Money.scale 119098828422328462212181112601118874009599999999999999999999999999999999999999999999999999999999998988174465348992530153217165296926404454121472000 qq14
                                                                    let qq60 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + qq59
                                                                    let qq61 := qq60 + qq17 + qq55
                                                                    have qq62 := HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 16000
                                                                      (qq61 + qq40) (qq45 + qq55 + qq40) qq14 (HeckeWeil.Money.payLeft _ _ _ qq40 _ qq58)
                                                                    have qq63 := HeckeWeil.Money.payLeft _ _ _ qq39 _
                                                                      (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 qq24 _ qq29 qq20
                                                                      (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 qq21 _ _ qq20
                                                                      (@HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 qq20)))
                                                                    have qq64 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog (ParamV.P u) 16000)
                                                                    have qq65 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq62 (HeckeWeil.Money.payRight _ _ _ qq61 _ qq63) qq64
                                                                    have qq66 := HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 qq23
                                                                    have qq67 := HeckeWeil.Money.payRight _ _ _
                                                                      (HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999855453495049856075736173880756703772064874496 qq20) _ qq66
                                                                    have qq68 := HeckeWeil.Money.payLeft _ _ _ qq39 _ (HeckeWeil.Money.payLeft _ _ _ qq29 _ qq67)
                                                                    have qq69 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 qq20
                                                                    let qq70 := HeckeWeil.Money.scale 0 qq23
                                                                    have qq71 := HeckeWeil.Money.payLeft _ _ _ qq29 _ (HeckeWeil.Money.payLeft _ _ _ qq70 _ qq69)
                                                                    have qq72 := HeckeWeil.Money.payRight _ _ _ qq61 _ (HeckeWeil.Money.payLeft _ _ _ qq39 _ qq71)
                                                                    have qq73 := HeckeWeil.Money.weakenEq _ _ (Real.log_inv (ParamV.P u ^ 16000 :))
                                                                    have qq74 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq61 _ qq68) (HeckeWeil.Money.payNeg _ _ _ _ qq72) qq73
                                                                    have qq75 := HeckeWeil.Money.payLeft _ _ _ qq55 _
                                                                      (@HeckeWeil.Money.payRight 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999985545349504985607573617388075670377206487449426700 _ qq17 qq60 qq16
                                                                      (@HeckeWeil.Money.payLeft 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999985545349504985607573617388075670377206487449426700 _ _ _ qq16
                                                                      (@HeckeWeil.Money.payLeaf 0 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999985545349504985607573617388075670377206487449426700 qq16)))
                                                                    let qq76 := qq21 + qq70
                                                                    let qq77 := qq76 + qq29
                                                                    let qq78 := qq77 + qq39
                                                                    let qq79 := HeckeWeil.Money.scale 0 qq16
                                                                    let qq80 := qq79 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                                    let qq81 := qq60 + qq80 + qq55
                                                                    have qq82 := HeckeWeil.Money.payScale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999855453495049856075736173880756703772064874494267 100
                                                                      (qq81 + qq78) (qq61 + qq78) qq16 (HeckeWeil.Money.payLeft _ _ _ qq78 _ qq75)
                                                                    have qq83 := HeckeWeil.Money.payLeft _ _ _ qq39 _
                                                                      (@HeckeWeil.Money.payRight 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999855453495049856075736173880756703772064874494267 qq29 _ qq76 qq25
                                                                      (@HeckeWeil.Money.payLeft 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999855453495049856075736173880756703772064874494267 qq26 _ qq28 qq25
                                                                      (@HeckeWeil.Money.payLeaf 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999855453495049856075736173880756703772064874494267 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999855453495049856075736173880756703772064874494267 qq25)))
                                                                    have qq84 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog qq15 100)
                                                                    have qq85 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq82 (HeckeWeil.Money.payRight _ _ _ qq81 _ qq83) qq84
                                                                    have qq86 := HeckeWeil.Money.stepLL _ _ _ qq65 (HeckeWeil.Money.stepLL _ _ _ qq74 qq85)
                                                                    have qq87 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq48 qq53) qq86
                                                                    have qq88 := HeckeWeil.Money.payLeft _ _ _ qq55 _
                                                                      (@HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ qq60 qq80 _
                                                                      (@HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ qq59 _
                                                                      (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _)))
                                                                    let qq89 := qq76 + (HeckeWeil.Money.scale 34028236692093846346337460743176821145599999999999999999999999999999999999999999999999999999999999710906990099712151472347761513407544129748988534 qq25 + qq28)
                                                                    let qq90 := qq89 + qq39
                                                                    let qq91 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + qq59
                                                                    let qq92 := qq91 + qq80
                                                                    let qq93 := qq92 + qq55
                                                                    let qq94 := qq93 + qq90
                                                                    have qq95 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 qq94
                                                                      (qq81 + qq90) 1 (HeckeWeil.Money.payLeft _ _ _ qq90 _ qq88)
                                                                    have qq96 := HeckeWeil.Money.payLeft _ _ _ qq55 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 qq80 _ qq91 _
                                                                      (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ qq79 _
                                                                      (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
                                                                    have qq97 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 1 qq94 (qq91 + (qq79 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496
                                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + qq55 + qq90)
                                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                                      (HeckeWeil.Money.payLeft _ _ _ qq90 _ qq96)
                                                                    have qq98 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq95 qq97 (@HeckeWeil.Money.flipEq _ _
                                                                      (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
                                                                    have qq99 := HeckeWeil.Money.payRight _ _ _ qq33 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 qq37 _ qq35 _
                                                                      (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ qq36 _
                                                                      (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
                                                                    have qq100 := HeckeWeil.Money.payRight _ _ _ qq93 _ (HeckeWeil.Money.payRight _ _ _ qq89 _ qq99)
                                                                    have qq101 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq90 _ qq96) qq100 (@HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
                                                                    have qq102 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 (Real.log 1)
                                                                    have qq103 := HeckeWeil.Money.payRight _ _ _ qq6 _ (HeckeWeil.Money.payLeft _ _ _ qq54 _ qq102)
                                                                    let qq104 := qq89 + (qq33 + (qq35 + (qq36 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (Real.exp
                                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))))
                                                                    have qq105 := HeckeWeil.Money.payLeft _ _ _ qq104 _ (HeckeWeil.Money.payRight _ _ _ qq92 _ qq103)
                                                                    have qq106 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 589709341873986357182028194679254310453248 _) qq105 (HeckeWeil.Money.flipEq _ _ Real.log_one)
                                                                    let qq107 := HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log 1) + qq54
                                                                    have qq108 := HeckeWeil.Money.payLeaf 0 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999985545349504985607573617388075670377206487449426700 qq4
                                                                    have qq109 := HeckeWeil.Money.payRight _ _ _
                                                                      (HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000004388961968546264301750605686654946391359488
                                                                      (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq108
                                                                    have qq110 := HeckeWeil.Money.payRight _ _ _ qq92 _ (HeckeWeil.Money.payLeft _ _ _ qq107 _ qq109)
                                                                    have qq111 := HeckeWeil.Money.payLeaf 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999985545349504985607573617388075670377206487449426700 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999985545349504985607573617388075670377206487449426700 qq31
                                                                    have qq112 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log (Real.log
                                                                      (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq111
                                                                    have qq113 := HeckeWeil.Money.payLeft _ _ _ (qq35 + (qq36 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (Real.exp
                                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))) _ qq112
                                                                    let qq114 := HeckeWeil.Money.scale 0 qq4
                                                                    let qq115 := qq92 + (HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000004388961968546264301750605686654946391359488
                                                                      (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq114 + qq107)
                                                                    have qq116 := HeckeWeil.Money.payRight _ _ _ qq115 _ (HeckeWeil.Money.payRight _ _ _ qq89 _ qq113)
                                                                    have qq117 := HeckeWeil.Money.NormLemma.ticomm qq3 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                    have qq118 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                                    have qq119 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.rpLog _ _ _ qq117 qq118)
                                                                    have qq120 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq104 _ qq110) qq116 qq119
                                                                    have qq121 := HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                    let qq122 := HeckeWeil.Money.scale 3402823669209384634633746074317682114559999999999999999999999999999999999999999999999999999999999971090699009971215147234776151340754412974898853400 qq31
                                                                    have qq123 := HeckeWeil.Money.payLeft _ _ _ (qq35 + (HeckeWeil.Money.scale 0 (Real.log qq3) + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log
                                                                      (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))) _
                                                                      (HeckeWeil.Money.payRight _ _ _ qq122 _ qq121)
                                                                    have qq124 := HeckeWeil.Money.payRight _ _ _ qq115 _ (HeckeWeil.Money.payRight _ _ _ qq89 _ qq123)
                                                                    have qq125 := HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 (Real.log qq3)
                                                                    have qq126 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (Real.exp
                                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq125
                                                                    have qq127 := HeckeWeil.Money.payRight _ _ _ (qq122 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log (Real.log
                                                                      (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payRight _ _ _ qq35 _ qq126)
                                                                    have qq128 := HeckeWeil.Money.payRight _ _ _ qq115 _ (HeckeWeil.Money.payRight _ _ _ qq89 _ qq127)
                                                                    let qq129 := qq122 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                    have qq130 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 qq34
                                                                    have qq131 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log qq3) + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (Real.exp
                                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq130
                                                                    have qq132 := HeckeWeil.Money.payRight _ _ _ qq89 _ (HeckeWeil.Money.payRight _ _ _ qq129 _ qq131)
                                                                    have qq141 := fun (qq133 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq134 : HeckeWeil.Money.scale 10000
                                                                      (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have qq136 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                                                      (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _)))
                                                                      (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) qq133 :);
                                                                      have qq137 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _
                                                                      (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                                                                      (@HeckeWeil.Money.payLeaf 0 48045692 _))) qq134 :); have qq140 := (fun (qq135 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) =>
                                                                      have qq138 := (HeckeWeil.Money.stepTL _ _ _ qq137 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
                                                                      (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) qq135) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ qq136 qq138) :) :);
                                                                      (HeckeWeil.Money.refuteLe _ _ qq140 :)
                                                                    have qq142 := HeckeWeil.Money.protectCut _ qq141 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                                    have qq143 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                                    have qq144 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                                                      (@HeckeWeil.Money.NormLemma.qp_nat 9) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                                                      (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                                                    have qq145 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq144
                                                                    have qq146 := HeckeWeil.Money.NormLemma.tr _ _ _ qq145 (@HeckeWeil.Money.NormLemma.ti1' _)
                                                                    have qq147 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) qq146
                                                                    have qq148 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ qq147) (HeckeWeil.Money.NormLemma.rr qq3)
                                                                    have qq149 := HeckeWeil.Money.Translate.yes _ _ qq148 (Param.t_big u.base)
                                                                    have qq150 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) qq149
                                                                    have qq151 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ qq142 qq150)
                                                                    have qq152 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq124 qq128) (HeckeWeil.Money.payRight _ _ _ qq115 _ qq132)
                                                                      (HeckeWeil.Money.flipEq _ _ qq151)
                                                                    have qq153 := HeckeWeil.Money.stepLL _ _ _ qq106 (HeckeWeil.Money.stepLL _ _ _ qq120 qq152)
                                                                    have qq154 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq98 qq101) qq153
                                                                    have qq155 := HeckeWeil.Money.payLeaf 3538256051243918143092169168075525862719488 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
                                                                      (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                    have qq156 := HeckeWeil.Money.payLeft _ _ _ qq107 _ (HeckeWeil.Money.payLeft _ _ _ qq114 _ qq155)
                                                                    let qq157 := HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 qq34
                                                                    let qq158 := qq89 + (qq129 + (qq157 + (HeckeWeil.Money.scale 0 (Real.log qq3) + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (Real.exp
                                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))))
                                                                    have qq159 := HeckeWeil.Money.payLeft _ _ _ qq158 _ (HeckeWeil.Money.payRight _ _ _ qq92 _ qq156)
                                                                    let qq160 := HeckeWeil.Money.scale 3538256051243918143092169168075525862719488 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq114 + qq107
                                                                    let qq161 := qq92 + qq160 + qq158
                                                                    have qq162 := HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 10000 qq161
                                                                      (qq115 + qq158) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq159
                                                                    have qq163 := HeckeWeil.Money.payLeft _ _ _ qq160 _
                                                                      (@HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 qq91 _ qq80 _
                                                                      (@HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 _ _ qq59 _
                                                                      (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 _)))
                                                                    let qq164 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + qq59
                                                                    let qq165 := qq164 + qq80 + qq160
                                                                    have qq166 := HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 6932 qq161
                                                                      (qq165 + qq158) 1 (HeckeWeil.Money.payLeft _ _ _ qq158 _ qq163)
                                                                    have qq167 := HeckeWeil.Money.payLt _ _ _ _ _ _ qq162 qq166 HeckeWeil.Money.LogConst.upper
                                                                    have qq168 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 (Real.log (Real.exp
                                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                                    have qq169 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log qq3)) _ qq168
                                                                    have qq170 := HeckeWeil.Money.payRight _ _ _ qq129 _ (HeckeWeil.Money.payRight _ _ _ qq157 _ qq169)
                                                                    have qq171 := HeckeWeil.Money.payRight _ _ _ qq165 _ (HeckeWeil.Money.payRight _ _ _ qq89 _ qq170)
                                                                    have qq172 := HeckeWeil.Money.payRight _ _ _ qq89 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ qq129 _
                                                                      (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ qq37 qq157 _
                                                                      (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ qq36 _ _ qq125)))
                                                                    have qq173 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq171 (HeckeWeil.Money.payRight _ _ _ qq165 _ qq172) (@HeckeWeil.Money.DB.logPosLe _ qq3 (@Real.exp_pos _) qq149)
                                                                    have qq174 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq111
                                                                    have qq175 := HeckeWeil.Money.payLeft _ _ _ (qq157 + qq37) _ qq174
                                                                    have qq176 := HeckeWeil.Money.payRight _ _ _ qq165 _ (HeckeWeil.Money.payRight _ _ _ qq89 _ qq175)
                                                                    have qq177 := HeckeWeil.Money.payLeaf 0 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999985545349504985607573617388075670377206487449426700 qq16
                                                                    have qq178 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                                      (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq177
                                                                    have qq179 := HeckeWeil.Money.payLeft _ _ _ qq160 _ (HeckeWeil.Money.payRight _ _ _ qq164 _ qq178)
                                                                    let qq180 := qq32 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                    let qq181 := qq180 + (qq157 + qq37)
                                                                    have qq182 := HeckeWeil.Money.payLeft _ _ _ (qq89 + qq181) _ qq179
                                                                    have qq183 := HeckeWeil.Money.DB.rpPos _ qq3 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                                    have qq184 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _)
                                                                      (@HeckeWeil.Money.NormLemma.co₂ _ _ _ qq3 qq3 (@HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr qq3)))
                                                                    have qq185 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq15) qq184
                                                                    have qq186 := HeckeWeil.Money.Translate.yes _ _ qq185 (Param.r_eq u.base)
                                                                    have qq187 := HeckeWeil.Money.DB.logPosLe _ _ qq183 (HeckeWeil.Money.flipEq _ _ qq186)
                                                                    have qq188 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq176 qq182 qq187
                                                                    have qq189 := HeckeWeil.Money.payLeft _ _ _ qq181 _
                                                                      (@HeckeWeil.Money.payRight 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999855453495049856075736173880756703772064874494267 qq29 _ qq76 qq25
                                                                      (@HeckeWeil.Money.payLeft 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999855453495049856075736173880756703772064874494267 qq26 _ qq28 qq25
                                                                      (@HeckeWeil.Money.payLeaf 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999855453495049856075736173880756703772064874494267 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999855453495049856075736173880756703772064874494267 qq25)))
                                                                    have qq190 := HeckeWeil.Money.payRight _ _ _ (qq164 + qq17 + qq160) _ qq189
                                                                    have qq191 := HeckeWeil.Money.payLeft _ _ _ qq160 _
                                                                      (@HeckeWeil.Money.payLeft 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999855453495049856075736173880756703772064874494267 qq164 _ qq17 qq14
                                                                      (@HeckeWeil.Money.payRight 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999855453495049856075736173880756703772064874494267 qq59 _ _ qq14
                                                                      (@HeckeWeil.Money.payLeaf 119098828422328462212181112601118874009599999999999999999999999999999999999999999999999999999999998988174465348992530153217165296926404454121472000 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999855453495049856075736173880756703772064874494267 qq14)))
                                                                    let qq192 := qq77 + qq181
                                                                    have qq193 := HeckeWeil.Money.stepTL _ _ _ qq183 (HeckeWeil.Money.flipEq _ _ qq186)
                                                                    have qq194 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) qq15 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (X u) 100)
                                                                      (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ qq15 qq15 _ _ (HeckeWeil.Money.NormLemma.rr qq15) (@HeckeWeil.Money.NormLemma.qp_nat 99))
                                                                      (@HeckeWeil.Money.NormLemma.rpnat qq15 99))
                                                                    have qq195 := HeckeWeil.Money.Translate.r_le _ _ _ _ qq194 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
                                                                    have qq196 := HeckeWeil.Money.Translate.yes _ _ qq195 (@And.left _ _ (@P_bounds u))
                                                                    have qq197 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.DB.evenPos _ 100 qq193) qq196
                                                                    have qq198 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq190 (HeckeWeil.Money.payLeft _ _ _ qq192 _ qq191) qq197
                                                                    let qq199 := HeckeWeil.Money.scale 136112946768375385385349842972707284582399999999999999999999999999999999999999999999999999999999998843627960398848605889391046053630176518995966267 qq14
                                                                    let qq200 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + qq199 + qq17
                                                                    have qq201 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3538256051243918143092169168075525862719488 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq108
                                                                    have qq202 := HeckeWeil.Money.payRight _ _ _ qq200 _ (HeckeWeil.Money.payLeft _ _ _ qq107 _ qq201)
                                                                    have qq203 := HeckeWeil.Money.payLt _ _ _ _ _ _
                                                                      (@HeckeWeil.Money.payZero 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999985545349504985607573617388075670377206487449426700 _)
                                                                      (HeckeWeil.Money.payLeft _ _ _ qq192 _ qq202) (HeckeWeil.Money.DB.mulPP _ _ qq142 qq150)
                                                                    have qq204 := HeckeWeil.Money.stepLT _ _ _ qq188 (HeckeWeil.Money.stepLT _ _ _ qq198 qq203)
                                                                    have qq205 := HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTL _ _ _ qq167 qq173) qq204
                                                                    let qq206 := HeckeWeil.Money.scale 3538256051243918143092169168075525862719488 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq5
                                                                    have qq207 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log 1)) _ (HeckeWeil.Money.payRight _ _ _ qq50 _ qq49)
                                                                    have qq208 := HeckeWeil.Money.payRight _ _ _ qq200 _ (HeckeWeil.Money.payRight _ _ _ qq206 _ qq207)
                                                                    let qq209 := qq50 + qq12
                                                                    let qq210 := HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log 1) + qq209
                                                                    have qq211 := HeckeWeil.Money.payLeaf 3538256051243918143092169168075525862719488 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248
                                                                      (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                    have qq212 := HeckeWeil.Money.payLeft _ _ _ qq210 _ (HeckeWeil.Money.payLeft _ _ _ qq5 _ qq211)
                                                                    have qq213 := HeckeWeil.Money.payLeft _ _ _ qq192 _ (HeckeWeil.Money.payRight _ _ _ qq200 _ qq212)
                                                                    let qq214 := qq200 + (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999931265003576171956011179109546427411895156736
                                                                      (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq5 + qq210)
                                                                    have qq215 := HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 1
                                                                      (qq200 + (qq206 + qq210) + qq192) (qq214 + qq192) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq213
                                                                    have qq216 := HeckeWeil.Money.payLeft _ _ _ qq29 _
                                                                      (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 qq70 _ qq21 qq23 qq66)
                                                                    have qq217 := HeckeWeil.Money.payRight _ _ _ qq214 _ (HeckeWeil.Money.payLeft _ _ _ qq181 _ qq216)
                                                                    have qq218 := HeckeWeil.Money.Bridge.dyadic _ _ _ (HeckeWeil.Money.Bridge.right qq22) 1
                                                                    have qq219 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 100 qq193) qq196
                                                                    have qq220 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame qq7) (HeckeWeil.Money.DB.evenPos _ 14000 qq219)
                                                                    let qq222 := qq22 + qq22
                                                                    have qq225 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 qq10) _ (HeckeWeil.Money.payLeaf 0 1 qq222)
                                                                    have qq226 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 qq22) _ qq225
                                                                    have qq227 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq222 + HeckeWeil.Money.scale 1 qq10) _ (HeckeWeil.Money.payLeaf 2 1 qq22)
                                                                    have qq228 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq222 + HeckeWeil.Money.scale 1 qq10) _ (HeckeWeil.Money.payLeaf 3 1 qq22)
                                                                    have qq230 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq222) _ (HeckeWeil.Money.payLeaf 0 1 qq10)
                                                                    have qq231 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 qq22) _ qq230
                                                                    have qq232 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq10) _ (HeckeWeil.Money.payLeaf 0 1 qq222)
                                                                    have qq233 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 qq22) _ qq232
                                                                    have qq235 := HeckeWeil.Money.payScale 1 2 (HeckeWeil.Money.scale 2 qq22 + (HeckeWeil.Money.scale 1 qq222 + HeckeWeil.Money.scale 0 qq10))
                                                                      (HeckeWeil.Money.scale 4 qq22 + (HeckeWeil.Money.scale 1 qq222 + HeckeWeil.Money.scale 0 qq10)) qq22 (@HeckeWeil.Money.payLeft 2 _ _ _ qq22
                                                                      (@HeckeWeil.Money.payLeaf 2 2 qq22))
                                                                    have qq236 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq222) _ (HeckeWeil.Money.payLeaf 0 1 qq10)
                                                                    have qq237 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 qq22) _ qq236
                                                                    have qq241 := fun (qq221 : qq222 = qq222) (qq223 : qq10 < qq222) => have qq229 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq226 (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq227 qq228)
                                                                      (HeckeWeil.Money.weakenEq _ _ qq221) :); have qq234 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq231 qq233 qq223 :); have qq240 := (fun
                                                                      (qq224 : HeckeWeil.Money.scale 2 qq22 ≤ qq10) => have qq238 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq235 qq237 qq224 :); have qq239 := (HeckeWeil.Money.stepLT _ _ _ qq229
                                                                      (HeckeWeil.Money.stepTL _ _ _ qq234 qq238) :); (HeckeWeil.Money.crash _ qq239 :) :); (HeckeWeil.Money.refuteLe _ _ qq240 :)
                                                                    have qq242 := HeckeWeil.Money.Translate.rdiv 1 (ParamV.P u ^ (8 * A) :)
                                                                    have qq243 := HeckeWeil.Money.Translate.rpowN (ParamV.P u) (8 * A)
                                                                    have qq244 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 7) (HeckeWeil.Money.NormLemma.qp_nat 1999)
                                                                    have qq245 := HeckeWeil.Money.NormLemma.qp_mul 7 0 1999 0 15999 0 rfl
                                                                    have qq246 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 8 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 8 A) (HeckeWeil.Money.NormLemma.tr _ _ _ qq244 qq245)
                                                                    have qq247 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (ParamV.P u)) qq246
                                                                    have qq248 := HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 15999
                                                                    have qq249 := HeckeWeil.Money.NormLemma.tr _ _ _ qq243 (HeckeWeil.Money.NormLemma.tr _ _ _ qq247 qq248)
                                                                    have qq250 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq249)
                                                                    have qq251 := HeckeWeil.Money.NormLemma.tr _ _ _ qq250 (HeckeWeil.Money.NormLemma.ti1' qq22)
                                                                    have qq252 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ qq242 qq251) (HeckeWeil.Money.NormLemma.tr _ _ _ qq242 qq251)
                                                                    have qq253 := HeckeWeil.Money.Translate.rdiv 1 (ParamV.P u ^ (7 * A) :)
                                                                    have qq254 := HeckeWeil.Money.Translate.rpowN (ParamV.P u) (7 * A)
                                                                    have qq255 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 6) (HeckeWeil.Money.NormLemma.qp_nat 1999)
                                                                    have qq256 := HeckeWeil.Money.NormLemma.qp_mul 6 0 1999 0 13999 0 rfl
                                                                    have qq257 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 7 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 7 A) (HeckeWeil.Money.NormLemma.tr _ _ _ qq255 qq256)
                                                                    have qq258 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (ParamV.P u)) qq257
                                                                    have qq259 := HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 13999
                                                                    have qq260 := HeckeWeil.Money.NormLemma.tr _ _ _ qq254 (HeckeWeil.Money.NormLemma.tr _ _ _ qq258 qq259)
                                                                    have qq261 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq260)
                                                                    have qq262 := HeckeWeil.Money.NormLemma.tr _ _ _ qq261 (HeckeWeil.Money.NormLemma.ti1' qq10)
                                                                    have qq263 := HeckeWeil.Money.Translate.r_le _ _ _ _ qq252 (HeckeWeil.Money.NormLemma.tr _ _ _ qq253 qq262)
                                                                    have qq268 := HeckeWeil.Money.payRight _ _ _ qq214 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ qq181 qq30 qq34
                                                                      (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 qq38 _ qq180 qq34
                                                                      (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 qq35 qq157 qq37 qq34 qq130)))
                                                                    have qq269 := HeckeWeil.Money.payRight _ _ _ qq24 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 qq28 _ qq26 _
                                                                      (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 qq27 _ _ _
                                                                      (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
                                                                    let qq270 := qq180 + qq38
                                                                    have qq271 := HeckeWeil.Money.payRight _ _ _ qq214 _ (HeckeWeil.Money.payLeft _ _ _ qq270 _ qq269)
                                                                    have qq275 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 qq31) _ (HeckeWeil.Money.payLeaf 0 1 qq4)
                                                                    have qq276 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq16) _ qq275
                                                                    have qq277 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq16) _ (@HeckeWeil.Money.payRight 1 _ _ qq114 qq31 (@HeckeWeil.Money.payLeaf 1 1 qq31))
                                                                    have qq282 := fun (qq272 : qq31 = qq4) (qq273 : qq31 ≤ qq16) => have qq278 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq276 qq277 (HeckeWeil.Money.flipEq _ _ qq272) :);
                                                                      have qq281 := (fun (qq274 : qq16 < qq4) => have qq279 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ qq31 qq16 qq277
                                                                      (@HeckeWeil.Money.payLeft 1 _ _ _ qq16 (@HeckeWeil.Money.payLeaf 1 1 qq16)) qq273) (@HeckeWeil.Money.payLt 0 _ _ _ qq16 qq4 (@HeckeWeil.Money.payLeft 1 _ _ _ qq16
                                                                      (@HeckeWeil.Money.payLeaf 1 1 qq16)) qq276 qq274) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq278 qq279) :) :); (HeckeWeil.Money.refuteLt _ _ qq281 :)
                                                                    have qq283 := HeckeWeil.Money.protectCut _ qq282 (HeckeWeil.Money.DB.rpLog _ _ _ qq117 qq118) qq187
                                                                    have qq284 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right qq4) _ _ _ (HeckeWeil.Money.Bridge.right qq16)
                                                                      (HeckeWeil.Money.DB.mulPP _ _ qq142 qq150) qq283
                                                                    have qq285 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq268 qq271 qq284
                                                                    have qq286 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 3538256051243918143092169168075525862719488
                                                                      (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                    have qq287 := HeckeWeil.Money.payLeft _ _ _ qq210 _ (HeckeWeil.Money.payLeft _ _ _ qq5 _ qq286)
                                                                    let qq288 := qq30 + qq270
                                                                    have qq289 := HeckeWeil.Money.payLeft _ _ _ qq288 _ (HeckeWeil.Money.payRight _ _ _ qq200 _ qq287)
                                                                    let qq290 := qq200 + (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248
                                                                      (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq5 + qq210)
                                                                    have qq291 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 6 (qq290 + qq288) (qq214 + qq288) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq289
                                                                    have qq292 := HeckeWeil.Money.payRight _ _ _ qq24 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 qq28 _ qq26 _
                                                                      (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ qq27 _
                                                                      (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
                                                                    have qq293 := HeckeWeil.Money.payRight _ _ _ qq290 _ (HeckeWeil.Money.payLeft _ _ _ qq270 _ qq292)
                                                                    let qq295 := HeckeWeil.Money.NormLemma.qp 99 0 * qq16
                                                                    have qq299 := fun (qq294 : 0 < qq295) => have qq298 := (fun (qq296 : qq16 ≤ 0) => have qq297 := (HeckeWeil.Money.DB.Same.np
                                                                      (HeckeWeil.Money.DB.scaleSame 99 0 qq16) qq296 :); (HeckeWeil.Money.absurdLe _ _ qq297 qq294 :) :); (HeckeWeil.Money.refuteLe _ _ qq298 :)
                                                                    let qq301 := HeckeWeil.Money.scale 1 qq295
                                                                    let qq302 := HeckeWeil.Money.scale 100 qq16
                                                                    let qq307 := HeckeWeil.Money.scale 100 qq4 + HeckeWeil.Money.scale 100 qq31
                                                                    let qq308 := qq79 + qq301 + qq307
                                                                    have qq309 := HeckeWeil.Money.payScale 1 100 qq308 (qq302 + qq301 + qq307) qq16 (@HeckeWeil.Money.payLeft 100 _ _ _ qq16 (@HeckeWeil.Money.payLeft 100 qq79 qq302 qq301 qq16
                                                                      (@HeckeWeil.Money.payLeaf 0 100 qq16)))
                                                                    have qq310 := HeckeWeil.Money.payScale 1 1 qq308 (qq79 + HeckeWeil.Money.scale 2 qq295 + qq307) qq295 (@HeckeWeil.Money.payLeft 1 _ _ qq307 qq295
                                                                      (@HeckeWeil.Money.payRight 1 qq301 _ qq79 qq295 (@HeckeWeil.Money.payLeaf 1 1 qq295)))
                                                                    have qq312 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 100 qq31) _ (HeckeWeil.Money.payLeaf 0 100 qq4)
                                                                    have qq313 := HeckeWeil.Money.payRight _ _ _ (qq79 + HeckeWeil.Money.scale 2 qq295) _ qq312
                                                                    have qq314 := HeckeWeil.Money.payRight _ _ _ (qq79 + HeckeWeil.Money.scale 2 qq295) _ (@HeckeWeil.Money.payRight 100 _ _ qq114 qq31 (@HeckeWeil.Money.payLeaf 100 100 qq31))
                                                                    have qq321 := fun (qq300 : qq301 = qq302) (qq303 : qq31 = qq4) (qq304 : qq31 ≤ qq16) (qq305 : 0 < qq4) => have qq311 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq309 qq310
                                                                      (HeckeWeil.Money.flipEq _ _ qq300) :); have qq315 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq313 qq314 (HeckeWeil.Money.flipEq _ _ qq303) :);
                                                                      have qq316 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq314 (@HeckeWeil.Money.payLeft 100 _ _ _ qq16 (@HeckeWeil.Money.payLeft 100 qq79 qq302 _ qq16
                                                                      (@HeckeWeil.Money.payLeaf 0 100 qq16))) qq304 :); have qq320 := (fun (qq306 : qq295 ≤ 0) => have qq317 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                                      (@HeckeWeil.Money.payLeft 1 _ _ qq307 qq295 (@HeckeWeil.Money.payRight 1 qq301 _ qq302 qq295 (@HeckeWeil.Money.payLeaf 1 1 qq295)))
                                                                      (@HeckeWeil.Money.payZero 1 _) qq306 :); have qq318 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 99 _ _ _ _ qq4 (@HeckeWeil.Money.payZero 100 _)
                                                                      (@HeckeWeil.Money.payRight 100 _ qq307 _ qq4 qq312) qq305) qq317 :); have qq319 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq311 qq315)
                                                                      (HeckeWeil.Money.stepLT _ _ _ qq316 qq318) :); (HeckeWeil.Money.crash _ qq319 :) :); (HeckeWeil.Money.refuteLe _ _ qq320 :)
                                                                    have qq322 := HeckeWeil.Money.protectCut _ qq321 (HeckeWeil.Money.DB.mulScale 99 0 qq16) (HeckeWeil.Money.DB.rpLog _ _ _ qq117 qq118) qq187
                                                                      (HeckeWeil.Money.DB.mulPP _ _ qq142 qq150)
                                                                    let qq329 := HeckeWeil.Money.scale 1 qq14
                                                                    let qq330 := qq329 + qq79
                                                                    let qq331 := HeckeWeil.Money.scale 1 qq25
                                                                    let qq332 := HeckeWeil.Money.scale 36 qq4 + (qq331 + HeckeWeil.Money.scale 36 qq31)
                                                                    let qq333 := qq329 + qq302
                                                                    let qq334 := qq333 + qq332
                                                                    have qq335 := HeckeWeil.Money.payScale 1 100 (qq330 + qq332) qq334 qq16 (@HeckeWeil.Money.payLeft 100 _ _ _ qq16 (@HeckeWeil.Money.payRight 100 qq79 qq302 _ qq16
                                                                      (@HeckeWeil.Money.payLeaf 0 100 qq16)))
                                                                    have qq336 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 36 qq31) _ (HeckeWeil.Money.payLeaf 1 1 qq25)
                                                                    have qq337 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 36 qq4) _ qq336
                                                                    have qq339 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 qq25) _ (HeckeWeil.Money.payLeaf 36 36 qq31)
                                                                    have qq340 := HeckeWeil.Money.payRight _ _ _ qq330 _ (HeckeWeil.Money.payRight _ _ _ qq114 _ qq339)
                                                                    let qq344 := qq329 + HeckeWeil.Money.scale 36 qq16
                                                                    have qq345 := HeckeWeil.Money.payRight _ _ _ qq344 _ (@HeckeWeil.Money.payRight 1 _ _ qq114 qq25 qq336)
                                                                    have qq346 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 36 qq16) _ (HeckeWeil.Money.payLeaf 1 1 qq14)
                                                                    have qq347 := HeckeWeil.Money.payLeft _ _ _ (qq114 + (qq331 + HeckeWeil.Money.scale 36 qq31)) _ qq346
                                                                    have qq349 := HeckeWeil.Money.payZero 36 (HeckeWeil.Money.scale 2 qq14 + HeckeWeil.Money.scale 36 qq16 + (qq114 + (qq331 + HeckeWeil.Money.scale 36 qq31)))
                                                                    have qq350 := HeckeWeil.Money.payLeft _ _ _ (qq331 + HeckeWeil.Money.scale 36 qq31) _ (HeckeWeil.Money.payLeaf 0 36 qq4)
                                                                    have qq351 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 qq14 + HeckeWeil.Money.scale 36 qq16) _ qq350
                                                                    have qq353 := HeckeWeil.Money.payRight _ _ _ qq329 _ (HeckeWeil.Money.payLeaf 36 64 qq16)
                                                                    have qq354 := HeckeWeil.Money.payScale 1 64 (qq344 + qq332) qq334 qq16 (HeckeWeil.Money.payLeft _ _ _ qq332 _ qq353)
                                                                    have qq359 := fun (qq323 : qq25 = qq302) (qq324 : qq31 = qq4) (qq325 : qq31 ≤ qq16) (qq326 : qq25 ≤ qq14) (qq327 : 0 < qq4) =>
                                                                      have qq338 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq335 (HeckeWeil.Money.payRight _ _ _ qq330 _ qq337) (HeckeWeil.Money.flipEq _ _ qq323) :);
                                                                      have qq341 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 36 _ _ qq330 qq4 (@HeckeWeil.Money.payLeft 36 qq114 _ _ qq4
                                                                      (@HeckeWeil.Money.payLeaf 0 36 qq4))) qq340 (HeckeWeil.Money.flipEq _ _ qq324) :); have qq342 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq340
                                                                      (@HeckeWeil.Money.payLeft 36 qq330 _ _ qq16 (@HeckeWeil.Money.payRight 36 qq79 _ qq329 qq16 (@HeckeWeil.Money.payLeaf 0 36 qq16))) qq325 :);
                                                                      have qq343 := (HeckeWeil.Money.stepLL _ _ _ qq338 (HeckeWeil.Money.stepLL _ _ _ qq341 qq342) :); have qq348 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq345 qq347 qq326 :);
                                                                      have qq352 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq349 qq351 qq327 :); have qq358 := (fun (qq328 : qq14 ≤ HeckeWeil.Money.scale 64 qq16) =>
                                                                      have qq355 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 qq344 _ qq332 qq14 qq346) qq354 qq328 :); have qq356 := (HeckeWeil.Money.stepLT _ _ _ qq348
                                                                      (HeckeWeil.Money.stepTL _ _ _ qq352 qq355) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq343 qq356) :) :); (HeckeWeil.Money.refuteLe _ _ qq358 :)
                                                                    have qq360 := HeckeWeil.Money.protectCut _ qq359 (HeckeWeil.Money.DB.powLog qq15 100) (HeckeWeil.Money.DB.rpLog _ _ _ qq117 qq118) qq187 qq197
                                                                      (HeckeWeil.Money.DB.mulPP _ _ qq142 qq150)
                                                                    have qq361 := HeckeWeil.Money.Bridge.cmpLt _ (HeckeWeil.Money.scale 64 qq16) _ (@HeckeWeil.Money.Bridge.dyadic _ qq16 _ (HeckeWeil.Money.Bridge.right qq16) 6) _ _ _
                                                                      (HeckeWeil.Money.Bridge.right qq14) (HeckeWeil.Money.protectCut _ qq299 qq322) qq360
                                                                    have qq362 := HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq291 qq271) qq293 qq361
                                                                    let qq363 := HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000003209543284798291587386549297296437770452992
                                                                      (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq5
                                                                    let qq364 := qq363 + qq210
                                                                    have qq365 := HeckeWeil.Money.payLeaf 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 1
                                                                    have qq366 := HeckeWeil.Money.payLeft _ _ _ qq17 _ (HeckeWeil.Money.payLeft _ _ _ qq199 _ qq365)
                                                                    let qq367 := qq24 + (qq26 + (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log qq14) + qq27)) + qq270
                                                                    have qq368 := HeckeWeil.Money.payLeft _ _ _ qq367 _ (HeckeWeil.Money.payLeft _ _ _ qq364 _ qq366)
                                                                    have qq369 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 qq288 _ _ _
                                                                      (HeckeWeil.Money.payLeft _ _ _ qq270 _ qq292)) qq368
                                                                    have qq370 := HeckeWeil.Money.payRight _ _ _ qq200 _ (@HeckeWeil.Money.payLeft 75482795759870253719299608918944551738015744 _ qq363 qq210 _
                                                                      (@HeckeWeil.Money.payLeft 75482795759870253719299608918944551738015744 _ _ qq5 _
                                                                      (@HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 75482795759870253719299608918944551738015744 _)))
                                                                    let qq371 := qq290 + qq367
                                                                    have qq372 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 128 qq371 (qq200 + qq364 + qq367) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                      (HeckeWeil.Money.payLeft _ _ _ qq367 _ qq370)
                                                                    have qq373 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq369 (HeckeWeil.Money.payNeg _ _ _ _ qq372)
                                                                    have qq374 := HeckeWeil.Money.payScale 1733 340282366920938463463374607431768211456
                                                                      (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + qq199 + qq17 + qq364 + qq288) qq371
                                                                      (Real.log qq14 + 1 + -HeckeWeil.Money.scale 128 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) qq373
                                                                    have qq375 := HeckeWeil.Money.payLeaf 136112946768375385385349842972707284582399999999999999999999999999999999999999999999999999999999998843627960398848605889391046053630176518995966267 1733 qq14
                                                                    have qq376 := HeckeWeil.Money.payRight _ _ _
                                                                      (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1) _ qq375
                                                                    have qq377 := HeckeWeil.Money.payLeft _ _ _ qq364 _ (HeckeWeil.Money.payLeft _ _ _ qq17 _ qq376)
                                                                    let qq384 := HeckeWeil.Money.scale 68 qq4 + (qq331 + HeckeWeil.Money.scale 68 qq31)
                                                                    let qq385 := qq333 + qq384
                                                                    have qq386 := HeckeWeil.Money.payScale 1 100 (qq330 + qq384) qq385 qq16 (@HeckeWeil.Money.payLeft 100 qq330 qq333 _ qq16
                                                                      (@HeckeWeil.Money.payRight 100 qq79 qq302 qq329 qq16 (@HeckeWeil.Money.payLeaf 0 100 qq16)))
                                                                    have qq388 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 qq25) _ (HeckeWeil.Money.payLeaf 68 68 qq31)
                                                                    have qq389 := HeckeWeil.Money.payRight _ _ _ qq330 _ (HeckeWeil.Money.payRight _ _ _ qq114 _ qq388)
                                                                    let qq393 := qq329 + HeckeWeil.Money.scale 68 qq16
                                                                    have qq394 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 68 qq31) _ (HeckeWeil.Money.payLeaf 1 1 qq25)
                                                                    have qq395 := HeckeWeil.Money.payRight _ _ _ qq393 _ (HeckeWeil.Money.payRight _ _ _ qq114 _ qq394)
                                                                    have qq396 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 68 qq16) _ (HeckeWeil.Money.payLeaf 1 1 qq14)
                                                                    have qq397 := HeckeWeil.Money.payLeft _ _ _ (qq114 + (qq331 + HeckeWeil.Money.scale 68 qq31)) _ qq396
                                                                    have qq399 := HeckeWeil.Money.payZero 68 (HeckeWeil.Money.scale 2 qq14 + HeckeWeil.Money.scale 68 qq16 + (qq114 + (qq331 + HeckeWeil.Money.scale 68 qq31)))
                                                                    have qq400 := HeckeWeil.Money.payLeft _ _ _ (qq331 + HeckeWeil.Money.scale 68 qq31) _ (HeckeWeil.Money.payLeaf 0 68 qq4)
                                                                    have qq401 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 qq14 + HeckeWeil.Money.scale 68 qq16) _ qq400
                                                                    have qq403 := HeckeWeil.Money.payRight _ _ _ qq329 _ (HeckeWeil.Money.payLeaf 68 32 qq16)
                                                                    have qq404 := HeckeWeil.Money.payScale 1 32 (qq393 + qq384) qq385 qq16 (HeckeWeil.Money.payLeft _ _ _ qq384 _ qq403)
                                                                    have qq409 := fun (qq378 : qq25 = qq302) (qq379 : qq31 = qq4) (qq380 : qq31 ≤ qq16) (qq381 : qq25 ≤ qq14) (qq382 : 0 < qq4) =>
                                                                      have qq387 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq386 (@HeckeWeil.Money.payRight 1 qq384 _ qq330 qq25 (@HeckeWeil.Money.payRight 1 _ _ _ qq25
                                                                      (@HeckeWeil.Money.payLeft 1 qq331 _ _ qq25 (HeckeWeil.Money.payLeaf 1 1 qq25)))) (HeckeWeil.Money.flipEq _ _ qq378) :); have qq390 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                                      (@HeckeWeil.Money.payRight 68 _ _ qq330 qq4 (@HeckeWeil.Money.payLeft 68 qq114 _ _ qq4 (@HeckeWeil.Money.payLeaf 0 68 qq4))) qq389 (HeckeWeil.Money.flipEq _ _ qq379) :);
                                                                      have qq391 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq389 (@HeckeWeil.Money.payLeft 68 qq330 _ _ qq16 (@HeckeWeil.Money.payRight 68 qq79 _ qq329 qq16
                                                                      (@HeckeWeil.Money.payLeaf 0 68 qq16))) qq380 :); have qq392 := (HeckeWeil.Money.stepLL _ _ _ qq387 (HeckeWeil.Money.stepLL _ _ _ qq390 qq391) :);
                                                                      have qq398 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq395 qq397 qq381 :); have qq402 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq399 qq401 qq382 :); have qq408 := (fun
                                                                      (qq383 : qq14 < HeckeWeil.Money.scale 32 qq16) => have qq405 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 qq393 _ qq384 qq14 qq396) qq404 qq383 :);
                                                                      have qq406 := (HeckeWeil.Money.stepLT _ _ _ qq398 (HeckeWeil.Money.stepTT _ _ _ qq402 qq405) :); (HeckeWeil.Money.crash _
                                                                      (HeckeWeil.Money.stepLT _ _ _ qq392 qq406) :) :); (HeckeWeil.Money.refuteLt _ _ qq408 :)
                                                                    have qq410 := HeckeWeil.Money.protectCut _ qq409 (HeckeWeil.Money.DB.powLog qq15 100) (HeckeWeil.Money.DB.rpLog _ _ _ qq117 qq118) qq187 qq197
                                                                      (HeckeWeil.Money.DB.mulPP _ _ qq142 qq150)
                                                                    have qq411 := HeckeWeil.Money.Bridge.pay _ (HeckeWeil.Money.scale 32 qq16) _ (@HeckeWeil.Money.Bridge.dyadic _ qq16 _ (HeckeWeil.Money.Bridge.right qq16) 5) _ _ _
                                                                      (HeckeWeil.Money.Bridge.right qq14) (HeckeWeil.Money.protectCut _ qq299 qq322) qq410
                                                                    have qq412 := HeckeWeil.Money.Bridge.tangent _ _ _ (HeckeWeil.Money.Bridge.right qq14) 128 qq411
                                                                    have qq413 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq374 (HeckeWeil.Money.payLeft _ _ _ qq288 _ qq377) qq412
                                                                    have qq414 := HeckeWeil.Money.payLeft _ _ _ qq288 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ qq364 qq18 _
                                                                      (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ qq210 qq363 _
                                                                      (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ qq209 _ qq102)))
                                                                    let qq415 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log 1) + qq209
                                                                    have qq416 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000003209543284798291587386549297296437770452992 1179418683747972714364056389358508620906496
                                                                      (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                    have qq417 := HeckeWeil.Money.payLeft _ _ _ qq415 _ (HeckeWeil.Money.payLeft _ _ _ qq5 _ qq416)
                                                                    have qq418 := HeckeWeil.Money.payLeft _ _ _ qq288 _ (HeckeWeil.Money.payRight _ _ _ qq18 _ qq417)
                                                                    let qq419 := qq18 + (qq6 + qq415)
                                                                    have qq420 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 2 (qq18 + (qq363 + qq415) + qq288) (qq419 + qq288) (Real.log
                                                                      (HeckeWeil.Money.NormLemma.qp 1 0)) qq418
                                                                    have qq421 := HeckeWeil.Money.payLeft _ _ _ qq38 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ qq32 _ qq121)
                                                                    have qq422 := HeckeWeil.Money.payRight _ _ _ qq419 _ (HeckeWeil.Money.payRight _ _ _ qq30 _ qq421)
                                                                    have qq423 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                    let qq436 := HeckeWeil.Money.scale 3544800000 qq16
                                                                    let qq437 := HeckeWeil.Money.scale 3544800000 qq4
                                                                    let qq438 := HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq437
                                                                    let qq439 := qq436 + qq438
                                                                    let qq440 := HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 283584000 qq14 + qq439
                                                                    let qq441 := HeckeWeil.Money.scale 3544800000 qq31
                                                                    let qq442 := HeckeWeil.Money.scale 35448000 qq25 + qq441
                                                                    let qq443 := HeckeWeil.Money.scale 17724 qq23 + qq442
                                                                    let qq444 := HeckeWeil.Money.scale 17724 qq11 + HeckeWeil.Money.scale 17724 qq20
                                                                    have qq445 := HeckeWeil.Money.payLeft _ _ _ qq444 _ (HeckeWeil.Money.payLeaf 0 17724 qq8)
                                                                    have qq446 := HeckeWeil.Money.payRight _ _ _ qq440 _ (HeckeWeil.Money.payLeft _ _ _ qq443 _ qq445)
                                                                    let qq447 := HeckeWeil.Money.scale 0 qq8 + qq444 + qq443
                                                                    have qq448 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1) _ (HeckeWeil.Money.payLeaf 283584000 248136000 qq14)
                                                                    have qq449 := HeckeWeil.Money.payLeft _ _ _ qq447 _ (HeckeWeil.Money.payLeft _ _ _ qq439 _ qq448)
                                                                    let qq450 := HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 531720000 qq14 + qq439
                                                                    have qq451 := HeckeWeil.Money.payScale 17724 14000 (qq440 + qq447) (qq450 + qq447) qq14 qq449
                                                                    have qq453 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 17724 qq20) _ (HeckeWeil.Money.payLeaf 17724 17724 qq11)
                                                                    have qq454 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17724 qq8) _ qq453
                                                                    have qq455 := HeckeWeil.Money.payRight _ _ _ qq450 _ (HeckeWeil.Money.payLeft _ _ _ qq443 _ qq454)
                                                                    let qq457 := HeckeWeil.Money.scale 17724 qq8 + (HeckeWeil.Money.scale 35448 qq11 + HeckeWeil.Money.scale 17724 qq20)
                                                                    let qq458 := qq457 + qq443
                                                                    have qq459 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1) _ (HeckeWeil.Money.payLeaf 248136000 283584000 qq14)
                                                                    have qq460 := HeckeWeil.Money.payLeft _ _ _ qq458 _ (HeckeWeil.Money.payLeft _ _ _ qq439 _ qq459)
                                                                    let qq461 := HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 248136000 qq14
                                                                    let qq462 := qq461 + qq439
                                                                    have qq463 := HeckeWeil.Money.payScale 17724 16000 (qq462 + qq458) (qq450 + qq458) qq14 qq460
                                                                    have qq464 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 35448 qq11) _ (HeckeWeil.Money.payLeaf 17724 17724 qq20)
                                                                    have qq465 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17724 qq8) _ qq464
                                                                    have qq466 := HeckeWeil.Money.payRight _ _ _ qq462 _ (HeckeWeil.Money.payLeft _ _ _ qq443 _ qq465)
                                                                    have qq469 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17724 qq8 + (HeckeWeil.Money.scale 35448 qq11 + HeckeWeil.Money.scale 35448 qq20)) _
                                                                      (@HeckeWeil.Money.payLeft 17724 qq70 _ qq442 qq23 (@HeckeWeil.Money.payLeaf 0 17724 qq23))
                                                                    let qq471 := qq70 + qq442
                                                                    let qq472 := qq457 + qq471
                                                                    have qq473 := HeckeWeil.Money.payLeft _ _ _ qq472 _ (@HeckeWeil.Money.payRight 3544800000 _ qq439 qq461 qq16 (@HeckeWeil.Money.payLeft 3544800000 qq79 qq436 qq438 qq16
                                                                      (@HeckeWeil.Money.payLeaf 0 3544800000 qq16)))
                                                                    let qq474 := qq461 + (qq79 + qq438)
                                                                    have qq475 := HeckeWeil.Money.payScale 35448000 100 (qq474 + qq472) (qq462 + qq472) qq16 qq473
                                                                    have qq476 := HeckeWeil.Money.payRight _ _ _ qq457 _ (@HeckeWeil.Money.payRight 35448000 qq442 _ qq70 qq25 (@HeckeWeil.Money.payLeft 35448000 _ _ qq441 qq25
                                                                      (@HeckeWeil.Money.payLeaf 35448000 35448000 qq25)))
                                                                    have qq478 := HeckeWeil.Money.payRight _ _ _ qq461 _ (@HeckeWeil.Money.payRight 3544800000 _ qq438 qq79 qq4 (@HeckeWeil.Money.payRight 3544800000 qq114 qq437 _ qq4
                                                                      (@HeckeWeil.Money.payLeaf 0 3544800000 qq4)))
                                                                    let qq479 := HeckeWeil.Money.scale 70896000 qq25
                                                                    let qq480 := qq457 + (qq70 + (qq479 + qq441))
                                                                    have qq481 := HeckeWeil.Money.payRight _ _ _ qq457 _ (@HeckeWeil.Money.payRight 3544800000 _ _ qq70 qq31 (@HeckeWeil.Money.payRight 3544800000 qq441 _ qq479 qq31
                                                                      (@HeckeWeil.Money.payLeaf 3544800000 3544800000 qq31)))
                                                                    let qq482 := qq79 + (HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq114)
                                                                    let qq483 := qq461 + qq482
                                                                    let qq486 := qq457 + (qq70 + (qq479 + HeckeWeil.Money.scale 7089600000 qq31))
                                                                    have qq487 := HeckeWeil.Money.payLeft _ _ _ qq486 _ (@HeckeWeil.Money.payLeft 6931 _ qq461 qq482 _ (@HeckeWeil.Money.payLeft 6931 _ _ _ _
                                                                      (@HeckeWeil.Money.payLeaf 0 6931 _)))
                                                                    let qq488 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 248136000 qq14
                                                                    let qq489 := qq488 + qq482 + qq486
                                                                    have qq490 := HeckeWeil.Money.payScale 1 6931 qq489 (qq483 + qq486) 1 qq487
                                                                    have qq491 := HeckeWeil.Money.payLeaf 27724 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                    have qq492 := HeckeWeil.Money.payRight _ _ _ qq79 _ (HeckeWeil.Money.payLeft _ _ _ qq114 _ qq491)
                                                                    have qq493 := HeckeWeil.Money.payLeft _ _ _ qq486 _ (HeckeWeil.Money.payRight _ _ _ qq488 _ qq492)
                                                                    have qq494 := HeckeWeil.Money.payScale 1 10000 qq489 (qq488 + (qq79 + (HeckeWeil.Money.scale 37724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq114)) + qq486)
                                                                      (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq493
                                                                    have qq496 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 37724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq114) _
                                                                      (HeckeWeil.Money.payLeaf 0 3544800000 qq16)
                                                                    have qq497 := HeckeWeil.Money.payLeft _ _ _ qq480 _ (HeckeWeil.Money.payRight _ _ _ qq488 _ qq496)
                                                                    have qq499 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payLeaf 248136000 35448000 qq14)
                                                                    have qq500 := HeckeWeil.Money.payLeft _ _ _ (qq436 + (HeckeWeil.Money.scale 37724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq114)) _ qq499
                                                                    let qq503 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 283584000 qq14
                                                                    have qq504 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 37724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 3544800000 qq4)
                                                                    have qq505 := HeckeWeil.Money.payRight _ _ _ qq503 _ (HeckeWeil.Money.payRight _ _ _ qq436 _ qq504)
                                                                    have qq507 := HeckeWeil.Money.payLeaf 37724 17724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                    have qq508 := HeckeWeil.Money.payRight _ _ _ qq436 _ (HeckeWeil.Money.payLeft _ _ _ qq437 _ qq507)
                                                                    let qq509 := HeckeWeil.Money.scale 17724 qq8 + qq444
                                                                    let qq510 := qq509 + qq471
                                                                    have qq511 := HeckeWeil.Money.payLeft _ _ _ qq510 _ (HeckeWeil.Money.payRight _ _ _ qq503 _ qq508)
                                                                    let qq512 := qq503 + (qq436 + (HeckeWeil.Money.scale 37724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq437))
                                                                    let qq513 := qq503 + (qq436 + (HeckeWeil.Money.scale 55448 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq437))
                                                                    have qq514 := HeckeWeil.Money.payScale 17724 1 (qq512 + qq510) (qq513 + qq510) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq511
                                                                    have qq515 := HeckeWeil.Money.payRight _ _ _ qq509 _ (@HeckeWeil.Money.payLeft 17724 qq70 _ qq442 qq23 (@HeckeWeil.Money.payLeaf 0 17724 qq23))
                                                                    have qq516 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq514 (HeckeWeil.Money.payRight _ _ _ qq513 _ qq515)
                                                                    have qq518 := HeckeWeil.Money.payRight _ _ _ qq503 _ (@HeckeWeil.Money.payRight 27724 qq438 _ qq436 _ (@HeckeWeil.Money.payLeft 27724 _ _ qq437 _
                                                                      (@HeckeWeil.Money.payLeaf 27724 27724 _)))
                                                                    let qq519 := qq509 + qq443
                                                                    have qq520 := HeckeWeil.Money.payScale 6931 4 (qq503 + qq439 + qq519) (qq513 + qq519) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                      (HeckeWeil.Money.payLeft _ _ _ qq519 _ qq518)
                                                                    have qq521 := HeckeWeil.Money.payLeft _ _ _ qq519 _ (@HeckeWeil.Money.payLeft 6931 qq503 _ qq439 _ (@HeckeWeil.Money.payLeft 6931 _ _ _ _
                                                                      (@HeckeWeil.Money.payLeaf 0 6931 _)))
                                                                    have qq526 := fun (qq424 : qq8 = HeckeWeil.Money.scale 14000 qq14) (qq425 : qq11 = -qq8) (qq426 : qq20 = HeckeWeil.Money.scale 16000 qq14) (qq427 : qq23 = -qq20)
                                                                      (qq428 : qq25 = qq302) (qq429 : qq31 = qq4) (qq430 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                      (qq431 : qq31 ≤ qq16) (qq432 : qq25 ≤ qq14) (qq433 : 0 < qq4) (qq434 : qq11 < HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq23) =>
                                                                      have qq452 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq446 qq451 (HeckeWeil.Money.weakenEq _ _ qq424) :); have qq456 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                                      (@HeckeWeil.Money.payNeg 17724 _ _ qq8 (@HeckeWeil.Money.payRight 17724 qq447 _ qq450 qq8 (HeckeWeil.Money.payLeft _ _ _ qq443 _ qq445))) qq455
                                                                      (HeckeWeil.Money.flipEq _ _ qq425) :); have qq467 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq463 qq466 (HeckeWeil.Money.flipEq _ _ qq426) :);
                                                                      have qq468 := (HeckeWeil.Money.stepLL _ _ _ qq452 (HeckeWeil.Money.stepLL _ _ _ qq456 qq467) :); have qq470 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                                      (HeckeWeil.Money.payRight _ _ _ qq462 _ qq469) (@HeckeWeil.Money.payNeg 17724 _ _ qq20 (@HeckeWeil.Money.payRight 17724 _ _ qq462 qq20
                                                                      (@HeckeWeil.Money.payLeft 17724 qq457 _ _ qq20 qq465))) (HeckeWeil.Money.weakenEq _ _ qq427) :); have qq477 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq475
                                                                      (HeckeWeil.Money.payRight _ _ _ qq474 _ qq476) (HeckeWeil.Money.flipEq _ _ qq428) :); have qq484 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                                      (HeckeWeil.Money.payLeft _ _ _ qq480 _ qq478) (HeckeWeil.Money.payRight _ _ _ qq483 _ qq481) (HeckeWeil.Money.flipEq _ _ qq429) :);
                                                                      have qq485 := (HeckeWeil.Money.stepLL _ _ _ qq470 (HeckeWeil.Money.stepLL _ _ _ qq477 qq484) :); have qq495 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq490 qq494 qq430 :);
                                                                      have qq498 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 3544800000 qq480 qq486 _ qq31 qq481) qq497 qq431 :);
                                                                      have qq501 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 35448000 qq472 qq480 _ qq25 qq476) (HeckeWeil.Money.payLeft _ _ _ qq472 _ qq500) qq432 :);
                                                                      have qq502 := (HeckeWeil.Money.stepTL _ _ _ qq495 (HeckeWeil.Money.stepLL _ _ _ qq498 qq501) :); have qq506 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                                                      (@HeckeWeil.Money.payZero 3544800000 _) (HeckeWeil.Money.payLeft _ _ _ qq472 _ qq505) qq433 :); have qq517 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                                                      (@HeckeWeil.Money.payRight 17724 _ qq472 _ qq11 (@HeckeWeil.Money.payLeft 17724 _ qq457 qq471 qq11 qq454)) qq516 qq434 :); have qq525 := (fun
                                                                      (qq435 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have qq522 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq520 qq521 qq435 :);
                                                                      have qq523 := (HeckeWeil.Money.stepTT _ _ _ qq506 (HeckeWeil.Money.stepTT _ _ _ qq517 qq522) :); have qq524 := (HeckeWeil.Money.stepLT _ _ _
                                                                      (HeckeWeil.Money.stepLL _ _ _ qq468 qq485) (HeckeWeil.Money.stepTT _ _ _ qq502 qq523) :); (HeckeWeil.Money.crash _ qq524 :) :); (HeckeWeil.Money.refuteLt _ _ qq525 :)
                                                                    have qq533 := fun (qq1 : (¬qq2 + qq2 ≤ 1 / ParamV.P u ^ (7 * A) :)) => have qq264 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ qq263 qq1) :);
                                                                      have qq265 := (HeckeWeil.Money.protectCut _ qq241 (HeckeWeil.Money.NormLemma.rr qq222) qq264 :); have qq266 := (HeckeWeil.Money.Bridge.cmpLt _ _ _
                                                                      (HeckeWeil.Money.Bridge.right qq10) _ (HeckeWeil.Money.scale 2 qq22) _ qq218 qq220 qq265 :); have qq267 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                                                      (HeckeWeil.Money.payLeft _ _ _ qq192 _ qq208) (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq215 qq217) qq266 :); have qq527 := (HeckeWeil.Money.protectCut _ qq526
                                                                      (HeckeWeil.Money.DB.powLog (ParamV.P u) 14000) (Real.log_inv qq7) (HeckeWeil.Money.DB.powLog (ParamV.P u) 16000) (Real.log_inv (ParamV.P u ^ 16000 :))
                                                                      (HeckeWeil.Money.DB.powLog qq15 100) (HeckeWeil.Money.DB.rpLog _ _ _ qq117 qq118) HeckeWeil.Money.LogConst.lower qq187 qq197
                                                                      (HeckeWeil.Money.DB.mulPP _ _ qq142 qq150) qq266 :); have qq528 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4
                                                                      (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ qq423 2) HeckeWeil.Money.DB.onePos qq527 :);
                                                                      have qq529 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq414 (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq420 qq422) qq528 :); have qq530 := (HeckeWeil.Money.stepTL _ _ _ qq362
                                                                      (HeckeWeil.Money.stepLL _ _ _ qq413 qq529) :); have qq531 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTL _ _ _ qq267 qq285) qq530 :);
                                                                      have qq532 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq87 qq154) (HeckeWeil.Money.stepTT _ _ _ qq205 qq531) :); (HeckeWeil.Money.crash _ qq532 :)
                                                                    exact Classical.byContradiction qq533)))
  · exact (p.step_overflow h h' tx a b c d e f).trans (by (set_option backward.isDefEq.respectTransparency false in
                                                           let q2 : ℝ := Nat.cast (Param.r u.base)
                                                           let q3 := Real.log q2
                                                           have q12 := fun (q4 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q5 : HeckeWeil.Money.scale 10000 (Real.log
                                                             (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q7 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _
                                                             (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _
                                                             (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q4 :); have q8 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _
                                                             (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                                                             (@HeckeWeil.Money.payLeaf 0 48045692 _))) q5 :); have q11 := (fun (q6 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q9 := (HeckeWeil.Money.stepTL _ _ _ q8
                                                             (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q6) :);
                                                             (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q7 q9) :) :); (HeckeWeil.Money.refuteLe _ _ q11 :)
                                                           have q13 := HeckeWeil.Money.protectCut _ q12 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                           have q14 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                           have q15 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                                             (@HeckeWeil.Money.NormLemma.qp_nat 9) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                                             (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                                           have q16 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q15
                                                           have q17 := HeckeWeil.Money.NormLemma.tr _ _ _ q16 (@HeckeWeil.Money.NormLemma.ti1' _)
                                                           have q18 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q17
                                                           let q19 : ℝ := Nat.cast u.base.t
                                                           have q20 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q18) (HeckeWeil.Money.NormLemma.rr q19)
                                                           have q21 := HeckeWeil.Money.Translate.yes _ _ q20 (Param.t_big u.base)
                                                           have q22 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q21
                                                           let q24 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q19)
                                                           let q25 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q19
                                                           have q28 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q24) _ (HeckeWeil.Money.payLeaf 0 1 q25)
                                                           have q29 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q3) _ q28
                                                           have q30 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q25) _ (HeckeWeil.Money.payLeaf 1 1 q24)
                                                           have q31 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q3) _ q30
                                                           have q36 := fun (q23 : q24 = q25) (q26 : q24 ≤ q3) => have q32 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q29 q31 (HeckeWeil.Money.flipEq _ _ q23) :); have q35 := (fun
                                                             (q27 : q3 < q25) => have q33 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q24 q3 q31 (@HeckeWeil.Money.payLeft 1 _ _ _ q3
                                                             (@HeckeWeil.Money.payLeaf 1 1 q3)) q26) (@HeckeWeil.Money.payLt 0 _ _ _ q3 q25 (@HeckeWeil.Money.payLeft 1 _ _ _ q3 (@HeckeWeil.Money.payLeaf 1 1 q3)) q29 q27) :);
                                                             (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q32 q33) :) :); (HeckeWeil.Money.refuteLt _ _ q35 :)
                                                           have q37 := HeckeWeil.Money.NormLemma.ticomm q19 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                           have q38 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                           have q39 := HeckeWeil.Money.DB.rpPos _ q19 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                           have q40 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _)
                                                             (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q19 q19 (@HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q19)))
                                                           have q41 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) q40
                                                           have q42 := HeckeWeil.Money.Translate.yes _ _ q41 (Param.r_eq u.base)
                                                           have q43 := HeckeWeil.Money.DB.logPosLe _ _ q39 (HeckeWeil.Money.flipEq _ _ q42)
                                                           have q44 := HeckeWeil.Money.protectCut _ q36 (HeckeWeil.Money.DB.rpLog _ _ _ q37 q38) q43
                                                           have q45 := HeckeWeil.Money.Bridge.pay _ _ _ (@HeckeWeil.Money.Bridge.right _) _ _ _ (HeckeWeil.Money.Bridge.right q3) (HeckeWeil.Money.DB.mulPP _ _ q13 q22) q44
                                                           let q47 := HeckeWeil.Money.NormLemma.qp 99 0 * q3
                                                           have q51 := fun (q46 : q47 ≤ 0) => have q50 := (fun (q48 : 0 < q3) => have q49 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 99 0 q3) q48 :);
                                                             (HeckeWeil.Money.absurdLt _ _ q49 q46 :) :); (HeckeWeil.Money.refuteLt _ _ q50 :)
                                                           let q53 := HeckeWeil.Money.scale 1 q47
                                                           let q54 := HeckeWeil.Money.scale 100 q3
                                                           let q56 := Real.log (q2 ^ 100)
                                                           let q57 := Real.log (P u)
                                                           let q60 := Real.log q3
                                                           let q61 := Real.log q25
                                                           let q62 := Real.log q19
                                                           let q63 := HeckeWeil.Money.scale 10 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log q57
                                                           let q66 := P u ^ 14000
                                                           let q67 := Real.log q66⁻¹
                                                           let q68 := Real.log (HeckeWeil.Money.NormLemma.qp 12799999999999999999999 0 * (Nat.cast N)⁻¹)
                                                           let q70 := Real.log (P u ^ 200000)
                                                           let q71 := Real.log (Nat.cast N)
                                                           let q75 := Real.log (Nat.cast N)⁻¹
                                                           let q92 := Real.log q66
                                                           let q95 := HeckeWeil.Money.scale 2048 q68
                                                           let q96 := q95 + HeckeWeil.Money.scale 2048 (Real.log (HeckeWeil.Money.NormLemma.qp 12799999999999999999999 0))
                                                           let q97 := HeckeWeil.Money.scale 2048 q70 + (HeckeWeil.Money.scale 20480 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 2048 (Real.log
                                                             (HeckeWeil.Money.NormLemma.qp 134217727 0)))
                                                           let q98 := HeckeWeil.Money.scale 2048 q71 + q96 + q97
                                                           let q99 := HeckeWeil.Money.scale 2048 q67 + HeckeWeil.Money.scale 2048 q75
                                                           have q100 := HeckeWeil.Money.payLeft _ _ _ q99 _ (HeckeWeil.Money.payLeaf 0 2048 q92)
                                                           have q101 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 409600000 q57 + (HeckeWeil.Money.scale 372000 (Real.log
                                                             (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 2048 (Real.log 1))) _ q100
                                                           let q102 := HeckeWeil.Money.scale 0 q92 + q99
                                                           have q103 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 372000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 2048 (Real.log 1)) _
                                                             (HeckeWeil.Money.payLeaf 409600000 28672000 q57)
                                                           have q104 := HeckeWeil.Money.payLeft _ _ _ q98 _ (HeckeWeil.Money.payLeft _ _ _ q102 _ q103)
                                                           let q105 := HeckeWeil.Money.scale 438272000 q57 + (HeckeWeil.Money.scale 372000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 2048 (Real.log 1))
                                                           have q106 := HeckeWeil.Money.payScale 2048 14000 (HeckeWeil.Money.scale 409600000 q57 + (HeckeWeil.Money.scale 372000 (Real.log
                                                             (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 2048 (Real.log 1)) + q102 + q98) (q105 + q102 + q98) q57 q104
                                                           let q108 := HeckeWeil.Money.scale 2048 q92
                                                           have q109 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2048 q75) _ (HeckeWeil.Money.payLeaf 2048 2048 q67)
                                                           have q110 := HeckeWeil.Money.payRight _ _ _ q105 _ (HeckeWeil.Money.payRight _ _ _ q108 _ q109)
                                                           have q112 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096 q67) _ (HeckeWeil.Money.payLeaf 0 2048 q75)
                                                           have q113 := HeckeWeil.Money.payRight _ _ _ q105 _ (HeckeWeil.Money.payRight _ _ _ q108 _ q112)
                                                           let q114 := q108 + (HeckeWeil.Money.scale 4096 q67 + HeckeWeil.Money.scale 0 q75)
                                                           let q115 := q105 + q114
                                                           have q116 := HeckeWeil.Money.payRight _ _ _ q115 _ (@HeckeWeil.Money.payLeft 2048 _ _ q97 q71 (@HeckeWeil.Money.payLeft 2048 _ _ q96 q71 (@HeckeWeil.Money.payLeaf 0 2048 q71)))
                                                           let q119 := HeckeWeil.Money.scale 0 q71 + q96
                                                           let q120 := q119 + q97
                                                           have q121 := HeckeWeil.Money.payLeft _ _ _ q120 _ (@HeckeWeil.Money.payLeft 409600000 _ q105 q114 q57 (@HeckeWeil.Money.payLeft 409600000 _ _ _ q57
                                                             (@HeckeWeil.Money.payLeaf 28672000 409600000 q57)))
                                                           let q122 := HeckeWeil.Money.scale 28672000 q57
                                                           let q123 := q122 + (HeckeWeil.Money.scale 372000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 2048 (Real.log 1)) + q114
                                                           have q124 := HeckeWeil.Money.payScale 2048 200000 (q123 + q120) (q115 + q120) q57 q121
                                                           have q125 := HeckeWeil.Money.payRight _ _ _ q123 _ (@HeckeWeil.Money.payRight 2048 q97 _ q119 q70 (@HeckeWeil.Money.payLeft 2048 _ _ _ q70 (@HeckeWeil.Money.payLeaf 2048 2048 q70)))
                                                           have q127 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 372000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 2048 (Real.log 1))
                                                           have q128 := HeckeWeil.Money.payLeft _ _ _ q114 _ (HeckeWeil.Money.payRight _ _ _ q122 _ q127)
                                                           let q129 := HeckeWeil.Money.scale 4096 q70 + (HeckeWeil.Money.scale 20480 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 2048 (Real.log
                                                             (HeckeWeil.Money.NormLemma.qp 134217727 0)))
                                                           have q130 := HeckeWeil.Money.payLeft _ _ _ (q119 + q129) _ q128
                                                           have q132 := HeckeWeil.Money.payLeaf 0 2048 (Real.log (HeckeWeil.Money.NormLemma.qp 12799999999999999999999 0))
                                                           have q133 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q71) _ (HeckeWeil.Money.payRight _ _ _ q95 _ q132)
                                                           let q134 := q122 + (HeckeWeil.Money.scale 372000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 0 (Real.log 1)) + q114
                                                           have q135 := HeckeWeil.Money.payRight _ _ _ q134 _ (HeckeWeil.Money.payLeft _ _ _ q129 _ q133)
                                                           let q136 := HeckeWeil.Money.scale 0 q71 + (q95 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 12799999999999999999999 0)))
                                                           have q137 := HeckeWeil.Money.payLeaf 20480 20480 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                           have q138 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2048 (Real.log (HeckeWeil.Money.NormLemma.qp 134217727 0))) _ q137
                                                           have q139 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096 q70) _ q138
                                                           have q140 := HeckeWeil.Money.payRight _ _ _ q134 _ (HeckeWeil.Money.payRight _ _ _ q136 _ q139)
                                                           let q141 := HeckeWeil.Money.scale 4096 q70 + (HeckeWeil.Money.scale 40960 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 2048 (Real.log
                                                             (HeckeWeil.Money.NormLemma.qp 134217727 0)))
                                                           let q142 := q136 + q141
                                                           let q143 := q134 + q142
                                                           have q144 := HeckeWeil.Money.payScale 2048 10 (q134 + (q136 + q129)) q143 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) q140
                                                           have q145 := HeckeWeil.Money.payLeaf 2048 2048 (Real.log (HeckeWeil.Money.NormLemma.qp 134217727 0))
                                                           have q146 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q145
                                                           have q147 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096 q70) _ q146
                                                           have q148 := HeckeWeil.Money.payRight _ _ _ q134 _ (HeckeWeil.Money.payRight _ _ _ q136 _ q147)
                                                           have q151 := HeckeWeil.Money.payLeaf 372000 55296 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                           have q152 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log 1)) _ q151
                                                           have q153 := HeckeWeil.Money.payLeft _ _ _ q114 _ (HeckeWeil.Money.payRight _ _ _ q122 _ q152)
                                                           have q154 := HeckeWeil.Money.payScale 2048 27 q143 (q122 + (HeckeWeil.Money.scale 427296 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 0
                                                             (Real.log 1)) + q114 + q142) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q142 _ q153)
                                                           have q155 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 427296 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 2048 (Real.log 1))
                                                           have q156 := HeckeWeil.Money.payLeft _ _ _ q114 _ (HeckeWeil.Money.payRight _ _ _ q122 _ q155)
                                                           have q157 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q154 (HeckeWeil.Money.payLeft _ _ _ q142 _ q156)
                                                           have q159 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 12799999999999999999999 0))) _ (HeckeWeil.Money.payLeaf 0 2048 q68)
                                                           have q160 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q71) _ q159
                                                           let q161 := q122 + (HeckeWeil.Money.scale 427296 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 2048 (Real.log 1))
                                                           let q162 := q161 + q114
                                                           have q163 := HeckeWeil.Money.payRight _ _ _ q162 _ (HeckeWeil.Money.payLeft _ _ _ q141 _ q160)
                                                           have q164 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q68) _ q132
                                                           have q165 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q71) _ q164
                                                           have q166 := HeckeWeil.Money.payRight _ _ _ q162 _ (HeckeWeil.Money.payLeft _ _ _ q141 _ q165)
                                                           have q167 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q166 (@HeckeWeil.Money.payLeft 2048 q162 _ _ q75 (@HeckeWeil.Money.payRight 2048 q114 _ q161 q75
                                                             (HeckeWeil.Money.payRight _ _ _ q108 _ q112)))
                                                           let q169 := q108 + (HeckeWeil.Money.scale 4096 q67 + HeckeWeil.Money.scale 2048 q75)
                                                           have q170 := HeckeWeil.Money.payLeaf 427296 95110 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                           have q171 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2048 (Real.log 1)) _ q170
                                                           have q172 := HeckeWeil.Money.payLeft _ _ _ q169 _ (HeckeWeil.Money.payRight _ _ _ q122 _ q171)
                                                           let q173 := HeckeWeil.Money.scale 0 q68 + HeckeWeil.Money.scale 2048 (Real.log (HeckeWeil.Money.NormLemma.qp 12799999999999999999999 0))
                                                           let q174 := HeckeWeil.Money.scale 0 q71 + q173
                                                           let q175 := q174 + q129
                                                           let q176 := q161 + q169
                                                           let q177 := q176 + q175
                                                           let q178 := q122 + (HeckeWeil.Money.scale 522406 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 2048 (Real.log 1))
                                                           let q179 := q178 + q169
                                                           have q180 := HeckeWeil.Money.payScale 5 19022 q177 (q179 + q175) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q175 _ q172)
                                                           have q183 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 2048 (Real.log
                                                             (HeckeWeil.Money.NormLemma.qp 134217727 0))) _ (HeckeWeil.Money.payLeaf 2048 2048 q70)
                                                           have q184 := HeckeWeil.Money.payRight _ _ _ q179 _ (HeckeWeil.Money.payRight _ _ _ q174 _ q183)
                                                           have q185 := HeckeWeil.Money.payRight _ _ _ q179 _ (@HeckeWeil.Money.payLeft 2048 q174 _ q97 q71 (@HeckeWeil.Money.payLeft 2048 _ _ q173 q71 (@HeckeWeil.Money.payLeaf 0 2048 q71)))
                                                           let q186 := q108 + q99
                                                           have q187 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2048 (Real.log (HeckeWeil.Money.NormLemma.qp 12799999999999999999999 0))) _ (HeckeWeil.Money.payLeaf 0 2048 q68)
                                                           have q188 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2048 q71) _ q187
                                                           have q189 := HeckeWeil.Money.payRight _ _ _ (q178 + q186) _ (HeckeWeil.Money.payLeft _ _ _ q97 _ q188)
                                                           have q192 := HeckeWeil.Money.payLeaf 150406 372000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                           have q193 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2048 (Real.log 1)) _ q192
                                                           have q194 := HeckeWeil.Money.payLeft _ _ _ q186 _ (HeckeWeil.Money.payRight _ _ _ q122 _ q193)
                                                           have q195 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 150406 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 2048 (Real.log 1)) _
                                                             (HeckeWeil.Money.payLeaf 28672000 380928000 q57)
                                                           have q196 := HeckeWeil.Money.payLeft _ _ _ q98 _ (HeckeWeil.Money.payLeft _ _ _ q186 _ q195)
                                                           have q197 := HeckeWeil.Money.payScale 372000 1024 (q122 + (HeckeWeil.Money.scale 150406 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 2048
                                                             (Real.log 1)) + q186 + q98) (HeckeWeil.Money.scale 409600000 q57 + (HeckeWeil.Money.scale 150406 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 2048
                                                             (Real.log 1)) + q186 + q98) q57 q196
                                                           have q201 := HeckeWeil.Money.Bridge.dyadic _ _ _ (HeckeWeil.Money.Bridge.right q57) 10
                                                           have q202 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                           have q205 := fun (q198 : Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < q63) (q199 : 0 < q57) => have q204 := (fun (q200 : HeckeWeil.Money.scale 1024 q57 ≤ Real.log
                                                             (HeckeWeil.Money.NormLemma.qp 1 0)) => have q203 := (HeckeWeil.Money.Bridge.cmpLe _ (HeckeWeil.Money.scale 1024 q57) _ q201 _ _ _ q202 q199 q200 :);
                                                             (HeckeWeil.Money.absurdLe _ _ q203 q198 :) :); (HeckeWeil.Money.refuteLe _ _ q204 :)
                                                           have q210 := fun (q206 : 0 < q47) => have q209 := (fun (q207 : q3 ≤ 0) => have q208 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 99 0 q3) q207 :);
                                                             (HeckeWeil.Money.absurdLe _ _ q208 q206 :) :); (HeckeWeil.Money.refuteLe _ _ q209 :)
                                                           have q217 := HeckeWeil.Money.payLeaf 150406 221594 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                           have q218 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2048 (Real.log 1)) _ q217
                                                           have q219 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 409600000 q57) _ q218
                                                           have q220 := HeckeWeil.Money.payLeft _ _ _ q98 _ (HeckeWeil.Money.payLeft _ _ _ q186 _ q219)
                                                           have q226 := fun (q221 : 0 ≤ q25) (q222 : 0 < q19) => have q225 := (fun (q223 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) < 0) => HeckeWeil.Money.absurdLt _ _
                                                             (HeckeWeil.Money.DB.mulMP _ _ q223 q222) q221 :); (HeckeWeil.Money.refuteLt _ _ q225 :)
                                                           have q232 := fun (q52 : q53 = q54 → q24 = q25 → 0 < q47 → q3 ≤ q24 → 0 < q25) (q55 : q56 = q54 → q53 = q54 → q56 ≤ q57 → 0 < q47 → HeckeWeil.Money.scale 32 q3 ≤ q57)
                                                             (q58 : q56 = q54 → q53 = q54 → q56 ≤ q57 → 0 < q47 → HeckeWeil.Money.scale 64 q3 < q57) (q59 : HeckeWeil.Money.scale 6 (Real.log
                                                             (HeckeWeil.Money.NormLemma.qp 1 0)) + q60 < Real.log q57 → q61 ≤ q60 → q61 = Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q62 → Real.log (Real.exp
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q62 → HeckeWeil.Money.scale 10000
                                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1 → HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log
                                                             (HeckeWeil.Money.NormLemma.qp 1 0)) → Real.log (Real.exp
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 → HeckeWeil.Money.scale 1
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 → Real.log
                                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < q63) (q64 : q25 ≤ q3) (q65 : q67 < q68) (q69 : q70 ≤ q71) (q72 : q56 ≤ q57) (q73 : q3 ≤ q24) (q74 : q68 = Real.log
                                                             (HeckeWeil.Money.NormLemma.qp 12799999999999999999999 0) + q75) (q76 : q24 = q25) (q77 : Real.log (Real.exp
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q62) (q78 : 0 < q19)
                                                             (q79 : HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q80 : Real.log
                                                             (HeckeWeil.Money.NormLemma.qp 134217727 0) = HeckeWeil.Money.scale 27 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q81 : Real.log
                                                             (HeckeWeil.Money.NormLemma.qp 12799999999999999999999 0) = HeckeWeil.Money.scale 10 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log
                                                             (HeckeWeil.Money.NormLemma.qp 134217727 0)) (q82 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1)
                                                             (q83 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q84 : Real.log 1 = 0) (q85 : Real.log (Real.exp
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                             (q86 : HeckeWeil.Money.scale 1
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
                                                             (q87 : q53 = q54) (q88 : q56 = q54) (q89 : q70 = HeckeWeil.Money.scale 200000 q57) (q90 : q75 = -q71) (q91 : q67 = -q92) (q93 : q92 = HeckeWeil.Money.scale 14000 q57) =>
                                                             have q107 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q98 _ q101) q106 (HeckeWeil.Money.weakenEq _ _ q93) :);
                                                             have q111 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payNeg 2048 _ _ q92 (@HeckeWeil.Money.payLeft 2048 _ _ q98 q92
                                                             (@HeckeWeil.Money.payRight 2048 q102 _ q105 q92 q100))) (HeckeWeil.Money.payLeft _ _ _ q98 _ q110) (HeckeWeil.Money.flipEq _ _ q91) :);
                                                             have q117 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q98 _ q113) (HeckeWeil.Money.payNeg _ _ _ _ q116) (HeckeWeil.Money.weakenEq _ _ q90) :);
                                                             have q118 := (HeckeWeil.Money.stepLL _ _ _ q107 (HeckeWeil.Money.stepLL _ _ _ q111 q117) :); have q126 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q124 q125
                                                             (HeckeWeil.Money.flipEq _ _ q89) :); have q131 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q130 (@HeckeWeil.Money.payZero 2048 _) (HeckeWeil.Money.weakenEq _ _ q84) :);
                                                             have q149 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q135 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q144 q148) (@HeckeWeil.Money.weakenEq _ _ q81) :);
                                                             have q150 := (HeckeWeil.Money.stepLL _ _ _ q126 (HeckeWeil.Money.stepLL _ _ _ q131 q149) :); have q158 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q148 q157
                                                             (@HeckeWeil.Money.weakenEq _ _ q80) :); have q168 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q163 q167 (@HeckeWeil.Money.weakenEq q68 _ q74) :);
                                                             have q181 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 5 4096 _ _ _ (@HeckeWeil.Money.payRight 20480 _ _ _ _
                                                             (@HeckeWeil.Money.payRight 20480 q129 q141 _ _ q139))) q180 q79 :); have q182 := (HeckeWeil.Money.stepLL _ _ _ q158 (HeckeWeil.Money.stepLL _ _ _ q168 q181) :);
                                                             have q190 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 2048 _ q179 _ q67 (@HeckeWeil.Money.payRight 2048 _ q169 q178 q67
                                                             (HeckeWeil.Money.payRight _ _ _ q108 _ q109))) q189 q65 :); have q191 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q184 q185 q69) q190 :); have q231 := (fun
                                                             (q94 : 0 < q47) => have q211 := (HeckeWeil.Money.Bridge.cmpLt _ (HeckeWeil.Money.scale 64 q3) _ (@HeckeWeil.Money.Bridge.dyadic _ q3 q60 (HeckeWeil.Money.Bridge.right q3) 6) _ _ _
                                                             (HeckeWeil.Money.Bridge.right q57) (HeckeWeil.Money.protectCut _ q210 q94) (q58 q88 q87 q72 q94) :); have q212 := (HeckeWeil.Money.Bridge.cmpLe _ _ _
                                                             (HeckeWeil.Money.Bridge.right q25) _ _ _ (HeckeWeil.Money.Bridge.right q3) (q52 q87 q76 q94 q73) q64 :); have q213 := (HeckeWeil.Money.DB.mulLogP _ _ (q52 q87 q76 q94 q73) :);
                                                             have q214 := (HeckeWeil.Money.Bridge.pay _ (HeckeWeil.Money.scale 32 q3) _ (@HeckeWeil.Money.Bridge.dyadic _ q3 q60 (HeckeWeil.Money.Bridge.right q3) 5) _ _ _
                                                             (HeckeWeil.Money.Bridge.right q57) (HeckeWeil.Money.protectCut _ q210 q94) (q55 q88 q87 q72 q94) :); have q215 := (HeckeWeil.Money.protectCut _ q205
                                                             (q59 q211 q212 q213 q77 q82 q83 q85 q86) q214 :); have q216 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q98 _ q194) q197 q215 :);
                                                             have q227 := (HeckeWeil.Money.protectCut _ q226 (HeckeWeil.Money.relax _ _ (q52 q87 q76 q94 q73)) q78 :); have q228 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                             (@HeckeWeil.Money.payZero 221594 _) q220 q227 :); have q229 := (HeckeWeil.Money.stepTT _ _ _ q191 (HeckeWeil.Money.stepTL _ _ _ q216 q228) :);
                                                             have q230 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q118 q150) (HeckeWeil.Money.stepLT _ _ _ q182 q229) :); (HeckeWeil.Money.crash _ q230 :) :);
                                                             (HeckeWeil.Money.refuteLt _ _ q231 :)
                                                           let q238 := HeckeWeil.Money.scale 0 q47
                                                           let q239 := HeckeWeil.Money.scale 100 q25 + HeckeWeil.Money.scale 100 q24
                                                           let q240 := q54 + q238 + q239
                                                           have q241 := HeckeWeil.Money.payScale 1 1 q240 (q54 + q53 + q239) q47 (@HeckeWeil.Money.payLeft 1 _ _ _ q47 (@HeckeWeil.Money.payRight 1 _ q53 q54 q47
                                                             (@HeckeWeil.Money.payLeaf 0 1 q47)))
                                                           have q242 := HeckeWeil.Money.payScale 1 100 q240 (HeckeWeil.Money.scale 200 q3 + q238 + q239) q3 (@HeckeWeil.Money.payLeft 100 _ _ q239 q3
                                                             (@HeckeWeil.Money.payLeft 100 q54 _ q238 q3 (@HeckeWeil.Money.payLeaf 100 100 q3)))
                                                           have q244 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 q25) _ (HeckeWeil.Money.payLeaf 0 100 q24)
                                                           have q245 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q3 + q238) _ q244
                                                           have q246 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q24) _ (HeckeWeil.Money.payLeaf 100 100 q25)
                                                           have q247 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q3 + q238) _ q246
                                                           have q249 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale 200 q3 + q238 + (HeckeWeil.Money.scale 200 q25 + HeckeWeil.Money.scale 0 q24))
                                                           have q250 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q3) _ (HeckeWeil.Money.payLeaf 0 1 q47)
                                                           have q251 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 200 q25 + HeckeWeil.Money.scale 0 q24) _ q250
                                                           have q257 := fun (q233 : q53 = q54) (q234 : q24 = q25) (q235 : 0 < q47) (q236 : q3 ≤ q24) => have q243 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q241 q242
                                                             (HeckeWeil.Money.weakenEq _ _ q233) :); have q248 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q245 q247 (HeckeWeil.Money.weakenEq _ _ q234) :);
                                                             have q252 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 100 _ _ _ q3 (@HeckeWeil.Money.payLeft 100 q54 _ q53 q3 (@HeckeWeil.Money.payLeaf 100 100 q3)))
                                                             (@HeckeWeil.Money.payRight 100 _ q239 _ q24 q244) q236 :); have q256 := (fun (q237 : q25 ≤ 0) => have q253 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 100 _ _ _ q25 _
                                                             (@HeckeWeil.Money.payRight 100 _ _ _ q25 q246) (@HeckeWeil.Money.payZero 100 _) q237) q252 :); have q254 := (HeckeWeil.Money.stepTL _ _ _
                                                             (HeckeWeil.Money.payLt _ _ _ _ _ _ q249 q251 q235) q253 :); have q255 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q243 q248) q254 :);
                                                             (HeckeWeil.Money.crash _ q255 :) :); (HeckeWeil.Money.refuteLe _ _ q256 :)
                                                           let q263 := HeckeWeil.Money.scale 25 q57
                                                           let q264 := q263 + HeckeWeil.Money.scale 0 q3
                                                           let q265 := HeckeWeil.Money.scale 17 q47
                                                           let q266 := HeckeWeil.Money.scale 25 q56
                                                           let q267 := q265 + q266
                                                           let q268 := q263 + HeckeWeil.Money.scale 2500 q3
                                                           have q269 := HeckeWeil.Money.payScale 25 100 (q264 + q267) (q268 + q267) q3 (@HeckeWeil.Money.payLeft 2500 _ _ _ q3 (@HeckeWeil.Money.payRight 2500 _ _ _ q3
                                                             (@HeckeWeil.Money.payLeaf 0 2500 q3)))
                                                           let q271 := HeckeWeil.Money.scale 50 q56
                                                           let q272 := q238 + q271
                                                           let q273 := q264 + q272
                                                           have q274 := HeckeWeil.Money.payScale 17 1 q273 (q264 + (q265 + q271)) q47 (@HeckeWeil.Money.payRight 17 _ _ q264 q47 (@HeckeWeil.Money.payLeft 17 q238 q265 _ q47
                                                             (@HeckeWeil.Money.payLeaf 0 17 q47)))
                                                           let q275 := q263 + HeckeWeil.Money.scale 1700 q3
                                                           have q276 := HeckeWeil.Money.payScale 17 100 q273 (q275 + q272) q3 (@HeckeWeil.Money.payLeft 1700 q264 _ q272 q3 (@HeckeWeil.Money.payRight 1700 _ _ q263 q3
                                                             (@HeckeWeil.Money.payLeaf 0 1700 q3)))
                                                           let q279 := q238 + q266
                                                           let q280 := q268 + q279
                                                           have q281 := HeckeWeil.Money.payScale 25 32 (q275 + q279) q280 q3 (@HeckeWeil.Money.payLeft 800 q275 q268 _ q3 (@HeckeWeil.Money.payRight 800 _ _ q263 q3
                                                             (@HeckeWeil.Money.payLeaf 1700 800 q3)))
                                                           have q283 := HeckeWeil.Money.payLeft _ _ _ q266 _ (HeckeWeil.Money.payLeaf 0 17 q47)
                                                           have q288 := fun (q258 : q56 = q54) (q259 : q53 = q54) (q260 : q56 ≤ q57) (q261 : 0 < q47) => have q270 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q269
                                                             (@HeckeWeil.Money.payRight 25 q267 _ q264 q56 (@HeckeWeil.Money.payRight 25 q266 _ q265 q56 (@HeckeWeil.Money.payLeaf 25 25 q56))) (HeckeWeil.Money.flipEq _ _ q258) :);
                                                             have q277 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q274 q276 (HeckeWeil.Money.weakenEq _ _ q259) :); have q278 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                             (@HeckeWeil.Money.payRight 25 _ q272 q275 q56 (@HeckeWeil.Money.payRight 25 q266 q271 q238 q56 (@HeckeWeil.Money.payLeaf 25 25 q56))) (@HeckeWeil.Money.payLeft 25 q275 _ _ q57
                                                             (@HeckeWeil.Money.payLeft 25 q263 _ _ q57 (@HeckeWeil.Money.payLeaf 25 25 q57))) q260 :); have q284 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payZero 17 q280)
                                                             (HeckeWeil.Money.payRight _ _ _ q268 _ q283) q261 :); have q287 := (fun (q262 : q57 < HeckeWeil.Money.scale 32 q3) => have q282 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                                             (@HeckeWeil.Money.payLeft 25 q275 _ _ q57 (@HeckeWeil.Money.payLeft 25 q263 _ _ q57 (@HeckeWeil.Money.payLeaf 25 25 q57))) q281 q262 :);
                                                             have q285 := (HeckeWeil.Money.stepLT _ _ _ q278 (HeckeWeil.Money.stepTT _ _ _ q282 q284) :); have q286 := (HeckeWeil.Money.stepLT _ _ _
                                                             (HeckeWeil.Money.stepLL _ _ _ q270 q277) q285 :); (HeckeWeil.Money.crash _ q286 :) :); (HeckeWeil.Money.refuteLt _ _ q287 :)
                                                           let q294 := HeckeWeil.Money.scale 9 q47
                                                           let q295 := q294 + q266
                                                           have q296 := HeckeWeil.Money.payScale 25 100 (q264 + q295) (q268 + q295) q3 (@HeckeWeil.Money.payLeft 2500 q264 q268 _ q3 (@HeckeWeil.Money.payRight 2500 _ _ q263 q3
                                                             (@HeckeWeil.Money.payLeaf 0 2500 q3)))
                                                           have q298 := HeckeWeil.Money.payScale 9 1 q273 (q264 + (q294 + q271)) q47 (@HeckeWeil.Money.payRight 9 q272 _ q264 q47 (@HeckeWeil.Money.payLeft 9 q238 q294 q271 q47
                                                             (@HeckeWeil.Money.payLeaf 0 9 q47)))
                                                           let q299 := q263 + HeckeWeil.Money.scale 900 q3
                                                           have q300 := HeckeWeil.Money.payScale 9 100 q273 (q299 + q272) q3 (@HeckeWeil.Money.payLeft 900 q264 _ q272 q3 (@HeckeWeil.Money.payRight 900 _ _ q263 q3
                                                             (@HeckeWeil.Money.payLeaf 0 900 q3)))
                                                           have q302 := HeckeWeil.Money.payRight _ _ _ q238 _ (HeckeWeil.Money.payLeaf 25 25 q56)
                                                           have q304 := HeckeWeil.Money.payRight _ _ _ q263 _ (HeckeWeil.Money.payLeaf 900 1600 q3)
                                                           have q305 := HeckeWeil.Money.payScale 25 64 (q299 + q279) q280 q3 (HeckeWeil.Money.payLeft _ _ _ q279 _ q304)
                                                           have q307 := HeckeWeil.Money.payLeft _ _ _ q266 _ (HeckeWeil.Money.payLeaf 0 9 q47)
                                                           have q312 := fun (q289 : q56 = q54) (q290 : q53 = q54) (q291 : q56 ≤ q57) (q292 : 0 < q47) => have q297 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q296
                                                             (@HeckeWeil.Money.payRight 25 q295 _ q264 q56 (@HeckeWeil.Money.payRight 25 q266 q271 q294 q56 (@HeckeWeil.Money.payLeaf 25 25 q56))) (HeckeWeil.Money.flipEq _ _ q289) :);
                                                             have q301 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q298 q300 (HeckeWeil.Money.weakenEq _ _ q290) :); have q303 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                             (HeckeWeil.Money.payRight _ _ _ q299 _ q302) (@HeckeWeil.Money.payLeft 25 q299 _ q279 q57 (@HeckeWeil.Money.payLeft 25 q263 _ _ q57 (@HeckeWeil.Money.payLeaf 25 25 q57))) q291 :);
                                                             have q308 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payZero 9 q280) (HeckeWeil.Money.payRight _ _ _ q268 _ q307) q292 :); have q311 := (fun
                                                             (q293 : q57 ≤ HeckeWeil.Money.scale 64 q3) => have q306 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 25 q299 _ q279 q57
                                                             (@HeckeWeil.Money.payLeft 25 q263 _ _ q57 (@HeckeWeil.Money.payLeaf 25 25 q57))) q305 q293 :); have q309 := (HeckeWeil.Money.stepLT _ _ _ q303
                                                             (HeckeWeil.Money.stepLT _ _ _ q306 q308) :); have q310 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q297 q301) q309 :); (HeckeWeil.Money.crash _ q310 :) :);
                                                             (HeckeWeil.Money.refuteLe _ _ q311 :)
                                                           let q322 := HeckeWeil.Money.scale 625 q60 + HeckeWeil.Money.scale 625 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                           let q323 := HeckeWeil.Money.scale 625 q61 + (HeckeWeil.Money.scale 625 q62 + HeckeWeil.Money.scale 625 (Real.log (Real.exp
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
                                                           let q324 := q322 + q323
                                                           let q325 := HeckeWeil.Money.scale 625 (Real.log q57)
                                                           let q326 := HeckeWeil.Money.scale 62500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000069320000 (Real.log
                                                             (HeckeWeil.Money.NormLemma.qp 1 0)) + q325
                                                           have q327 := HeckeWeil.Money.payLeaf 43318750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048045692 6250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                                                           have q328 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 625
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q327
                                                           have q329 := HeckeWeil.Money.payLeft _ _ _ q324 _ (HeckeWeil.Money.payLeft _ _ _ q326 _ q328)
                                                           let q330 := HeckeWeil.Money.scale 43318750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048045692 1 + HeckeWeil.Money.scale 625
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q326
                                                           let q331 := q330 + q324
                                                           let q332 := HeckeWeil.Money.scale 43325000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048045692 1 + HeckeWeil.Money.scale 625
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q326
                                                           have q333 := HeckeWeil.Money.payScale 625 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q331 (q332 + q324) 1 q329
                                                           have q334 := HeckeWeil.Money.payLeaf 625 625 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                           have q335 := HeckeWeil.Money.payRight _ _ _
                                                             (HeckeWeil.Money.scale 43318750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048045692 1) _ q334
                                                           have q336 := HeckeWeil.Money.payLeft _ _ _ q324 _ (HeckeWeil.Money.payLeft _ _ _ q326 _ q335)
                                                           have q337 := HeckeWeil.Money.payScale 625 1 q331
                                                             (HeckeWeil.Money.scale 43318750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048045692 1 + HeckeWeil.Money.scale 1250
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q326 + q324)
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q336
                                                           have q339 := HeckeWeil.Money.payLeaf 625 625 (Real.log (Real.exp
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                           have q340 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 625 q62) _ q339
                                                           have q341 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 625 q61) _ q340
                                                           have q342 := HeckeWeil.Money.payRight _ _ _ q330 _ (HeckeWeil.Money.payRight _ _ _ q322 _ q341)
                                                           have q344 := HeckeWeil.Money.payLeaf 0 625 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                           have q345 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 625 q60) _ q344
                                                           have q346 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 625 q61 + (HeckeWeil.Money.scale 0 q62 + HeckeWeil.Money.scale 1250 (Real.log (Real.exp
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))) _ q345
                                                           have q347 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1250 (Real.log (Real.exp
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ (HeckeWeil.Money.payLeaf 0 625 q62)
                                                           have q348 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 625 q61) _ q347
                                                           have q349 := HeckeWeil.Money.payRight _ _ _ q330 _ (HeckeWeil.Money.payRight _ _ _ q322 _ q348)
                                                           have q350 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q330 _ q346) q349
                                                           let q351 := HeckeWeil.Money.scale 625 q60 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                           have q352 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q62 + HeckeWeil.Money.scale 1250 (Real.log (Real.exp
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ (HeckeWeil.Money.payLeaf 625 625 q61)
                                                           have q353 := HeckeWeil.Money.payRight _ _ _ q330 _ (HeckeWeil.Money.payRight _ _ _ q351 _ q352)
                                                           let q355 := q351 + (HeckeWeil.Money.scale 1250 q61 + (HeckeWeil.Money.scale 0 q62 + HeckeWeil.Money.scale 1250 (Real.log (Real.exp
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))))
                                                           have q356 := HeckeWeil.Money.payLeaf 0 43318750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048045692 1
                                                           have q357 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 625
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q356
                                                           have q358 := HeckeWeil.Money.payLeft _ _ _ q355 _ (HeckeWeil.Money.payLeft _ _ _ q326 _ q357)
                                                           let q359 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 625
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q326 + q355
                                                           have q360 := HeckeWeil.Money.payScale 6250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006932 6931 q359 (q330 + q355) 1 q358
                                                           have q361 := HeckeWeil.Money.payLeaf 62500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000069320000 62500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000069320000
                                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                           have q362 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 625
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _
                                                             (HeckeWeil.Money.payLeft _ _ _ q325 _ q361)
                                                           let q363 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 625
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000138640000
                                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q325) + q355
                                                           have q364 := HeckeWeil.Money.payScale 6250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006932 10000 q359 q363 (Real.log
                                                             (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q355 _ q362)
                                                           have q367 := HeckeWeil.Money.payLeaf 62500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000069330000 62500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000069310000
                                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                           have q368 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 625
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _
                                                             (HeckeWeil.Money.payLeft _ _ _ q325 _ q367)
                                                           let q369 := HeckeWeil.Money.scale 62500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000069330000 (Real.log
                                                             (HeckeWeil.Money.NormLemma.qp 1 0)) + q325
                                                           let q370 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 625
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q369 + q355
                                                           have q371 := HeckeWeil.Money.payScale 6250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006931 10000 q370 q363 (Real.log
                                                             (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q355 _ q368)
                                                           have q372 := HeckeWeil.Money.payLeaf 0 43325000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048045692 1
                                                           have q373 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 625
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q372
                                                           have q374 := HeckeWeil.Money.payLeft _ _ _ q355 _ (HeckeWeil.Money.payLeft _ _ _ q369 _ q373)
                                                           let q375 := HeckeWeil.Money.scale 43325000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048045692 1 + HeckeWeil.Money.scale 625
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q369
                                                           have q376 := HeckeWeil.Money.payScale 6250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006931 6932 q370 (q375 + q355) 1 q374
                                                           have q377 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q62) _ q339
                                                           have q378 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1250 q61) _ q377
                                                           have q379 := HeckeWeil.Money.payRight _ _ _ q375 _ (HeckeWeil.Money.payRight _ _ _ q351 _ q378)
                                                           have q380 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 625 (Real.log (Real.exp
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ (HeckeWeil.Money.payLeaf 0 625 q62)
                                                           have q381 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1250 q61) _ q380
                                                           have q382 := HeckeWeil.Money.payRight _ _ _ q375 _ (HeckeWeil.Money.payRight _ _ _ q351 _ q381)
                                                           have q384 := HeckeWeil.Money.payRight _ _ _ q375 _ (@HeckeWeil.Money.payLeft 625 q351 _ q323 q60 (@HeckeWeil.Money.payLeft 625 _ _ _ q60 (@HeckeWeil.Money.payLeaf 625 625 q60)))
                                                           let q386 := q351 + q323
                                                           have q387 := HeckeWeil.Money.payLeaf 62500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000069326250 3750 (Real.log
                                                             (HeckeWeil.Money.NormLemma.qp 1 0))
                                                           have q388 := HeckeWeil.Money.payRight _ _ _
                                                             (HeckeWeil.Money.scale 43325000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048045692 1 + HeckeWeil.Money.scale 625
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _
                                                             (HeckeWeil.Money.payLeft _ _ _ q325 _ q387)
                                                           let q389 := HeckeWeil.Money.scale 43325000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048045692 1 + HeckeWeil.Money.scale 625
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 62500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000069326250
                                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q325) + q386
                                                           have q390 := HeckeWeil.Money.payScale 625 6 q389 (q375 + q386) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q386 _ q388)
                                                           have q391 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 62500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000069326250
                                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 625 625 (Real.log q57))
                                                           have q392 := HeckeWeil.Money.payRight _ _ _
                                                             (HeckeWeil.Money.scale 43325000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048045692 1 + HeckeWeil.Money.scale 625
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q391
                                                           have q394 := HeckeWeil.Money.payLeaf 62500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000069320000 6250 (Real.log
                                                             (HeckeWeil.Money.NormLemma.qp 1 0))
                                                           have q395 := HeckeWeil.Money.payRight _ _ _
                                                             (HeckeWeil.Money.scale 43325000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048045692 1 + HeckeWeil.Money.scale 625
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _
                                                             (HeckeWeil.Money.payLeft _ _ _ q325 _ q394)
                                                           have q396 := HeckeWeil.Money.payScale 625 10 (q332 + q386) q389 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q386 _ q395)
                                                           have q397 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q396 (HeckeWeil.Money.payLeft _ _ _ q386 _ q392)
                                                           have q398 := HeckeWeil.Money.payRight _ _ _ q332 _ (HeckeWeil.Money.payLeft _ _ _ q323 _ q345)
                                                           have q403 := fun (q313 : HeckeWeil.Money.scale 6 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q60 < Real.log q57) (q314 : q61 ≤ q60) (q315 : q61 = Real.log (Real.log
                                                             (HeckeWeil.Money.NormLemma.qp 1 0)) + q62) (q316 : Real.log (Real.exp
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q62) (q317 : HeckeWeil.Money.scale 10000
                                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q318 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log
                                                             (HeckeWeil.Money.NormLemma.qp 1 0))) (q319 : Real.log (Real.exp
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                             (q320 : HeckeWeil.Money.scale 1
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1) =>
                                                             have q338 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q333 q337 (@HeckeWeil.Money.flipEq _ _ q320) :); have q343 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q336 q342
                                                             (@HeckeWeil.Money.flipEq _ _ q319) :); have q354 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q350 q353 (@HeckeWeil.Money.flipEq q61 _ q315) :);
                                                             have q365 := (HeckeWeil.Money.stepLT _ _ _ q354 (HeckeWeil.Money.payLt _ _ _ _ _ _ q360 q364 q318) :); have q366 := (HeckeWeil.Money.stepLT _ _ _
                                                             (HeckeWeil.Money.stepLL _ _ _ q338 q343) q365 :); have q383 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q371 q376 q317)
                                                             (HeckeWeil.Money.payLe _ _ _ _ _ _ q379 q382 q316) :); have q385 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 625 _ _ q375 q61
                                                             (@HeckeWeil.Money.payRight 625 q323 _ q351 q61 (@HeckeWeil.Money.payLeft 625 _ _ _ q61 (HeckeWeil.Money.payLeaf 625 625 q61)))) q384 q314 :);
                                                             have q393 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q390 q384) (HeckeWeil.Money.payLeft _ _ _ q386 _ q392) q313 :); have q402 := (fun
                                                             (q321 : q63 ≤ Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) => have q399 := (HeckeWeil.Money.stepTL _ _ _ q393 (HeckeWeil.Money.payLe _ _ _ _ _ _ q397 q398 q321) :);
                                                             have q400 := (HeckeWeil.Money.stepTT _ _ _ q383 (HeckeWeil.Money.stepLT _ _ _ q385 q399) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q366 q400) :) :);
                                                             (HeckeWeil.Money.refuteLe _ _ q402 :)
                                                           have q404 := HeckeWeil.Money.stepTL _ _ _ q39 (HeckeWeil.Money.flipEq _ _ q42)
                                                           have q405 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q2 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (X u) 100)
                                                             (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ q2 q2 _ _ (HeckeWeil.Money.NormLemma.rr q2) (@HeckeWeil.Money.NormLemma.qp_nat 99))
                                                             (@HeckeWeil.Money.NormLemma.rpnat q2 99))
                                                           have q406 := HeckeWeil.Money.Translate.r_le _ _ _ _ q405 (HeckeWeil.Money.NormLemma.rr (P u))
                                                           have q407 := HeckeWeil.Money.Translate.yes _ _ q406 (@And.left _ _ (@P_bounds u))
                                                           have q408 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 100 q404) q407
                                                           have q409 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q66) (HeckeWeil.Money.DB.evenPos _ 14000 q408)
                                                           have q410 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 19)
                                                           have q411 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 19
                                                           have q412 := HeckeWeil.Money.NormLemma.qp_pow 9 0 20 99999999999999999999 0 rfl
                                                           have q413 := HeckeWeil.Money.NormLemma.tr _ _ _ q410 (HeckeWeil.Money.NormLemma.tr _ _ _ q411 q412)
                                                           have q414 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 20) q413
                                                           have q415 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q414
                                                           have q416 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)
                                                           have q417 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 20) (HeckeWeil.Money.NormLemma.tr _ _ _ q415 q416)
                                                           have q418 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 63) q417
                                                           have q419 := HeckeWeil.Money.NormLemma.qp_mul 63 0 99999999999999999999 0 6399999999999999999999 0 rfl
                                                           have q420 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q418 q419) (HeckeWeil.Money.NormLemma.rr ((Nat.cast N)⁻¹))
                                                           have q421 := HeckeWeil.Money.NormLemma.tr _ (64 * OfScientific.ofScientific 1 false 20 * (Nat.cast N)⁻¹) _ (HeckeWeil.Money.Translate.rdiv r0 (Nat.cast N)) q420
                                                           have q422 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) q421
                                                           have q423 := HeckeWeil.Money.NormLemma.tr _ _ _ q422 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass' _ _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                                             (@HeckeWeil.Money.NormLemma.qp_mul 1 0 6399999999999999999999 0 12799999999999999999999 0 rfl) (HeckeWeil.Money.NormLemma.rr ((Nat.cast N)⁻¹))))
                                                           have q424 := HeckeWeil.Money.Translate.rdiv 1 (P u ^ (7 * A) :)
                                                           have q425 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 6) (HeckeWeil.Money.NormLemma.qp_nat 1999)
                                                           have q426 := HeckeWeil.Money.NormLemma.qp_mul 6 0 1999 0 13999 0 rfl
                                                           have q427 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 7 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 7 A) (HeckeWeil.Money.NormLemma.tr _ _ _ q425 q426)
                                                           have q428 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (P u)) q427
                                                           have q429 := HeckeWeil.Money.NormLemma.tr _ _ _ q428 (HeckeWeil.Money.NormLemma.rpnat (P u) 13999)
                                                           have q430 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (P u) (7 * A)) q429
                                                           have q431 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q430)
                                                           have q432 := HeckeWeil.Money.NormLemma.tr _ _ _ q431 (HeckeWeil.Money.NormLemma.ti1' (q66⁻¹))
                                                           have q433 := HeckeWeil.Money.Translate.r_le (skid N) _ _ _ q423 (HeckeWeil.Money.NormLemma.tr _ _ _ q424 q432)
                                                           have q435 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 99) (HeckeWeil.Money.NormLemma.qp_nat 1999)
                                                           have q436 := HeckeWeil.Money.NormLemma.qp_mul 99 0 1999 0 199999 0 rfl
                                                           have q437 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 100 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 100 A) (HeckeWeil.Money.NormLemma.tr _ _ _ q435 q436)
                                                           have q438 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (P u)) q437
                                                           have q439 := HeckeWeil.Money.NormLemma.tr _ _ _ q438 (HeckeWeil.Money.NormLemma.rpnat (P u) 199999)
                                                           have q440 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (P u) (100 * A)) q439
                                                           have q441 := HeckeWeil.Money.Translate.r_le _ _ _ _ q440 (HeckeWeil.Money.NormLemma.rr (Nat.cast N))
                                                           have q442 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.DB.evenPos _ 200000 q408) (HeckeWeil.Money.Translate.yes _ _ q441 fine)
                                                           have q443 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.DB.evenPos _ 100 q404) q407
                                                           have q444 := HeckeWeil.Money.DB.logPosLe _ _ q404 (HeckeWeil.Money.weakenEq _ _ q42)
                                                           have q446 := HeckeWeil.Money.LogConst.powBound 24 1 4096 19022 rfl
                                                           have q447 := HeckeWeil.Money.LogConst.splitLog 134217727 1 27 0 rfl
                                                           have q448 := HeckeWeil.Money.LogConst.splitLog 12799999999999999999999 24 10 134217727 rfl
                                                           have q449 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
                                                           have q452 := fun (q1 : (¬skid N ≤ 1 / P u ^ (7 * A) :)) => have q434 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q433 q1) :);
                                                             have q445 := (HeckeWeil.Money.DB.mulLogP _ _ (@HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.DB.Same.nn q66 _ (HeckeWeil.Money.DB.invSame q66)
                                                             (@HeckeWeil.Money.DB.evenNN _ 7000)) q434) :); have q450 := (HeckeWeil.Money.protectCut _ q232 (HeckeWeil.Money.protectCut _ q257) (HeckeWeil.Money.protectCut _ q288)
                                                             (HeckeWeil.Money.protectCut _ q312) (HeckeWeil.Money.protectCut _ q403) q44 (HeckeWeil.Money.DB.logPosLt _ _ q409 q434) q442 q443 q444 q445
                                                             (HeckeWeil.Money.DB.rpLog _ _ _ q37 q38) (@HeckeWeil.Money.DB.logPosLe _ q19
                                                             (@Real.exp_pos _) q21) q22 q446 q447 q448 HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one (@Real.log_exp _) q449 (HeckeWeil.Money.DB.mulScale 99 0 q3)
                                                             (HeckeWeil.Money.DB.powLog q2 100) (HeckeWeil.Money.DB.powLog (P u) 200000) (Real.log_inv (Nat.cast N)) (Real.log_inv q66) (HeckeWeil.Money.DB.powLog (P u) 14000) :);
                                                             (HeckeWeil.Money.badPair _ _ q45 (HeckeWeil.Money.protectCut _ q51 q450) :)
                                                           exact Classical.byContradiction q452))

/-- Path estimate on tape: one-way gap for the prepared flag plus
floor correction (max with the floor) plus probe offset. -/
lemma path (h : CloseV W J l swt R R') :
    gap (unwarp (t.act R) p.padOffset) (unwarp (t.act R') p.padOffset) ≤
      1 / u.P ^ (2*A) := by
  obtain ⟨X,rfl,rfl,a,b⟩ := h.via
  let g (i) := unwarp (t.act (X i)) p.padOffset
  have k i (hi : i ≤ 2*u.dim*(u.cap+1)) : gap (g 0) (g i) ≤ i * (1 / u.P ^ (7*A)) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      exact (gap_triangle ..).trans (add_le_add (ih (by omega))
        (p.step fine (a _).1 (a _).1 (a _).2 (b _ (by omega))))
  exact (k _ le_rfl).trans (by (set_option backward.isDefEq.respectTransparency false in
                                let q2 := Real.log (P u)
                                let q3 := HeckeWeil.Money.scale 4717674734991890857456225557434034483625983999999982670000000000000000000000000000000000000000000000000000004717674734991890857456225557434034483625984000 1 + HeckeWeil.Money.scale 24262000 q2
                                let q4 := q3 + (HeckeWeil.Money.scale 471767473499189085745622555743403448362598399999998267
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999999975000000000000000000000000000000000000000000000000000000035111695748370114414004845493239571130875904000
                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999999974999999999999999999999999999999999999999999999999999999431249329669408084659607974141683157226749948534
                                  (Real.log 1)))
                                let q5 : ℝ := Nat.cast u.dim
                                let q6 : ℝ := Nat.cast (ParamV.cap u)
                                let q7 := q6 + 1
                                let q8 := q7 * q5
                                let q9 := Real.log q8
                                let q10 := HeckeWeil.Money.scale 1733 q9
                                let q11 := q10 + HeckeWeil.Money.scale 1733 (Real.log q7)
                                let q12 := HeckeWeil.Money.scale 1733 (Real.log q5) + q11
                                let q13 := P u ^ 4000
                                let q14 := Real.log q13⁻¹
                                let q15 := P u ^ 14000
                                let q16 := Real.log q15
                                let q17 := HeckeWeil.Money.scale 1733 q14 + HeckeWeil.Money.scale 1733 q16
                                have q18 := HeckeWeil.Money.payLeft _ _ _ q17 _ (HeckeWeil.Money.payLeaf 0 1733 (Real.log q13))
                                have q19 := HeckeWeil.Money.payRight _ _ _ q4 _ (HeckeWeil.Money.payRight _ _ _ q12 _ q18)
                                let q20 := Real.log q15⁻¹
                                let q21 := q15⁻¹ * q8
                                let q22 := Real.log q21
                                let q23 := HeckeWeil.Money.scale 1733 q22
                                let q24 := HeckeWeil.Money.scale 1733 q20 + q23
                                let q25 := HeckeWeil.Money.NormLemma.qp 1 0 * q21
                                let q26 := Real.log q25
                                let q27 := HeckeWeil.Money.scale 1733 q26
                                let q28 := P u ^ 2000
                                let q29 := Real.log q28
                                let q30 := HeckeWeil.Money.scale 4717674734991890857456225557434034483625984000 (Real.log q2)
                                let q31 := q24 + (q27 + (HeckeWeil.Money.scale 1733 q29 + q30))
                                let q32 : ℝ := Nat.cast (Param.r u.base)
                                let q33 := Real.log q32
                                let q34 := HeckeWeil.Money.scale 4717674734991890857456225557434034483625984000 (Real.log q33)
                                let q35 : ℝ := Nat.cast u.base.t
                                let q36 := q35 ^ HeckeWeil.Money.NormLemma.qp 0 99999999
                                let q37 := Real.log q36
                                let q38 := Real.log q35
                                let q39 := HeckeWeil.Money.scale 4717674734991890857456225557434034483625984000 q38
                                let q40 := q34 + (HeckeWeil.Money.scale 471767473499189085745622555743403448362598400000000000 q37 + q39)
                                let q41 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q35
                                let q42 := Real.log q41
                                let q43 := HeckeWeil.Money.scale 4717674734991890857456225557434034483625984000 q42
                                let q44 := HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999999974999999999999999999999999999999999999999999999999999999431249329669408084659607974141683157226749948534 (Real.log (Real.log
                                  (HeckeWeil.Money.NormLemma.qp 1 0))) + q43
                                let q45 := HeckeWeil.Money.scale 471767473499189085745622555743403448362598399999998267 (Real.log (Real.exp
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + q44
                                let q46 := q40 + q45
                                let q47 := q31 + q46
                                let q48 := q12 + (HeckeWeil.Money.scale 0 (Real.log q13) + q17)
                                have q49 := HeckeWeil.Money.payRight _ _ _
                                  (HeckeWeil.Money.scale 4717674734991890857456225557434034483625983999999982670000000000000000000000000000000000000000000000000000004717674734991890857456225557434034483625984000 1) _
                                  (HeckeWeil.Money.payLeaf 24262000 6932000 q2)
                                have q50 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 471767473499189085745622555743403448362598399999998267
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999999975000000000000000000000000000000000000000000000000000000035111695748370114414004845493239571130875904000
                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999999974999999999999999999999999999999999999999999999999999999431249329669408084659607974141683157226749948534
                                  (Real.log 1))) _ q49
                                have q51 := HeckeWeil.Money.payLeft _ _ _ q47 _ (HeckeWeil.Money.payLeft _ _ _ q48 _ q50)
                                let q52 := HeckeWeil.Money.scale 4717674734991890857456225557434034483625983999999982670000000000000000000000000000000000000000000000000000004717674734991890857456225557434034483625984000 1 + HeckeWeil.Money.scale 31194000 q2 + (HeckeWeil.Money.scale 471767473499189085745622555743403448362598399999998267
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999999975000000000000000000000000000000000000000000000000000000035111695748370114414004845493239571130875904000
                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999999974999999999999999999999999999999999999999999999999999999431249329669408084659607974141683157226749948534
                                  (Real.log 1)))
                                have q53 := HeckeWeil.Money.payScale 1733 4000 (q4 + q48 + q47) (q52 + q48 + q47) q2 q51
                                have q54 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog (P u) 4000)
                                have q55 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q47 _ q19) q53 q54
                                let q56 := HeckeWeil.Money.scale 1733 (Real.log q13)
                                have q57 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1733 q16) _ (HeckeWeil.Money.payLeaf 1733 1733 q14)
                                have q58 := HeckeWeil.Money.payRight _ _ _ q12 _ (HeckeWeil.Money.payRight _ _ _ q56 _ q57)
                                have q59 := HeckeWeil.Money.payLeft _ _ _ q47 _ (HeckeWeil.Money.payRight _ _ _ q52 _ q58)
                                have q60 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payNeg 1733 _ _ _ (@HeckeWeil.Money.payLeft 1733 _ _ q47 _ (@HeckeWeil.Money.payRight 1733 q48 _ q52 _
                                  (HeckeWeil.Money.payRight _ _ _ q12 _ q18)))) q59 (HeckeWeil.Money.flipEq _ _ (Real.log_inv q13))
                                let q61 := q56 + (HeckeWeil.Money.scale 3466 q14 + HeckeWeil.Money.scale 1733 q16)
                                let q62 := q12 + q61
                                have q63 := HeckeWeil.Money.payRight _ _ _
                                  (HeckeWeil.Money.scale 4717674734991890857456225557434034483625983999999982670000000000000000000000000000000000000000000000000000004717674734991890857456225557434034483625984000 1) _
                                  (HeckeWeil.Money.payLeaf 6932000 24262000 q2)
                                have q64 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 471767473499189085745622555743403448362598399999998267
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999999975000000000000000000000000000000000000000000000000000000035111695748370114414004845493239571130875904000
                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999999974999999999999999999999999999999999999999999999999999999431249329669408084659607974141683157226749948534
                                  (Real.log 1))) _ q63
                                have q65 := HeckeWeil.Money.payLeft _ _ _ q47 _ (HeckeWeil.Money.payLeft _ _ _ q62 _ q64)
                                let q66 := HeckeWeil.Money.scale 4717674734991890857456225557434034483625983999999982670000000000000000000000000000000000000000000000000000004717674734991890857456225557434034483625984000 1 + HeckeWeil.Money.scale 6932000 q2 + (HeckeWeil.Money.scale 471767473499189085745622555743403448362598399999998267
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999999975000000000000000000000000000000000000000000000000000000035111695748370114414004845493239571130875904000
                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999999974999999999999999999999999999999999999999999999999999999431249329669408084659607974141683157226749948534
                                  (Real.log 1)))
                                let q67 := q66 + q62
                                have q68 := HeckeWeil.Money.payScale 1733 14000 (q67 + q47) (q52 + q62 + q47) q2 q65
                                have q69 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3466 q14) _ (HeckeWeil.Money.payLeaf 1733 1733 q16)
                                have q70 := HeckeWeil.Money.payRight _ _ _ q12 _ (HeckeWeil.Money.payRight _ _ _ q56 _ q69)
                                have q71 := HeckeWeil.Money.payLeft _ _ _ q47 _ (HeckeWeil.Money.payRight _ _ _ q66 _ q70)
                                have q72 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog (P u) 14000)
                                have q73 := HeckeWeil.Money.payLeft _ _ _ (q27 + (HeckeWeil.Money.scale 1733 q29 + q30)) _ (@HeckeWeil.Money.payLeft 1733 _ _ q23 q20 (@HeckeWeil.Money.payLeaf 0 1733 q20))
                                have q74 := HeckeWeil.Money.payRight _ _ _ (q66 + (q12 + (q56 + (HeckeWeil.Money.scale 3466 q14 + HeckeWeil.Money.scale 3466 q16)))) _ (HeckeWeil.Money.payLeft _ _ _ q46 _ q73)
                                have q75 := HeckeWeil.Money.payLe _ _ _ _ _ _ q74 (@HeckeWeil.Money.payNeg 1733 _ _ q16 (@HeckeWeil.Money.payLeft 1733 q67 _ _ q16 (HeckeWeil.Money.payRight _ _ _ q66 _ q70))) (HeckeWeil.Money.weakenEq _ _
                                  (Real.log_inv q15))
                                let q76 := HeckeWeil.Money.scale 0 q20 + q23
                                have q77 := HeckeWeil.Money.payRight _ _ _ q76 _ (@HeckeWeil.Money.payRight 1733 _ _ q27 q29 (@HeckeWeil.Money.payLeft 1733 _ _ q30 q29 (@HeckeWeil.Money.payLeaf 0 1733 q29)))
                                have q78 := HeckeWeil.Money.payRight _ _ _ q67 _ (HeckeWeil.Money.payLeft _ _ _ q46 _ q77)
                                have q79 := HeckeWeil.Money.payRight _ _ _
                                  (HeckeWeil.Money.scale 4717674734991890857456225557434034483625983999999982670000000000000000000000000000000000000000000000000000004717674734991890857456225557434034483625984000 1) _
                                  (HeckeWeil.Money.payLeaf 6932000 3466000 q2)
                                have q80 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 471767473499189085745622555743403448362598399999998267
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999999975000000000000000000000000000000000000000000000000000000035111695748370114414004845493239571130875904000
                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999999974999999999999999999999999999999999999999999999999999999431249329669408084659607974141683157226749948534
                                  (Real.log 1))) _ q79
                                let q81 := HeckeWeil.Money.scale 0 q29 + q30
                                let q82 := q27 + q81
                                let q83 := q76 + q82
                                let q84 := q83 + q46
                                have q85 := HeckeWeil.Money.payLeft _ _ _ q84 _ (HeckeWeil.Money.payLeft _ _ _ q62 _ q80)
                                let q86 := HeckeWeil.Money.scale 10398000 q2
                                let q87 := HeckeWeil.Money.scale 4717674734991890857456225557434034483625983999999982670000000000000000000000000000000000000000000000000000004717674734991890857456225557434034483625984000 1 + q86
                                let q88 := q87 + (HeckeWeil.Money.scale 471767473499189085745622555743403448362598399999998267
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999999975000000000000000000000000000000000000000000000000000000035111695748370114414004845493239571130875904000
                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999999974999999999999999999999999999999999999999999999999999999431249329669408084659607974141683157226749948534
                                  (Real.log 1))) + q62 + q84
                                have q89 := HeckeWeil.Money.payScale 1733 2000 (q67 + q84) q88 q2 q85
                                have q90 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog (P u) 2000)
                                have q91 := HeckeWeil.Money.stepLL _ _ _ q75 (HeckeWeil.Money.payLe _ _ _ _ _ _ q78 q89 q90)
                                have q92 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q68 q71 q72) q91
                                have q93 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q55 q60) q92
                                have q94 := HeckeWeil.Money.payLeaf 4717674734991890857456225557434034483625984000 4717674734991890857456225557434034483625983999999982670000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                                have q95 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 471767473499189085745622555743403448362598399999998267
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999999975000000000000000000000000000000000000000000000000000000035111695748370114414004845493239571130875904000
                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999999974999999999999999999999999999999999999999999999999999999431249329669408084659607974141683157226749948534
                                  (Real.log 1))) _ (HeckeWeil.Money.payLeft _ _ _ q86 _ q94)
                                have q96 := HeckeWeil.Money.payLeft _ _ _ q84 _ (HeckeWeil.Money.payLeft _ _ _ q62 _ q95)
                                let q97 := HeckeWeil.Money.scale 4717674734991890857456225557434034483625984000 1 + q86
                                let q98 := q97 + (HeckeWeil.Money.scale 471767473499189085745622555743403448362598399999998267
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999999975000000000000000000000000000000000000000000000000000000035111695748370114414004845493239571130875904000
                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999999974999999999999999999999999999999999999999999999999999999431249329669408084659607974141683157226749948534
                                  (Real.log 1))) + q62
                                let q99 := q98 + q84
                                have q100 := HeckeWeil.Money.payScale 471767473499189085745622555743403448362598399999998267 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q99 q88 1 q96
                                have q101 := HeckeWeil.Money.payLeaf 471767473499189085745622555743403448362598399999998267 471767473499189085745622555743403448362598399999998267
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                have q102 := HeckeWeil.Money.payLeft _ _ _
                                  (HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999999975000000000000000000000000000000000000000000000000000000035111695748370114414004845493239571130875904000 (Real.log
                                  (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999999974999999999999999999999999999999999999999999999999999999431249329669408084659607974141683157226749948534
                                  (Real.log 1)) _ q101
                                have q103 := HeckeWeil.Money.payLeft _ _ _ q62 _ (HeckeWeil.Money.payRight _ _ _ q97 _ q102)
                                have q104 := HeckeWeil.Money.payScale 471767473499189085745622555743403448362598399999998267 1 q99 (q97 + (HeckeWeil.Money.scale 943534946998378171491245111486806896725196799999996534
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999999975000000000000000000000000000000000000000000000000000000035111695748370114414004845493239571130875904000
                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999999974999999999999999999999999999999999999999999999999999999431249329669408084659607974141683157226749948534
                                  (Real.log 1))) + q62 + q84) (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ q84 _ q103)
                                have q105 := HeckeWeil.Money.payLe _ _ _ _ _ _ q100 q104 (@HeckeWeil.Money.flipEq _ _
                                  (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
                                have q106 := HeckeWeil.Money.payRight _ _ _ q83 _ (@HeckeWeil.Money.payRight 471767473499189085745622555743403448362598399999998267 q45 _ q40 _
                                  (@HeckeWeil.Money.payLeft 471767473499189085745622555743403448362598399999998267 _ _ q44 _
                                  (@HeckeWeil.Money.payLeaf 471767473499189085745622555743403448362598399999998267 471767473499189085745622555743403448362598399999998267 _)))
                                have q107 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q84 _ q103) (HeckeWeil.Money.payRight _ _ _ q98 _ q106) (@HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
                                have q108 := HeckeWeil.Money.payLeaf 6805647338418769269267492148635364229119999999999974999999999999999999999999999999999999999999999999999999431249329669408084659607974141683157226749948534 4717674734991890857456225557434034483625984000
                                  (Real.log 1)
                                have q109 := HeckeWeil.Money.payRight _ _ _
                                  (HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999999975000000000000000000000000000000000000000000000000000000035111695748370114414004845493239571130875904000 (Real.log
                                  (HeckeWeil.Money.NormLemma.qp 1 0))) _ q108
                                have q110 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 471767473499189085745622555743403448362598399999998267
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q109
                                have q111 := HeckeWeil.Money.payLeft _ _ _ q62 _ (HeckeWeil.Money.payRight _ _ _ q97 _ q110)
                                let q112 := HeckeWeil.Money.scale 943534946998378171491245111486806896725196799999996534 (Real.log (Real.exp
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + q44
                                let q113 := q83 + (q40 + q112)
                                have q114 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 4717674734991890857456225557434034483625984000 _) (HeckeWeil.Money.payLeft _ _ _ q113 _ q111) (HeckeWeil.Money.flipEq _ _ Real.log_one)
                                have q115 := HeckeWeil.Money.stepLL _ _ _ q105 (HeckeWeil.Money.stepLL _ _ _ q107 q114)
                                have q116 := HeckeWeil.Money.payLeft _ _ _ q112 _ (@HeckeWeil.Money.payRight 471767473499189085745622555743403448362598400000000000 _ _ q34 q37
                                  (@HeckeWeil.Money.payLeft 471767473499189085745622555743403448362598400000000000 _ _ q39 q37 (@HeckeWeil.Money.payLeaf 0 471767473499189085745622555743403448362598400000000000 q37)))
                                let q117 := q97 + (HeckeWeil.Money.scale 471767473499189085745622555743403448362598399999998267
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999999975000000000000000000000000000000000000000000000000000000035111695748370114414004845493239571130875904000
                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999999974999999999999999999999999999999999999999999999999999999435967004404399975517064199699117191710375932534
                                  (Real.log 1))) + q62
                                have q118 := HeckeWeil.Money.payRight _ _ _ q117 _ (HeckeWeil.Money.payRight _ _ _ q83 _ q116)
                                let q119 := HeckeWeil.Money.scale 0 q37
                                let q120 := q34 + (q119 + q39)
                                let q121 := q117 + (q83 + (q120 + q112))
                                have q122 := HeckeWeil.Money.payScale 4717674734991890857456225557434034483625984000 100000000 q121 (q117 + q113) q37 q118
                                have q123 := HeckeWeil.Money.payLeft _ _ _ q112 _ (@HeckeWeil.Money.payRight 4717674734991890857456225557434034483625984000 _ _ q34 q38
                                  (@HeckeWeil.Money.payRight 4717674734991890857456225557434034483625984000 q39 _ q119 q38
                                  (@HeckeWeil.Money.payLeaf 4717674734991890857456225557434034483625984000 4717674734991890857456225557434034483625984000 q38)))
                                have q124 := HeckeWeil.Money.payRight _ _ _ q117 _ (HeckeWeil.Money.payRight _ _ _ q83 _ q123)
                                let q125 := q34 + (q119 + HeckeWeil.Money.scale 9435349469983781714912451114868068967251968000 q38) + q112
                                have q126 := HeckeWeil.Money.payScale 4717674734991890857456225557434034483625984000 1 q121 (q117 + (q83 + q125)) q38 q124
                                have q127 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q35)
                                have q128 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.rpQ _ 0 99999999 q127)
                                have q129 := HeckeWeil.Money.payLeft _ _ _ q125 _ (@HeckeWeil.Money.payRight 1733 _ q82 q76 q26 (@HeckeWeil.Money.payLeft 1733 _ q27 q81 q26 (@HeckeWeil.Money.payLeaf 0 1733 q26)))
                                have q130 := HeckeWeil.Money.payLeaf 6805647338418769269267492148635364229119999999999975000000000000000000000000000000000000000000000000000000035111695748370114414004845493239571130875904000 1733 (Real.log
                                  (HeckeWeil.Money.NormLemma.qp 1 0))
                                have q131 := HeckeWeil.Money.payLeft _ _ _
                                  (HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999999974999999999999999999999999999999999999999999999999999999435967004404399975517064199699117191710375932534 (Real.log 1)) _ q130
                                have q132 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 471767473499189085745622555743403448362598399999998267
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q131
                                have q133 := HeckeWeil.Money.payLeft _ _ _ q62 _ (HeckeWeil.Money.payRight _ _ _ q97 _ q132)
                                let q134 := HeckeWeil.Money.scale 0 q26 + q81
                                have q135 := HeckeWeil.Money.payLeft _ _ _ (q76 + q134 + q125) _ q133
                                have q136 := HeckeWeil.Money.payLeft _ _ _ q125 _ (@HeckeWeil.Money.payLeft 1733 q76 _ q134 q22 (@HeckeWeil.Money.payRight 1733 q23 _ _ q22 (@HeckeWeil.Money.payLeaf 1733 1733 q22)))
                                let q137 := q97 + (HeckeWeil.Money.scale 471767473499189085745622555743403448362598399999998267
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999999975000000000000000000000000000000000000000000000000000000035111695748370114414004845493239571130875905733
                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999999974999999999999999999999999999999999999999999999999999999435967004404399975517064199699117191710375932534
                                  (Real.log 1)))
                                have q138 := HeckeWeil.Money.payRight _ _ _ (q137 + q62) _ q136
                                have q139 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q13) (HeckeWeil.Money.DB.evenNN (P u) 2000)
                                have q140 := HeckeWeil.Money.Translate.nmul (2 * u.dim) (ParamV.cap u + 1)
                                have q141 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q5)
                                have q142 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.nmul 2 u.dim) q141
                                have q143 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ 1 (HeckeWeil.Money.NormLemma.rr q6) (HeckeWeil.Money.NormLemma.qp_nat 0)
                                have q144 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.nadd (ParamV.cap u) 1) q143
                                have q145 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q142 q144
                                have q146 := HeckeWeil.Money.NormLemma.tr _ _ _ q145 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ q5 q7) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q8
                                  (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.ticomm q5 q7)))
                                have q147 := HeckeWeil.Money.Translate.rdiv 1 (P u ^ (7 * A) :)
                                have q148 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 6) (HeckeWeil.Money.NormLemma.qp_nat 1999)
                                have q149 := HeckeWeil.Money.NormLemma.qp_mul 6 0 1999 0 13999 0 rfl
                                have q150 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 7 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 7 A) (HeckeWeil.Money.NormLemma.tr _ _ _ q148 q149)
                                have q151 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (P u)) q150
                                have q152 := HeckeWeil.Money.NormLemma.tr _ _ _ q151 (HeckeWeil.Money.NormLemma.rpnat (P u) 13999)
                                have q153 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (P u) (7 * A)) q152
                                have q154 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q153)
                                have q155 := HeckeWeil.Money.NormLemma.tr _ _ _ q154 (HeckeWeil.Money.NormLemma.ti1' (q15⁻¹))
                                have q156 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q140 q146) (HeckeWeil.Money.NormLemma.tr _ _ _ q147 q155)
                                have q157 := HeckeWeil.Money.NormLemma.tr _ _ _ q156 (@HeckeWeil.Money.NormLemma.tr _ _ q25 (@HeckeWeil.Money.NormLemma.tiass _ q8 _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q21
                                  (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.ticomm q8 _)))
                                have q158 := HeckeWeil.Money.Translate.rdiv 1 (P u ^ (2 * A) :)
                                have q159 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.qp_nat 1999)
                                have q160 := HeckeWeil.Money.NormLemma.qp_mul 1 0 1999 0 3999 0 rfl
                                have q161 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 2 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 2 A) (HeckeWeil.Money.NormLemma.tr _ _ _ q159 q160)
                                have q162 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (P u)) q161
                                have q163 := HeckeWeil.Money.NormLemma.tr _ _ _ q162 (HeckeWeil.Money.NormLemma.rpnat (P u) 3999)
                                have q164 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (P u) (2 * A)) q163
                                have q165 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q164)
                                have q166 := HeckeWeil.Money.NormLemma.tr _ _ _ q165 (HeckeWeil.Money.NormLemma.ti1' (q13⁻¹))
                                have q167 := HeckeWeil.Money.Translate.r_le _ _ _ _ q157 (HeckeWeil.Money.NormLemma.tr _ _ _ q158 q166)
                                have q171 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1733 (Real.log q7)) _ (HeckeWeil.Money.payLeaf 0 1733 q9)
                                have q172 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1733 (Real.log q5)) _ q171
                                have q173 := HeckeWeil.Money.payRight _ _ _ q137 _ (HeckeWeil.Money.payLeft _ _ _ q61 _ q172)
                                let q174 := HeckeWeil.Money.scale 0 q20 + HeckeWeil.Money.scale 3466 q22 + q134 + q125
                                have q175 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q9) _ (HeckeWeil.Money.payLeaf 1733 1733 (Real.log q7))
                                have q176 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1733 (Real.log q5)) _ q175
                                have q177 := HeckeWeil.Money.payRight _ _ _ q137 _ (HeckeWeil.Money.payLeft _ _ _ q61 _ q176)
                                let q178 := HeckeWeil.Money.scale 3466 (Real.log q7)
                                have q179 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q9 + q178) _ (HeckeWeil.Money.payLeaf 1733 1733 (Real.log q5))
                                have q180 := HeckeWeil.Money.payRight _ _ _ q137 _ (HeckeWeil.Money.payLeft _ _ _ q61 _ q179)
                                have q181 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q174 _ q177) (HeckeWeil.Money.payLeft _ _ _ q174 _ q180)
                                have q182 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q6)
                                have q183 := HeckeWeil.Money.DB.addNP _ _ q182 HeckeWeil.Money.DB.onePos
                                have q184 := HeckeWeil.Money.Translate.n_le _ _ 1 _ (HeckeWeil.Money.NormLemma.qp_nat 0) (HeckeWeil.Money.NormLemma.rr q5)
                                have q185 := HeckeWeil.Money.Translate.yes _ _ q184 (And.left (dim_bounds u))
                                have q186 := HeckeWeil.Money.stepTL _ _ _ HeckeWeil.Money.DB.onePos q185
                                have q187 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q183 q186)
                                have q188 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q174 _ q173) q181 (HeckeWeil.Money.weakenEq _ _ q187)
                                have q191 := HeckeWeil.Money.payLeft _ _ _ q134 _ (@HeckeWeil.Money.payLeft 1733 _ _ q23 q20 (@HeckeWeil.Money.payLeaf 0 1733 q20))
                                let q192 := HeckeWeil.Money.scale 3466 (Real.log q5)
                                have q193 := HeckeWeil.Money.payRight _ _ _ (q137 + (q192 + (HeckeWeil.Money.scale 0 q9 + q178) + q61)) _ (HeckeWeil.Money.payLeft _ _ _ q125 _ q191)
                                have q194 := HeckeWeil.Money.payRight _ _ _ q137 _ (@HeckeWeil.Money.payLeft 1733 _ _ q61 q9 (@HeckeWeil.Money.payRight 1733 _ _ q192 q9 (@HeckeWeil.Money.payLeft 1733 _ q10 q178 q9
                                  (HeckeWeil.Money.payLeaf 0 1733 q9))))
                                let q195 := q24 + q134
                                have q196 := HeckeWeil.Money.payLeft _ _ _ (q195 + q125) _ q194
                                have q201 := fun (q197 : 0 < q25) => have q200 := (fun (q198 : q21 ≤ 0) => have q199 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 1 0 q21) q198 :);
                                  (HeckeWeil.Money.absurdLe _ _ q199 q197 :) :); (HeckeWeil.Money.refuteLe _ _ q200 :)
                                have q205 := HeckeWeil.Money.payLeaf 6805647338418769269267492148635364229119999999999974999999999999999999999999999999999999999999999999999999426531654934416193802151748584249122743123964534 4717674734991890857456225557434034483625984000
                                  (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                have q206 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 943534946998378171491245111486806896725196799999996534 (Real.log (Real.exp
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q43 _ q205)
                                have q207 := HeckeWeil.Money.payRight _ _ _ q195 _ (HeckeWeil.Money.payRight _ _ _ q120 _ q206)
                                let q208 := q192 + (q10 + q178)
                                let q209 := q208 + q61
                                let q210 := q137 + q209
                                have q211 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q210 _ q207) (@HeckeWeil.Money.payRight 4717674734991890857456225557434034483625984000 _ _ q210 q38
                                  (@HeckeWeil.Money.payRight 4717674734991890857456225557434034483625984000 _ q125 q195 q38 q123))
                                have q212 := HeckeWeil.Money.payLeaf 4717674734991890857456225557434034483625984000 4717674734991890857456225557434034483625984000 q42
                                have q213 := HeckeWeil.Money.payRight _ _ _
                                  (HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999999974999999999999999999999999999999999999999999999999999999426531654934416193802151748584249122743123964534 (Real.log (Real.log
                                  (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q212
                                have q214 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 943534946998378171491245111486806896725196799999996534 (Real.log (Real.exp
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q213
                                have q215 := HeckeWeil.Money.payRight _ _ _ q195 _ (HeckeWeil.Money.payRight _ _ _ q120 _ q214)
                                have q224 := fun (q216 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q217 : HeckeWeil.Money.scale 10000 (Real.log
                                  (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q219 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                                  (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q216 :);
                                  have q220 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _)))
                                  (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) q217 :); have q223 := (fun (q218 : Real.log
                                  (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q221 := (HeckeWeil.Money.stepTL _ _ _ q220 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
                                  (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q218) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q219 q221) :) :); (HeckeWeil.Money.refuteLe _ _ q223 :)
                                have q225 := HeckeWeil.Money.protectCut _ q224 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                have q226 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                have q227 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
                                  (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                  (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                have q228 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q227
                                have q229 := HeckeWeil.Money.NormLemma.tr _ _ _ q228 (@HeckeWeil.Money.NormLemma.ti1' _)
                                have q230 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q229
                                have q231 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q230) (HeckeWeil.Money.NormLemma.rr q35)
                                have q232 := HeckeWeil.Money.Translate.yes _ _ q231 (Param.t_big u.base)
                                have q233 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q232
                                have q234 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q225 q233)
                                have q235 := HeckeWeil.Money.payLe _ _ _ _ _ _ q211 (HeckeWeil.Money.payRight _ _ _ q210 _ q215) (HeckeWeil.Money.flipEq _ _ q234)
                                have q236 := HeckeWeil.Money.payLeaf 28306048409951345144737353344604206901755905733 6805647338418769269267492148635364229119999999999975000000000000000000000000000000000000000000000000000000006805647338418769269267492148635364229120000000
                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                have q237 := HeckeWeil.Money.payLeft _ _ _
                                  (HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999999974999999999999999999999999999999999999999999999999999999435967004404399975517064199699117191710375932534 (Real.log 1)) _ q236
                                have q238 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 471767473499189085745622555743403448362598399999998267
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q237
                                have q239 := HeckeWeil.Money.payLeft _ _ _ q209 _ (HeckeWeil.Money.payRight _ _ _ q97 _ q238)
                                let q240 := HeckeWeil.Money.scale 9435349469983781714912451114868068967251968000 q42
                                let q241 := q120 + (HeckeWeil.Money.scale 943534946998378171491245111486806896725196799999996534 (Real.log (Real.exp
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999999974999999999999999999999999999999999999999999999999999999426531654934416193802151748584249122743123964534
                                  (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q240))
                                let q242 := q195 + q241
                                let q243 := q97 + (HeckeWeil.Money.scale 471767473499189085745622555743403448362598399999998267
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 28306048409951345144737353344604206901755905733
                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999999974999999999999999999999999999999999999999999999999999999435967004404399975517064199699117191710375932534
                                  (Real.log 1))) + q209 + q242
                                have q244 := HeckeWeil.Money.payScale 680564733841876926926749214863536422911999999999997500000000000000000000000000000000000000000000000000000000680564733841876926926749214863536422912000 10000 q243
                                  (q210 + q242) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q242 _ q239)
                                have q245 := HeckeWeil.Money.payLeaf 4717674734991890857456225557434034483625984000 4717674734991890857456225557434034483625983999999982670000000000000000000000000000000000000000000000000000004717674734991890857456225557434034483625984000 1
                                have q246 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 471767473499189085745622555743403448362598399999998267
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 28306048409951345144737353344604206901755905733
                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999999974999999999999999999999999999999999999999999999999999999435967004404399975517064199699117191710375932534
                                  (Real.log 1))) _ (HeckeWeil.Money.payLeft _ _ _ q86 _ q245)
                                have q247 := HeckeWeil.Money.payLeft _ _ _ q242 _ (HeckeWeil.Money.payLeft _ _ _ q209 _ q246)
                                let q248 := HeckeWeil.Money.scale 4717674734991890857456225557434034483625983999999982670000000000000000000000000000000000000000000000000000009435349469983781714912451114868068967251968000 1 + q86
                                let q249 := q248 + (HeckeWeil.Money.scale 471767473499189085745622555743403448362598399999998267
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 28306048409951345144737353344604206901755905733
                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999999974999999999999999999999999999999999999999999999999999999435967004404399975517064199699117191710375932534
                                  (Real.log 1)))
                                have q250 := HeckeWeil.Money.payScale 680564733841876926926749214863536422911999999999997500000000000000000000000000000000000000000000000000000000680564733841876926926749214863536422912000 6932 q243
                                  (q249 + q209 + q242) 1 q247
                                have q251 := HeckeWeil.Money.payLt _ _ _ _ _ _ q244 q250 HeckeWeil.Money.LogConst.upper
                                have q253 := HeckeWeil.Money.payRight _ _ _ q24 _ (@HeckeWeil.Money.payLeft 1733 _ q27 q81 q26 (@HeckeWeil.Money.payLeaf 0 1733 q26))
                                let q254 := q56 + q17
                                let q255 := q208 + q254
                                let q256 := q249 + q255
                                have q257 := HeckeWeil.Money.payRight _ _ _ q256 _ (HeckeWeil.Money.payLeft _ _ _ q241 _ q253)
                                have q258 := HeckeWeil.Money.DB.rpPos _ q35 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                have q259 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _)
                                  (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q35 q35 (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q35)))
                                have q260 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q32) q259
                                have q261 := HeckeWeil.Money.Translate.yes _ _ q260 (Param.r_eq u.base)
                                have q262 := HeckeWeil.Money.stepTL _ _ _ q258 (HeckeWeil.Money.flipEq _ _ q261)
                                have q263 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q32 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100) (@HeckeWeil.Money.NormLemma.tr _ _ _
                                  (@HeckeWeil.Money.NormLemma.co₂ _ q32 q32 _ _ (HeckeWeil.Money.NormLemma.rr q32) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat q32 99))
                                have q264 := HeckeWeil.Money.Translate.r_le _ _ _ _ q263 (HeckeWeil.Money.NormLemma.rr (P u))
                                have q265 := HeckeWeil.Money.Translate.yes _ _ q264 (@And.left _ _ (@P_bounds u))
                                have q266 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 100 q262) q265
                                have q267 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q13) (HeckeWeil.Money.DB.evenPos _ 4000 q266)
                                have q269 := HeckeWeil.Money.payLeaf 0 6805647338418769269267492148635364229119999999999974999999999999999999999999999999999999999999999999999999426531654934416193802151748584249122743123964534 (Real.log
                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                have q270 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 943534946998378171491245111486806896725196799999996534 (Real.log (Real.exp
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q240 _ q269)
                                let q271 := q24 + q82
                                have q272 := HeckeWeil.Money.payRight _ _ _ q271 _ (HeckeWeil.Money.payRight _ _ _ q120 _ q270)
                                have q273 := HeckeWeil.Money.payLeaf 6805647338418769269267492148635364229119999999999974999999999999999999999999999999999999999999999999999999435967004404399975517064199699117191710375932534 6805647338418769269267492148635364229119999999999974999999999999999999999999999999999999999999999999999999426531654934416193802151748584249122743123964534
                                  (Real.log 1)
                                have q274 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 28306048409951345144737353344604206901755905733 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q273
                                have q275 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 471767473499189085745622555743403448362598399999998267
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q274
                                have q276 := HeckeWeil.Money.payLeft _ _ _ q255 _ (HeckeWeil.Money.payRight _ _ _ q248 _ q275)
                                have q277 := HeckeWeil.Money.payLeft _ _ _ (q271 + (q120 + (HeckeWeil.Money.scale 943534946998378171491245111486806896725196799999996534 (Real.log (Real.exp
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log (Real.log
                                  (HeckeWeil.Money.NormLemma.qp 1 0))) + q240)))) _ q276
                                have q278 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                have q287 := fun (q279 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q280 : HeckeWeil.Money.scale 10000 (Real.log
                                  (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q282 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3068 6931 _ _ _ (@HeckeWeil.Money.payLeft 21264308 _ _ _ _
                                  (@HeckeWeil.Money.payLeaf 10000 21264308 _))) (@HeckeWeil.Money.payScale 3068 10000 _ _ _ (@HeckeWeil.Money.payRight 30680000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30690000 30680000 _))) q279 :);
                                  have q283 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3069 10000 _ _ _ (@HeckeWeil.Money.payRight 30690000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30680000 30690000 _)))
                                  (@HeckeWeil.Money.payScale 3069 6932 _ _ _ (@HeckeWeil.Money.payLeft 21274308 _ _ _ _ (@HeckeWeil.Money.payLeaf 10000 21274308 _))) q280 :); have q286 := (fun (q281 : 1 ≤ Real.log
                                  (HeckeWeil.Money.NormLemma.qp 1 0)) => have q284 := (HeckeWeil.Money.stepTL _ _ _ q283 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payLeft 10000 _ _ _ _
                                  (@HeckeWeil.Money.payLeaf 21274308 10000 _)) (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30680000 10000 _)) q281) :); (HeckeWeil.Money.crash _
                                  (HeckeWeil.Money.stepTT _ _ _ q282 q284) :) :); (HeckeWeil.Money.refuteLe _ _ q286 :)
                                have q288 := HeckeWeil.Money.protectCut _ q287 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                have q289 := HeckeWeil.Money.Bridge.cmpLt _ _ _ q278 _ _ _ (HeckeWeil.Money.Bridge.right 1) q225 q288
                                have q290 := HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q256 _ q272) q277 q289
                                have q291 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q212
                                have q292 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 943534946998378171491245111486806896725196799999996534 (Real.log (Real.exp
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q291
                                have q293 := HeckeWeil.Money.payRight _ _ _ q271 _ (HeckeWeil.Money.payRight _ _ _ q120 _ q292)
                                let q294 := q248 + (HeckeWeil.Money.scale 471767473499189085745622555743403448362598399999998267
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 28306048409951345144737353344604206901755905733
                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 13611294676837538538534984297270728458239999999999949999999999999999999999999999999999999999999999999999998862498659338816169319215948283366314453499897068
                                  (Real.log 1))) + q255
                                let q295 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q43
                                have q296 := HeckeWeil.Money.payLeaf 4717674734991890857456225557434034483625984000 4717674734991890857456225557434034483625984000 (Real.log q33)
                                have q297 := HeckeWeil.Money.payLeft _ _ _ (q119 + q39) _ q296
                                have q298 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 943534946998378171491245111486806896725196799999996534 (Real.log (Real.exp
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + q295) _ q297
                                have q299 := HeckeWeil.Money.payRight _ _ _ q294 _ (HeckeWeil.Money.payRight _ _ _ q271 _ q298)
                                let q301 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q35)
                                have q304 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q301) _ (HeckeWeil.Money.payLeaf 0 1 q41)
                                have q305 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q33) _ q304
                                have q306 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q41) _ (HeckeWeil.Money.payLeaf 1 1 q301)
                                have q307 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q33) _ q306
                                have q312 := fun (q300 : q301 = q41) (q302 : q301 ≤ q33) => have q308 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q305 q307 (HeckeWeil.Money.flipEq _ _ q300) :); have q311 := (fun (q303 : q33 < q41) =>
                                  have q309 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q301 q33 q307 (@HeckeWeil.Money.payLeft 1 _ _ _ q33 (@HeckeWeil.Money.payLeaf 1 1 q33)) q302)
                                  (@HeckeWeil.Money.payLt 0 _ _ _ q33 q41 (@HeckeWeil.Money.payLeft 1 _ _ _ q33 (@HeckeWeil.Money.payLeaf 1 1 q33)) q305 q303) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q308 q309) :) :);
                                  (HeckeWeil.Money.refuteLt _ _ q311 :)
                                have q313 := HeckeWeil.Money.NormLemma.ticomm q35 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                have q314 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                have q315 := HeckeWeil.Money.DB.logPosLe _ _ q258 (HeckeWeil.Money.flipEq _ _ q261)
                                have q316 := HeckeWeil.Money.protectCut _ q312 (HeckeWeil.Money.DB.rpLog _ _ _ q313 q314) q315
                                have q317 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q41) _ _ _ (HeckeWeil.Money.Bridge.right q33) (HeckeWeil.Money.DB.mulPP _ _ q225 q233) q316
                                have q318 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q294 _ q293) q299 q317
                                have q320 := HeckeWeil.Money.payLeaf 1733 28306048409951345144737353344604206901755904000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                have q321 := HeckeWeil.Money.payLeft _ _ _
                                  (HeckeWeil.Money.scale 13611294676837538538534984297270728458239999999999949999999999999999999999999999999999999999999999999999998862498659338816169319215948283366314453499897068 (Real.log 1)) _ q320
                                have q322 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 471767473499189085745622555743403448362598399999998267
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q321
                                have q323 := HeckeWeil.Money.payLeft _ _ _ q255 _ (HeckeWeil.Money.payRight _ _ _ q248 _ q322)
                                let q324 := q120 + (HeckeWeil.Money.scale 943534946998378171491245111486806896725196799999996534 (Real.log (Real.exp
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + q295)
                                let q325 := q271 + q324
                                let q326 := q248 + (HeckeWeil.Money.scale 471767473499189085745622555743403448362598399999998267
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1733 (Real.log
                                  (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 13611294676837538538534984297270728458239999999999949999999999999999999999999999999999999999999999999999998862498659338816169319215948283366314453499897068
                                  (Real.log 1)))
                                let q327 := q326 + q255
                                have q328 := HeckeWeil.Money.payScale 4717674734991890857456225557434034483625984000 6 (q327 + q325) (q294 + q325) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q325 _ q323)
                                have q329 := HeckeWeil.Money.payRight _ _ _ q24 _ (@HeckeWeil.Money.payRight 4717674734991890857456225557434034483625984000 q81 _ q27 _
                                  (@HeckeWeil.Money.payRight 4717674734991890857456225557434034483625984000 q30 _ _ _
                                  (@HeckeWeil.Money.payLeaf 4717674734991890857456225557434034483625984000 4717674734991890857456225557434034483625984000 _)))
                                have q330 := HeckeWeil.Money.payRight _ _ _ q327 _ (HeckeWeil.Money.payLeft _ _ _ q324 _ q329)
                                let q332 := HeckeWeil.Money.NormLemma.qp 99 0 * q33
                                have q336 := fun (q331 : 0 < q332) => have q335 := (fun (q333 : q33 ≤ 0) => have q334 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 99 0 q33) q333 :);
                                  (HeckeWeil.Money.absurdLe _ _ q334 q331 :) :); (HeckeWeil.Money.refuteLe _ _ q335 :)
                                let q338 := HeckeWeil.Money.scale 1 q332
                                let q339 := HeckeWeil.Money.scale 100 q33
                                let q344 := HeckeWeil.Money.scale 0 q33
                                let q345 := HeckeWeil.Money.scale 100 q41 + HeckeWeil.Money.scale 100 q301
                                let q346 := q344 + q338 + q345
                                have q347 := HeckeWeil.Money.payScale 1 100 q346 (q339 + q338 + q345) q33 (@HeckeWeil.Money.payLeft 100 _ _ _ q33 (@HeckeWeil.Money.payLeft 100 _ q339 q338 q33 (@HeckeWeil.Money.payLeaf 0 100 q33)))
                                have q348 := HeckeWeil.Money.payScale 1 1 q346 (q344 + HeckeWeil.Money.scale 2 q332 + q345) q332 (@HeckeWeil.Money.payLeft 1 _ _ q345 q332 (@HeckeWeil.Money.payRight 1 q338 _ q344 q332
                                  (@HeckeWeil.Money.payLeaf 1 1 q332)))
                                have q350 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 100 q301) _ (HeckeWeil.Money.payLeaf 0 100 q41)
                                have q351 := HeckeWeil.Money.payRight _ _ _ (q344 + HeckeWeil.Money.scale 2 q332) _ q350
                                have q352 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q41) _ (HeckeWeil.Money.payLeaf 100 100 q301)
                                have q353 := HeckeWeil.Money.payRight _ _ _ (q344 + HeckeWeil.Money.scale 2 q332) _ q352
                                have q360 := fun (q337 : q338 = q339) (q340 : q301 = q41) (q341 : q301 ≤ q33) (q342 : 0 < q41) => have q349 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q347 q348 (HeckeWeil.Money.flipEq _ _ q337) :);
                                  have q354 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q351 q353 (HeckeWeil.Money.flipEq _ _ q340) :); have q355 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q353 (@HeckeWeil.Money.payLeft 100 _ _ _ q33
                                  (@HeckeWeil.Money.payLeft 100 q344 q339 _ q33 (@HeckeWeil.Money.payLeaf 0 100 q33))) q341 :); have q359 := (fun (q343 : q332 ≤ 0) => have q356 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                  (@HeckeWeil.Money.payLeft 1 _ _ q345 q332 (@HeckeWeil.Money.payRight 1 q338 _ q339 q332 (@HeckeWeil.Money.payLeaf 1 1 q332))) (@HeckeWeil.Money.payZero 1 _) q343 :);
                                  have q357 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 99 _ _ _ _ q41 (@HeckeWeil.Money.payZero 100 _) (@HeckeWeil.Money.payRight 100 _ q345 _ q41 q350) q342) q356 :);
                                  have q358 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q349 q354) (HeckeWeil.Money.stepLT _ _ _ q355 q357) :); (HeckeWeil.Money.crash _ q358 :) :); (HeckeWeil.Money.refuteLe _ _ q359 :)
                                have q361 := HeckeWeil.Money.protectCut _ q360 (HeckeWeil.Money.DB.mulScale 99 0 q33) (HeckeWeil.Money.DB.rpLog _ _ _ q313 q314) q315 (HeckeWeil.Money.DB.mulPP _ _ q225 q233)
                                let q363 := Real.log (q32 ^ 100)
                                let q369 := HeckeWeil.Money.scale 1 q2
                                let q370 := q369 + q344
                                let q371 := HeckeWeil.Money.scale 1 q363
                                let q372 := HeckeWeil.Money.scale 36 q41 + (q371 + HeckeWeil.Money.scale 36 q301)
                                let q373 := q369 + q339
                                let q374 := q373 + q372
                                have q375 := HeckeWeil.Money.payScale 1 100 (q370 + q372) q374 q33 (@HeckeWeil.Money.payLeft 100 _ _ _ q33 (@HeckeWeil.Money.payRight 100 q344 q339 _ q33 (@HeckeWeil.Money.payLeaf 0 100 q33)))
                                have q376 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 36 q301) _ (HeckeWeil.Money.payLeaf 1 1 q363)
                                have q377 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 36 q41) _ q376
                                have q379 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 q363) _ (HeckeWeil.Money.payLeaf 36 36 q301)
                                have q380 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q41) _ q379
                                let q384 := q369 + HeckeWeil.Money.scale 36 q33
                                have q385 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q41) _ q376
                                have q386 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 36 q33) _ (HeckeWeil.Money.payLeaf 1 1 q2)
                                have q387 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q41 + (q371 + HeckeWeil.Money.scale 36 q301)) _ q386
                                have q389 := HeckeWeil.Money.payZero 36 (HeckeWeil.Money.scale 2 q2 + HeckeWeil.Money.scale 36 q33 + (HeckeWeil.Money.scale 0 q41 + (q371 + HeckeWeil.Money.scale 36 q301)))
                                have q390 := HeckeWeil.Money.payLeft _ _ _ (q371 + HeckeWeil.Money.scale 36 q301) _ (HeckeWeil.Money.payLeaf 0 36 q41)
                                have q391 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 q2 + HeckeWeil.Money.scale 36 q33) _ q390
                                have q392 := HeckeWeil.Money.payRight _ _ _ q369 _ (HeckeWeil.Money.payLeaf 36 64 q33)
                                have q393 := HeckeWeil.Money.payScale 1 64 (q384 + q372) q374 q33 (HeckeWeil.Money.payLeft _ _ _ q372 _ q392)
                                have q398 := fun (q362 : q363 = q339) (q364 : q301 = q41) (q365 : q301 ≤ q33) (q366 : q363 ≤ q2) (q367 : 0 < q41) => have q378 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q375
                                  (HeckeWeil.Money.payRight _ _ _ q370 _ q377) (HeckeWeil.Money.flipEq _ _ q362) :); have q381 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 36 _ _ q370 q41
                                  (@HeckeWeil.Money.payLeft 36 _ _ _ q41 (@HeckeWeil.Money.payLeaf 0 36 q41))) (HeckeWeil.Money.payRight _ _ _ q370 _ q380) (HeckeWeil.Money.flipEq _ _ q364) :);
                                  have q382 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q370 _ q380) (@HeckeWeil.Money.payLeft 36 q370 _ _ q33 (@HeckeWeil.Money.payRight 36 q344 _ q369 q33
                                  (@HeckeWeil.Money.payLeaf 0 36 q33))) q365 :); have q383 := (HeckeWeil.Money.stepLL _ _ _ q378 (HeckeWeil.Money.stepLL _ _ _ q381 q382) :); have q388 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                  (HeckeWeil.Money.payRight _ _ _ q384 _ q385) q387 q366 :); have q397 := (fun (q368 : q2 ≤ HeckeWeil.Money.scale 64 q33) => have q394 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                  (@HeckeWeil.Money.payLeft 1 q384 _ q372 q2 q386) q393 q368 :); have q395 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q389 q391 q367) q394 :);
                                  have q396 := (HeckeWeil.Money.stepLT _ _ _ q383 (HeckeWeil.Money.stepLT _ _ _ q388 q395) :); (HeckeWeil.Money.crash _ q396 :) :); (HeckeWeil.Money.refuteLe _ _ q397 :)
                                have q399 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.DB.evenPos _ 100 q262) q265
                                have q400 := HeckeWeil.Money.protectCut _ q398 (HeckeWeil.Money.DB.powLog q32 100) (HeckeWeil.Money.DB.rpLog _ _ _ q313 q314) q315 q399 (HeckeWeil.Money.DB.mulPP _ _ q225 q233)
                                have q401 := HeckeWeil.Money.Bridge.cmpLt _ (HeckeWeil.Money.scale 64 q33) _ (@HeckeWeil.Money.Bridge.dyadic _ q33 _ (HeckeWeil.Money.Bridge.right q33) 6) _ _ _ (HeckeWeil.Money.Bridge.right q2)
                                  (HeckeWeil.Money.protectCut _ q336 q361) q400
                                have q402 := HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q328 q299) q330 q401
                                let q403 := HeckeWeil.Money.scale 9435349469983781714912451114868068967251968000 (Real.log q2)
                                let q404 := q24 + (q27 + (HeckeWeil.Money.scale 0 q29 + q403))
                                have q405 := HeckeWeil.Money.payLeaf 471767473499189085745622555743403448362598399999998267 471767473499189085745622555743403448362598399999998267 (Real.log (Real.exp
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                have q406 := HeckeWeil.Money.payRight _ _ _ q120 _ (HeckeWeil.Money.payLeft _ _ _ q295 _ q405)
                                have q407 := HeckeWeil.Money.payRight _ _ _ q327 _ (HeckeWeil.Money.payRight _ _ _ q404 _ q406)
                                let q408 := HeckeWeil.Money.scale 471767473499189085745622555743403448362598399999998267 (Real.log (Real.exp
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + q295
                                have q409 := HeckeWeil.Money.payLeft _ _ _ q408 _ (@HeckeWeil.Money.payRight 471767473499189085745622555743403448362598399999998267 _ _ q34 q37
                                  (@HeckeWeil.Money.payLeft 471767473499189085745622555743403448362598399999998267 q119 _ q39 q37 (@HeckeWeil.Money.payLeaf 0 471767473499189085745622555743403448362598399999998267 q37)))
                                have q410 := HeckeWeil.Money.payRight _ _ _ q327 _ (HeckeWeil.Money.payRight _ _ _ q404 _ q409)
                                let q412 : ℝ := Nat.cast u.Y
                                have q415 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q36 + HeckeWeil.Money.scale 1 (Real.exp
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) _ (HeckeWeil.Money.payLeaf 0 1 q412)
                                have q416 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.exp
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) _ (HeckeWeil.Money.payLeaf 1 1 q36)
                                have q417 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q412) _ q416
                                have q422 := fun (q411 : q412 ≤ q36) (q413 : Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) ≤ q412) =>
                                  have q419 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 1 1 _))) q415 q413 :); have q421 := (fun
                                  (q414 : q36 < Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) =>
                                  have q418 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q417 (@HeckeWeil.Money.payRight 1 _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 1 1 _))) q414 :);
                                  have q420 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q415 q417 q411) (HeckeWeil.Money.stepTL _ _ _ q418 q419) :); (HeckeWeil.Money.crash _ q420 :) :);
                                  (HeckeWeil.Money.refuteLt _ _ q421 :)
                                have q423 := HeckeWeil.Money.Translate.rdiv (Nat.cast 1) ((10 ^ 8 : ℝ) :)
                                have q424 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 7)
                                have q425 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 7
                                have q426 := HeckeWeil.Money.NormLemma.qp_pow 9 0 8 99999999 0 rfl
                                have q427 := HeckeWeil.Money.NormLemma.tr _ _ _ q424 (HeckeWeil.Money.NormLemma.tr _ _ _ q425 q426)
                                have q428 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 8) q427
                                have q429 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q428) (HeckeWeil.Money.NormLemma.qp_inv 99999999 0)
                                have q430 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q429
                                have q431 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 99999999)
                                have q432 := HeckeWeil.Money.NormLemma.tr _ _ _ q423 (HeckeWeil.Money.NormLemma.tr _ _ _ q430 q431)
                                have q433 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1 8) q432
                                have q434 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q35) q433
                                have q435 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr q412) q434
                                have q436 := HeckeWeil.Money.Translate.yes _ _ q435 (y_small u)
                                have q437 := HeckeWeil.Money.protectCut _ q422 q436 (@HeckeWeil.Money.Translate.yes _ _ (@HeckeWeil.Money.Translate.r_le _ q412 _ q412 (HeckeWeil.Money.NormLemma.co Real.exp _ _ q230)
                                  (HeckeWeil.Money.NormLemma.rr q412)) (@y_big u))
                                have q438 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (@HeckeWeil.Money.Bridge.right _) _ _ _ (HeckeWeil.Money.Bridge.right q36) (@Real.exp_pos _) q437
                                have q439 := HeckeWeil.Money.payRight _ _ _ q326 _ (@HeckeWeil.Money.payLeft 1733 _ q208 q254 _ (@HeckeWeil.Money.payRight 1733 q11 _ q192 _ (@HeckeWeil.Money.payRight 1733 _ q178 q10 _
                                  (HeckeWeil.Money.payLeaf 1733 1733 (Real.log q7)))))
                                let q440 := q34 + (HeckeWeil.Money.scale 471767473499189085745622555743403448362598399999998267 q37 + q39)
                                let q441 := q440 + q408
                                let q442 := q404 + q441
                                have q443 := HeckeWeil.Money.payLeaf 1733 1733 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                have q444 := HeckeWeil.Money.payLeft _ _ _
                                  (HeckeWeil.Money.scale 13611294676837538538534984297270728458239999999999949999999999999999999999999999999999999999999999999999998862498659338816169319215948283366314453499897068 (Real.log 1)) _ q443
                                have q445 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 471767473499189085745622555743403448362598399999998267
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q444
                                let q446 := q192 + q11 + q254
                                have q447 := HeckeWeil.Money.payLeft _ _ _ q446 _ (HeckeWeil.Money.payRight _ _ _ q248 _ q445)
                                let q448 := q248 + (HeckeWeil.Money.scale 471767473499189085745622555743403448362598399999998267
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 3466 (Real.log
                                  (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 13611294676837538538534984297270728458239999999999949999999999999999999999999999999999999999999999999999998862498659338816169319215948283366314453499897068
                                  (Real.log 1))) + q446
                                have q449 := HeckeWeil.Money.payScale 1733 1 (q326 + q446 + q442) (q448 + q442) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q442 _ q447)
                                have q450 := HeckeWeil.Money.payRight _ _ _ q24 _ (@HeckeWeil.Money.payRight 1733 _ _ q27 q29 (@HeckeWeil.Money.payLeft 1733 _ _ q403 q29 (@HeckeWeil.Money.payLeaf 0 1733 q29)))
                                have q451 := HeckeWeil.Money.payRight _ _ _ q448 _ (HeckeWeil.Money.payLeft _ _ _ q441 _ q450)
                                have q452 := HeckeWeil.Money.Bridge.dyadic _ _ _ (HeckeWeil.Money.Bridge.right q28) 1
                                let q457 := HeckeWeil.Money.scale 2 q28
                                have q458 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 1) _ (HeckeWeil.Money.payLeaf 2 1 q6)
                                have q459 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q7 + q457) _ q458
                                have q460 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3 q6) _ (HeckeWeil.Money.payLeaf 1 1 1)
                                have q461 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q7 + q457) _ q460
                                have q463 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 1) _ (HeckeWeil.Money.payLeaf 1 2 q6)
                                have q464 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q7 + q457) _ q463
                                have q465 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q7) _ (HeckeWeil.Money.payLeaf 2 2 q28)
                                have q466 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 1 + HeckeWeil.Money.scale 1 q6) _ q465
                                have q468 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q6) _ (HeckeWeil.Money.payLeaf 1 1 1)
                                have q469 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q7 + HeckeWeil.Money.scale 4 q28) _ q468
                                have q470 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 1) _ (HeckeWeil.Money.payLeaf 1 1 q6)
                                have q471 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q7 + HeckeWeil.Money.scale 4 q28) _ q470
                                let q472 := HeckeWeil.Money.scale 1 1 + HeckeWeil.Money.scale 2 q6
                                have q473 := HeckeWeil.Money.payScale 1 2 (q472 + (HeckeWeil.Money.scale 0 q7 + q457)) (q472 + (HeckeWeil.Money.scale 0 q7 + HeckeWeil.Money.scale 4 q28)) q28 (@HeckeWeil.Money.payRight 2 _ _ _ q28 q465)
                                have q474 := HeckeWeil.Money.payRight _ _ _ q472 _ (@HeckeWeil.Money.payLeft 1 _ _ q457 q7 (@HeckeWeil.Money.payLeaf 0 1 q7))
                                have q478 := fun (q453 : q7 = q7) (q454 : q6 = q28) (q455 : 1 ≤ q6) => have q462 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ _ q7 (@HeckeWeil.Money.payLeft 1 _ _ q457 q7
                                  (@HeckeWeil.Money.payLeaf 0 1 q7))) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q459 q461) (HeckeWeil.Money.weakenEq _ _ q453) :); have q467 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q464 q466
                                  (HeckeWeil.Money.weakenEq _ _ q454) :); have q477 := (fun (q456 : q457 < q7) => have q475 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q469 q471 q455)
                                  (HeckeWeil.Money.payLt _ _ _ _ _ _ q473 q474 q456) :); have q476 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q462 q467) q475 :); (HeckeWeil.Money.crash _ q476 :) :);
                                  (HeckeWeil.Money.refuteLt _ _ q477 :)
                                have q479 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (P u)) (HeckeWeil.Money.NormLemma.qp_nat 1999)
                                have q480 := HeckeWeil.Money.NormLemma.tr _ _ _ q479 (HeckeWeil.Money.NormLemma.rpnat (P u) 1999)
                                have q481 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (P u) (Nat.cast (OfNat.ofNat (nat_lit 2000)))) _ (HeckeWeil.Money.Translate.rpowN (P u) A) q480
                                have q482 := HeckeWeil.Money.Translate.r_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q6) q481
                                have q483 := HeckeWeil.Money.Translate.yes _ _ q482 (cap_real u)
                                have q484 := HeckeWeil.Money.Translate.nWhole _ _ (HeckeWeil.Money.NormLemma.rr q6)
                                have q485 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 2000 q266) (HeckeWeil.Money.flipEq _ _ q483)
                                have q486 := HeckeWeil.Money.protectCut _ q478 (HeckeWeil.Money.NormLemma.rr q7) q483 (HeckeWeil.Money.Translate.unitP _ q484 q485)
                                have q487 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q7) _ q457 _ q452 q183 q486
                                have q488 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q442 _ q439) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q449 q451) q487
                                have q489 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q407 q410 q438) q488
                                have q490 := HeckeWeil.Money.payLeaf 4717674734991890857456225557434034483625984000 4717674734991890857456225557434034483625984000 (Real.log q2)
                                have q491 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1733 q29) _ q490
                                have q492 := HeckeWeil.Money.payRight _ _ _ q24 _ (HeckeWeil.Money.payRight _ _ _ q27 _ q491)
                                let q493 := q87 + (HeckeWeil.Money.scale 471767473499189085745622555743403448362598399999998267
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 603862366078962029754396871351556413904125955466
                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 13611294676837538538534984297270728458239999999999949999999999999999999999999999999999999999999999999999998862498659338816169319215948283366314453499897068
                                  (Real.log 1))) + q446
                                have q494 := HeckeWeil.Money.payRight _ _ _ q493 _ (HeckeWeil.Money.payLeft _ _ _ q441 _ q492)
                                have q495 := HeckeWeil.Money.payLeaf 4717674734991890857456225557434034483625983999999982670000000000000000000000000000000000000000000000000000004717674734991890857456225557434034483625984000 4717674734991890857456225557434034483625984000 1
                                have q496 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 471767473499189085745622555743403448362598399999998267
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 603862366078962029754396871351556413904125955466
                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 13611294676837538538534984297270728458239999999999949999999999999999999999999999999999999999999999999999998862498659338816169319215948283366314453499897068
                                  (Real.log 1))) _ (HeckeWeil.Money.payLeft _ _ _ q86 _ q495)
                                let q497 := q24 + (q27 + (HeckeWeil.Money.scale 1733 q29 + q403)) + q441
                                have q498 := HeckeWeil.Money.payLeft _ _ _ q497 _ (HeckeWeil.Money.payLeft _ _ _ q446 _ q496)
                                have q499 := HeckeWeil.Money.payLeaf 3466 603862366078962029754396871351556413904125952000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                have q500 := HeckeWeil.Money.payLeft _ _ _
                                  (HeckeWeil.Money.scale 13611294676837538538534984297270728458239999999999949999999999999999999999999999999999999999999999999999998862498659338816169319215948283366314453499897068 (Real.log 1)) _ q499
                                have q501 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 471767473499189085745622555743403448362598399999998267
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q500
                                have q502 := HeckeWeil.Money.payLeft _ _ _ q446 _ (HeckeWeil.Money.payRight _ _ _ q248 _ q501)
                                let q503 := q448 + q497
                                have q504 := HeckeWeil.Money.payScale 4717674734991890857456225557434034483625984000 128 q503 (q248 + (HeckeWeil.Money.scale 471767473499189085745622555743403448362598399999998267
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 603862366078962029754396871351556413904125955466
                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 13611294676837538538534984297270728458239999999999949999999999999999999999999999999999999999999999999999998862498659338816169319215948283366314453499897068
                                  (Real.log 1))) + q446 + q497) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q497 _ q502)
                                have q505 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q494 q498) (HeckeWeil.Money.payNeg _ _ _ _ q504)
                                let q506 := q31 + q441
                                have q507 := HeckeWeil.Money.payScale 13864000 340282366920938463463374607431768211456 (q493 + q506) q503 (Real.log q2 + 1 + -HeckeWeil.Money.scale 128 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) q505
                                have q508 := HeckeWeil.Money.payRight _ _ _
                                  (HeckeWeil.Money.scale 4717674734991890857456225557434034483625983999999982670000000000000000000000000000000000000000000000000000004717674734991890857456225557434034483625984000 1) _
                                  (HeckeWeil.Money.payLeaf 10398000 13864000 q2)
                                have q509 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 471767473499189085745622555743403448362598399999998267
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 603862366078962029754396871351556413904125955466
                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 13611294676837538538534984297270728458239999999999949999999999999999999999999999999999999999999999999999998862498659338816169319215948283366314453499897068
                                  (Real.log 1))) _ q508
                                have q510 := HeckeWeil.Money.payLeft _ _ _ q506 _ (HeckeWeil.Money.payLeft _ _ _ q446 _ q509)
                                let q517 := HeckeWeil.Money.scale 68 q41 + (q371 + HeckeWeil.Money.scale 68 q301)
                                let q518 := q373 + q517
                                have q519 := HeckeWeil.Money.payScale 1 100 (q370 + q517) q518 q33 (@HeckeWeil.Money.payLeft 100 q370 q373 _ q33 (@HeckeWeil.Money.payRight 100 q344 q339 q369 q33 (@HeckeWeil.Money.payLeaf 0 100 q33)))
                                have q521 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 q363) _ (HeckeWeil.Money.payLeaf 68 68 q301)
                                have q522 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q41) _ q521
                                let q526 := q369 + HeckeWeil.Money.scale 68 q33
                                have q527 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 68 q301) _ (HeckeWeil.Money.payLeaf 1 1 q363)
                                have q528 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q41) _ q527
                                have q529 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 68 q33) _ (HeckeWeil.Money.payLeaf 1 1 q2)
                                have q530 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q41 + (q371 + HeckeWeil.Money.scale 68 q301)) _ q529
                                have q532 := HeckeWeil.Money.payZero 68 (HeckeWeil.Money.scale 2 q2 + HeckeWeil.Money.scale 68 q33 + (HeckeWeil.Money.scale 0 q41 + (q371 + HeckeWeil.Money.scale 68 q301)))
                                have q533 := HeckeWeil.Money.payLeft _ _ _ (q371 + HeckeWeil.Money.scale 68 q301) _ (HeckeWeil.Money.payLeaf 0 68 q41)
                                have q534 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 q2 + HeckeWeil.Money.scale 68 q33) _ q533
                                have q535 := HeckeWeil.Money.payRight _ _ _ q369 _ (HeckeWeil.Money.payLeaf 68 32 q33)
                                have q536 := HeckeWeil.Money.payScale 1 32 (q526 + q517) q518 q33 (HeckeWeil.Money.payLeft _ _ _ q517 _ q535)
                                have q541 := fun (q511 : q363 = q339) (q512 : q301 = q41) (q513 : q301 ≤ q33) (q514 : q363 ≤ q2) (q515 : 0 < q41) => have q520 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q519
                                  (@HeckeWeil.Money.payRight 1 q517 _ q370 q363 (@HeckeWeil.Money.payRight 1 _ _ _ q363 (@HeckeWeil.Money.payLeft 1 q371 _ _ q363 (HeckeWeil.Money.payLeaf 1 1 q363)))) (HeckeWeil.Money.flipEq _ _ q511) :);
                                  have q523 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 68 _ _ q370 q41 (@HeckeWeil.Money.payLeft 68 _ _ _ q41 (@HeckeWeil.Money.payLeaf 0 68 q41)))
                                  (HeckeWeil.Money.payRight _ _ _ q370 _ q522) (HeckeWeil.Money.flipEq _ _ q512) :); have q524 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q370 _ q522)
                                  (@HeckeWeil.Money.payLeft 68 q370 _ _ q33 (@HeckeWeil.Money.payRight 68 q344 _ q369 q33 (@HeckeWeil.Money.payLeaf 0 68 q33))) q513 :); have q525 := (HeckeWeil.Money.stepLL _ _ _ q520
                                  (HeckeWeil.Money.stepLL _ _ _ q523 q524) :); have q531 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q526 _ q528) q530 q514 :); have q540 := (fun
                                  (q516 : q2 < HeckeWeil.Money.scale 32 q33) => have q537 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 q526 _ q517 q2 q529) q536 q516 :); have q538 := (HeckeWeil.Money.stepTT _ _ _
                                  (HeckeWeil.Money.payLt _ _ _ _ _ _ q532 q534 q515) q537 :); have q539 := (HeckeWeil.Money.stepLT _ _ _ q525 (HeckeWeil.Money.stepLT _ _ _ q531 q538) :); (HeckeWeil.Money.crash _ q539 :) :);
                                  (HeckeWeil.Money.refuteLt _ _ q540 :)
                                have q542 := HeckeWeil.Money.protectCut _ q541 (HeckeWeil.Money.DB.powLog q32 100) (HeckeWeil.Money.DB.rpLog _ _ _ q313 q314) q315 q399 (HeckeWeil.Money.DB.mulPP _ _ q225 q233)
                                have q543 := HeckeWeil.Money.Bridge.pay _ (HeckeWeil.Money.scale 32 q33) _ (@HeckeWeil.Money.Bridge.dyadic _ q33 _ (HeckeWeil.Money.Bridge.right q33) 5) _ _ _ (HeckeWeil.Money.Bridge.right q2)
                                  (HeckeWeil.Money.protectCut _ q336 q361) q542
                                have q544 := HeckeWeil.Money.Bridge.tangent _ _ _ (HeckeWeil.Money.Bridge.right q2) 128 q543
                                have q545 := HeckeWeil.Money.payLeaf 6805647338418769269267492148635364229119999999999974999999999999999999999999999999999999999999999999999999431249329669408084659607974141683157226749948534 6805647338418769269267492148635364229119999999999974999999999999999999999999999999999999999999999999999999431249329669408084659607974141683157226749948534
                                  (Real.log 1)
                                have q546 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 603862366078962029754396871351556413904125955466 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q545
                                have q547 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 471767473499189085745622555743403448362598399999998267
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q546
                                have q548 := HeckeWeil.Money.payLeft _ _ _ q446 _ (HeckeWeil.Money.payRight _ _ _ q3 _ q547)
                                have q549 := HeckeWeil.Money.payLeaf 603862366078962029754396871351556413904125955466 6805647338418769269267492148635364229119999999999974999999999999999999999999999999999999999999999999999999431249329669408084659607974141683157226749948534
                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                have q550 := HeckeWeil.Money.payLeft _ _ _
                                  (HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999999974999999999999999999999999999999999999999999999999999999431249329669408084659607974141683157226749948534 (Real.log 1)) _ q549
                                have q551 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 471767473499189085745622555743403448362598399999998267
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q550
                                have q552 := HeckeWeil.Money.payLeft _ _ _ q446 _ (HeckeWeil.Money.payRight _ _ _ q3 _ q551)
                                let q553 := q4 + q446
                                have q554 := HeckeWeil.Money.payScale 6805647338418769269267492148635364229119999999999974999999999999999999999999999999999999999999999999999999431249329669408084659607974141683157226749948534 1
                                  (q3 + (HeckeWeil.Money.scale 471767473499189085745622555743403448362598399999998267
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 603862366078962029754396871351556413904125955466
                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999999974999999999999999999999999999999999999999999999999999999431249329669408084659607974141683157226749948534
                                  (Real.log 1))) + q446 + q506) (q553 + q506) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q506 _ q552)
                                have q555 := HeckeWeil.Money.payLeaf 0 6805647338418769269267492148635364229119999999999974999999999999999999999999999999999999999999999999999999431249329669408084659607974141683157226749948534 (Real.log
                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                have q556 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 471767473499189085745622555743403448362598399999998267 (Real.log (Real.exp
                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q43 _ q555)
                                have q557 := HeckeWeil.Money.payRight _ _ _ q31 _ (HeckeWeil.Money.payRight _ _ _ q440 _ q556)
                                have q558 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q554 (HeckeWeil.Money.payRight _ _ _ q553 _ q557)
                                have q564 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 19320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 13385692 5000 1)
                                have q568 := fun (q559 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q560 : HeckeWeil.Money.scale 10000 (Real.log
                                  (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q562 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1932 6931 _ _ _ (@HeckeWeil.Money.payLeft 13390692 _ _ _ _
                                  (@HeckeWeil.Money.payLeaf 0 13390692 _))) (@HeckeWeil.Money.payScale 1932 10000 _ _ _ (@HeckeWeil.Money.payRight 19320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19320000 19320000 _))) q559 :);
                                  have q563 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1931 10000 _ _ _ (@HeckeWeil.Money.payRight 19310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19330000 19310000 _)))
                                  (@HeckeWeil.Money.payScale 1931 6932 _ _ _ (@HeckeWeil.Money.payLeft 13385692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 13385692 _))) q560 :); have q567 := (fun (q561 : HeckeWeil.Money.scale 2 (Real.log
                                  (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) => have q565 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 5000 2 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
                                  (@HeckeWeil.Money.payLeaf 19320000 10000 _))) q564 q561 :); have q566 := (HeckeWeil.Money.stepTT _ _ _ q562 (HeckeWeil.Money.stepTL _ _ _ q563 q565) :); (HeckeWeil.Money.crash _ q566 :) :);
                                  (HeckeWeil.Money.refuteLe _ _ q567 :)
                                have q569 := HeckeWeil.Money.protectCut _ q568 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                have q570 := HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                  (HeckeWeil.Money.Bridge.dyadic _ _ _ q278 1) HeckeWeil.Money.DB.onePos q569
                                have q571 := HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q506 _ q548) q558 q570
                                have q572 := HeckeWeil.Money.payLeft _ _ _ (q31 + (q440 + q45)) _ (@HeckeWeil.Money.payRight 1733 _ q446 q4 _ (@HeckeWeil.Money.payLeft 1733 q12 _ q254 _ (@HeckeWeil.Money.payLeft 1733 _ q192 q11 _
                                  (HeckeWeil.Money.payLeaf 1733 1733 (Real.log q5)))))
                                have q573 := HeckeWeil.Money.payLeft _ _ _ q45 _ (@HeckeWeil.Money.payRight 1733 _ _ q34 q37 (@HeckeWeil.Money.payLeft 1733 _ _ q39 q37
                                  (@HeckeWeil.Money.payLeaf 471767473499189085745622555743403448362598399999998267 1733 q37)))
                                have q574 := HeckeWeil.Money.payRight _ _ _ (q4 + (q12 + q254)) _ (HeckeWeil.Money.payRight _ _ _ q31 _ q573)
                                have q581 := fun (q575 : q412 ≤ q36) (q576 : q5 ≤ q412) => have q580 := (fun (q577 : q36 < q5) => have q578 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 0 _ _ _ q36 q5
                                  (@HeckeWeil.Money.payRight 1 _ _ _ q36 (@HeckeWeil.Money.payRight 1 _ _ _ q36 (HeckeWeil.Money.payLeaf 1 1 q36))) (@HeckeWeil.Money.payLeft 1 _ _ _ q5 (@HeckeWeil.Money.payLeaf 1 1 q5)) q577)
                                  (@HeckeWeil.Money.payLe 1 _ _ _ q5 q412 (@HeckeWeil.Money.payLeft 1 _ _ _ q5 (@HeckeWeil.Money.payLeaf 1 1 q5)) (@HeckeWeil.Money.payRight 1 _ _ _ q412 (@HeckeWeil.Money.payLeft 1 _ _ _ q412
                                  (HeckeWeil.Money.payLeaf 0 1 q412))) q576) :); have q579 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q412 q36 (@HeckeWeil.Money.payRight 1 _ _ _ q412
                                  (@HeckeWeil.Money.payLeft 1 _ _ _ q412 (HeckeWeil.Money.payLeaf 0 1 q412))) (@HeckeWeil.Money.payRight 1 _ _ _ q36 (@HeckeWeil.Money.payRight 1 _ _ _ q36 (HeckeWeil.Money.payLeaf 1 1 q36))) q575) q578 :);
                                  (HeckeWeil.Money.crash _ q579 :) :); (HeckeWeil.Money.refuteLt _ _ q580 :)
                                have q582 := HeckeWeil.Money.Translate.n_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr q5) (HeckeWeil.Money.NormLemma.rr q412)
                                have q583 := HeckeWeil.Money.Translate.yes _ _ q582 (And.right (dim_bounds u))
                                have q584 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q5) _ _ _ (HeckeWeil.Money.Bridge.right q36) q186 (HeckeWeil.Money.protectCut _ q581 q436 q583)
                                have q585 := HeckeWeil.Money.stepTL _ _ _ q571 (HeckeWeil.Money.payLe _ _ _ _ _ _ q572 q574 q584)
                                have q586 := HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q507 q510 q544) q585
                                have q587 := HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTL _ _ _ q402 q489) q586
                                have q590 := fun (q1 : (¬Nat.cast (2 * u.dim * (ParamV.cap u + 1)) * (1 / P u ^ (7 * A)) ≤ 1 / P u ^ (2 * A) :)) => have q168 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q167 q1) :);
                                  have q169 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.stepLT _ _ _ q139 q168) :); have q170 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q117 _ q129)
                                  (HeckeWeil.Money.payPlus _ _ _ _ _ _ q135 q138) (HeckeWeil.Money.weakenEq _ _ q169) :); have q189 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q122 q126 q128)
                                  (HeckeWeil.Money.stepLL _ _ _ q170 q188) :); have q190 := (HeckeWeil.Money.stepLL _ _ _ q93 (HeckeWeil.Money.stepLL _ _ _ q115 q189) :); have q202 := (HeckeWeil.Money.protectCut _ q201
                                  (HeckeWeil.Money.stepLT _ _ _ q139 q168) :); have q203 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q202) :); have q204 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                  (@HeckeWeil.Money.payRight 1733 _ q174 _ q22 q136) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q193 q196) q203 :); have q252 := (HeckeWeil.Money.stepLT _ _ _ q204 (HeckeWeil.Money.stepLT _ _ _ q235 q251) :);
                                  have q268 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1733 _ _ q242 q14 (@HeckeWeil.Money.payRight 1733 _ q209 q249 q14 (@HeckeWeil.Money.payRight 1733 _ q61 q208 q14
                                  (HeckeWeil.Money.payRight _ _ _ q56 _ q57)))) q257 (HeckeWeil.Money.DB.logPosLt _ _ q267 q168) :); have q319 := (HeckeWeil.Money.stepTT _ _ _ q268 (HeckeWeil.Money.stepTL _ _ _ q290 q318) :);
                                  have q588 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTT _ _ _ q252 q319) q587 :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q190 q588) :)
                                exact Classical.byContradiction q590))

end Arch.PreparedV
end OAI.NumberTheory.ShaFiniteness
