-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.Edge.Rays

/-!
# Box shifts

A simultaneous finite gate across all cells, with mismatch probability controlled
by a small boundary layer.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Edge

open OAI.NumberTheory.HeckeWeil.AR

/-- Vertices of the direction cube. -/
abbrev Vertex (u : Param) := Fin u.d → Fin 2

variable {u : Param}

def dir (i : Vertex u) : Dir u := fun k => i k

lemma edge {i j : Vertex u} (h : i ≠ j) : IsEdge (dir i - dir j) := by
  refine ⟨fun k => ?_, sub_ne_zero.mpr (fun eq => h ?_)⟩
  · change |(i k:ℤ) - j k| ≤ 1
    rw [abs_le]
    omega
  · funext k
    apply Fin.ext
    exact_mod_cast show (i k:ℤ) = (j k:ℤ) from congrFun eq k

lemma log_card : Real.log (Fintype.card (Vertex u)) ∈ Set.Icc (u.P^95) (u.P^105) := by
  unfold Vertex
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  constructor <;> (first
                   | (set_option backward.isDefEq.respectTransparency false in
                      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                      let q3 := Nat.cast u.t * Real.log (HeckeWeil.Money.NormLemma.qp 1 0)
                      let q4 := Real.log q3
                      let q5 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log (Nat.cast u.t))
                      let q6 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 q4 + q5
                      let q7 : ℝ := Nat.cast (Param.r u)
                      let q8 := Real.log (q7 ^ 10000)
                      let q9 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 q8 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                        (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                      let q10 := q6 + q9
                      let q11 := q7 ^ 100
                      let q12 := Real.log (q11 ^ 95)
                      let q13 := Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.t))
                      let q14 := HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962389100407779053041088399702477807240085504000 q13
                      let q15 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 q12 + q14
                      let q16 := Real.log q11
                      have q17 := HeckeWeil.Money.payLeaf 0 808170621437228850725514692650449502207999999999999999999999999999999999999999999999999999999999992853929077478020077806795943470783375616245760 q16
                      let q18 := Real.log q7
                      let q19 := HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999247782008155581060821767994049556144801710080000 q18
                      have q20 := HeckeWeil.Money.payLeft _ _ _ q15 _ (HeckeWeil.Money.payLeft _ _ _ q19 _ q17)
                      let q21 := HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962389100407779053041088399702477807240085504000 q3
                      let q22 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q21
                      let q23 := Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast (Param.d u))
                      let q24 := Real.log (Nat.cast (Param.d u))
                      let q25 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 q24
                      let q26 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 q23 + q25
                      let q27 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999925367910157432092439358827599634868790624256
                        (Real.log 1) + HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999925367910157432092439358827599634868790624256 (Real.log (Real.log
                        (HeckeWeil.Money.NormLemma.qp 1 0))) + q26
                      let q28 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q22 + q27
                      have q29 := HeckeWeil.Money.payRight _ _ _ q28 _ (HeckeWeil.Money.payLeft _ _ _ q10 _ q20)
                      have q30 := HeckeWeil.Money.payLeaf 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999247782008155581060821767994049556144801710080000 80817062143722885072551469265044950220799999999999999999999999999999999999999999999999999999999999285392907747802007780679594347078337561624576000 q18
                      let q31 := HeckeWeil.Money.scale 0 q16
                      have q32 := HeckeWeil.Money.payLeft _ _ _ q15 _ (HeckeWeil.Money.payRight _ _ _ q31 _ q30)
                      have q33 := HeckeWeil.Money.payRight _ _ _ q28 _ (HeckeWeil.Money.payLeft _ _ _ q10 _ q32)
                      let q34 := HeckeWeil.Money.scale 165887653873957500938395121122987003084799999999999999999999999999999999999999999999999999999999998533174915903383068602447588396634482363334656000 q18
                      let q35 := q31 + q34
                      have q36 := HeckeWeil.Money.payScale 808170621437228850725514692650449502207999999999999999999999999999999999999999999999999999999999992853929077478020077806795943470783375616245760 100 (q28 + (q31 + q19 + q15 + q10))
                        (q28 + (q35 + q15 + q10)) q18 q33
                      have q37 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog q7 100)
                      have q38 := HeckeWeil.Money.payLeft _ _ _ q10 _
                        (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 _ q15 q35 q12
                        (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 _ _ q14 q12
                        (@HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 q12)))
                      let q39 := HeckeWeil.Money.scale 0 q12
                      let q40 := q39 + q14
                      have q41 := HeckeWeil.Money.payLeft _ _ _ q40 _
                        (@HeckeWeil.Money.payLeft 808170621437228850725514692650449502207999999999999999999999999999999999999999999999999999999999992853929077478020077806795943470783375616245760 q31 _ q34 q16 q17)
                      have q42 := HeckeWeil.Money.payRight _ _ _ q28 _ (HeckeWeil.Money.payLeft _ _ _ q10 _ q41)
                      let q43 := HeckeWeil.Money.scale 808170621437228850725514692650449502207999999999999999999999999999999999999999999999999999999999992853929077478020077806795943470783375616245760 q16
                      let q44 := q28 + (q43 + q34 + q40 + q10)
                      have q45 := HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 95
                        (q28 + (q35 + q40 + q10)) q44 q16 q42
                      have q46 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog q11 95)
                      have q47 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q28 _ q38) q45 q46
                      have q48 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q29 q36 q37) q47
                      have q49 := HeckeWeil.Money.payLeft _ _ _ q10 _
                        (@HeckeWeil.Money.payLeft 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999247782008155581060821767994049556144801710080000 _ _ q40 q18
                        (@HeckeWeil.Money.payRight 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999247782008155581060821767994049556144801710080000 _ q34 q43 q18
                        (@HeckeWeil.Money.payLeaf 80817062143722885072551469265044950220799999999999999999999999999999999999999999999999999999999999285392907747802007780679594347078337561624576000 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999247782008155581060821767994049556144801710080000 q18)))
                      let q50 := q43 + HeckeWeil.Money.scale 80817062143722885072551469265044950220799999999999999999999999999999999999999999999999999999999999285392907747802007780679594347078337561624576000 q18
                      let q51 := q50 + q40
                      have q52 := HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 10000 (q28 + (q51 + q10)) q44 q18
                        (HeckeWeil.Money.payRight _ _ _ q28 _ q49)
                      have q53 := HeckeWeil.Money.payRight _ _ _ q51 _
                        (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 q9 _ q6 q8
                        (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 _ _ _ q8
                        (@HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 q8)))
                      have q54 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q7 10000)
                      have q55 := HeckeWeil.Money.payLe _ _ _ _ _ _ q52 (HeckeWeil.Money.payRight _ _ _ q28 _ q53) q54
                      have q56 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                      have q57 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (Real.log
                        (HeckeWeil.Money.NormLemma.qp 1 0))) _ q56
                      have q58 := HeckeWeil.Money.payLeft _ _ _ q27 _ (HeckeWeil.Money.payLeft _ _ _ q22 _ q57)
                      let q59 := HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999849556401631116212164353598809911228960342016 q8
                      let q60 := q59 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log (Real.exp
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                      let q61 := q51 + (q6 + q60)
                      let q62 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q22
                      let q63 := q62 + q27
                      let q64 := q63 + q61
                      have q65 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q64 (q28 + q61) 1
                        (HeckeWeil.Money.payLeft _ _ _ q61 _ q58)
                      have q66 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                      have q67 := HeckeWeil.Money.payRight _ _ _
                        (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q21 _ q66)
                      have q68 := HeckeWeil.Money.payLeft _ _ _ q61 _ (HeckeWeil.Money.payLeft _ _ _ q27 _ q67)
                      have q69 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 1 q64
                        (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q21) + q27 + q61)
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q68
                      have q70 := HeckeWeil.Money.payLe _ _ _ _ _ _ q65 q69 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
                      have q71 := HeckeWeil.Money.stepLL _ _ _ q48 (HeckeWeil.Money.stepLL _ _ _ q55 q70)
                      have q72 := HeckeWeil.Money.payRight _ _ _ q51 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q60 _ q6 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q59 _
                        (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
                      have q73 := HeckeWeil.Money.payLe _ _ _ _ _ _ q68 (HeckeWeil.Money.payRight _ _ _ q63 _ q72) (@HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
                      have q74 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999925367910157432092439358827599634868790624256 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999925367910157432092439358827599634868790624256
                        (Real.log 1)
                      have q75 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999925367910157432092439358827599634868790624256 (Real.log
                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q74
                      have q76 := HeckeWeil.Money.payRight _ _ _ q62 _ (HeckeWeil.Money.payLeft _ _ _ q26 _ q75)
                      let q77 := q6 + (q59 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (Real.exp
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
                      let q78 := q51 + q77
                      have q79 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999925367910157432092439358827599634868790624256 _)
                        (HeckeWeil.Money.payLeft _ _ _ q78 _ q76) (HeckeWeil.Money.flipEq _ _ Real.log_one)
                      let q80 := HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999850735820314864184878717655199269737581248512
                        (Real.log 1) + HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999925367910157432092439358827599634868790624256 (Real.log (Real.log
                        (HeckeWeil.Money.NormLemma.qp 1 0))) + q26
                      have q81 := HeckeWeil.Money.payLeaf 0 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962389100407779053041088399702477807240085504000 q3
                      have q82 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q81
                      have q83 := HeckeWeil.Money.payRight _ _ _
                        (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q82
                      have q84 := HeckeWeil.Money.payLeft _ _ _ q78 _ (HeckeWeil.Money.payLeft _ _ _ q80 _ q83)
                      have q85 := HeckeWeil.Money.payLeft _ _ _ q77 _
                        (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962389100407779053041088399702477807240085504000 q40 _ q50 q13
                        (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962389100407779053041088399702477807240085504000 q14 _ q39 q13
                        (@HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962389100407779053041088399702477807240085504000 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962389100407779053041088399702477807240085504000 q13)))
                      let q86 := HeckeWeil.Money.scale 0 q3
                      let q87 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q86)
                      have q88 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                      have q89 := HeckeWeil.Money.DB.rpLog _ _ _ (HeckeWeil.Money.NormLemma.rr q3) q88
                      have q90 := HeckeWeil.Money.payLe _ _ _ _ _ _ q84 (HeckeWeil.Money.payRight _ _ _ (q87 + q80) _ q85) (HeckeWeil.Money.flipEq _ _ q89)
                      let q91 := HeckeWeil.Money.scale 0 q24
                      have q92 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008
                        (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                      have q93 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999850735820314864184878717655199269737581248512
                        (Real.log 1)) _ q92
                      have q94 := HeckeWeil.Money.payLeft _ _ _
                        (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 q23 + q91) _ q93
                      let q95 := q50 + (q39 + HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008000 q13)
                      let q96 := q95 + q77
                      have q97 := HeckeWeil.Money.payLeft _ _ _ q96 _ (HeckeWeil.Money.payRight _ _ _ q87 _ q94)
                      have q98 := HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 q24
                      have q99 := HeckeWeil.Money.payRight _ _ _
                        (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 q23) _ q98
                      have q100 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999850735820314864184878717655199269737581248512
                        (Real.log 1) + HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999925367910157432092439358827599634868790624256 (Real.log (Real.log
                        (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q99
                      have q101 := HeckeWeil.Money.payLeft _ _ _ q96 _ (HeckeWeil.Money.payRight _ _ _ q87 _ q100)
                      have q102 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999850735820314864184878717655199269737581248512
                        (Real.log 1) + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _
                        (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 _ _ q91 q23
                        (@HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 q23))
                      have q103 := HeckeWeil.Money.payLeft _ _ _ q96 _ (HeckeWeil.Money.payRight _ _ _ q87 _ q102)
                      have q112 := fun (q104 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q105 : HeckeWeil.Money.scale 10000 (Real.log
                        (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q107 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                        (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q104 :);
                        have q108 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _)))
                        (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) q105 :); have q111 := (fun (q106 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) =>
                        have q109 := (HeckeWeil.Money.stepTL _ _ _ q108 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _))
                        (@HeckeWeil.Money.payZero 10000 _) q106) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q107 q109) :) :); (HeckeWeil.Money.refuteLe _ _ q111 :)
                      have q113 := HeckeWeil.Money.protectCut _ q112 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                      have q114 := HeckeWeil.Money.DB.rpPos _ (Nat.cast u.t) (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                      have q115 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr (Nat.cast u.t))
                      have q116 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) q115
                      have q117 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) q116
                      have q118 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q7) q117
                      have q119 := HeckeWeil.Money.Translate.yes _ _ q118 (Param.r_eq u)
                      have q120 := HeckeWeil.Money.stepTL _ _ _ q114 (HeckeWeil.Money.flipEq _ _ q119)
                      have q121 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.d u))
                      have q122 := HeckeWeil.Money.Translate.rpowN (Param.X u) 10000
                      have q123 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q7) (HeckeWeil.Money.NormLemma.qp_nat 9999)
                      have q124 := HeckeWeil.Money.NormLemma.tr _ _ _ q123 (HeckeWeil.Money.NormLemma.rpnat q7 9999)
                      have q125 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q7 (Nat.cast (OfNat.ofNat (nat_lit 10000)))) _ q122 q124
                      have q126 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.r_eq _ _ _ _ q121 q125) (Param.d_real u)
                      have q127 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 10000 q120) (HeckeWeil.Money.flipEq _ _ q126)
                      have q128 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q113 q127)
                      have q129 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q97 q101) q103 (HeckeWeil.Money.flipEq _ _ q128)
                      have q130 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q73 q79) (HeckeWeil.Money.stepLL _ _ _ q90 q129)
                      have q131 := HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 (Real.log (Nat.cast u.t))
                      have q132 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 q4) _ q131
                      have q133 := HeckeWeil.Money.payLeft _ _ _ (q59 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (Real.exp
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q132
                      let q134 := HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999849556401631116212164353598809911228960342016 q23
                      let q135 := q87 + (HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999850735820314864184878717655199269737581248512
                        (Real.log 1) + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (q134 + q91))
                      have q136 := HeckeWeil.Money.payRight _ _ _ q135 _ (HeckeWeil.Money.payRight _ _ _ q95 _ q133)
                      have q137 := HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                      have q138 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999850735820314864184878717655199269737581248512
                        (Real.log 1)) _ q137
                      have q139 := HeckeWeil.Money.payLeft _ _ _ (q134 + q91) _ q138
                      have q140 := HeckeWeil.Money.payLeft _ _ _ q96 _ (HeckeWeil.Money.payRight _ _ _ q87 _ q139)
                      have q141 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 q4
                      have q142 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Nat.cast u.t))) _ q141
                      have q143 := HeckeWeil.Money.payLeft _ _ _ (q59 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (Real.exp
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q142
                      have q144 := HeckeWeil.Money.payRight _ _ _ q135 _ (HeckeWeil.Money.payRight _ _ _ q95 _ q143)
                      have q145 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                      have q146 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
                        (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                        (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                      have q147 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q146
                      have q148 := HeckeWeil.Money.NormLemma.tr _ _ _ q147 (@HeckeWeil.Money.NormLemma.ti1' _)
                      have q149 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q148
                      have q150 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q149) (HeckeWeil.Money.NormLemma.rr (Nat.cast u.t))
                      have q151 := HeckeWeil.Money.Translate.yes _ _ q150 (Param.t_big u)
                      have q152 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q151
                      have q153 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q152 q113)
                      have q154 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q136 q140) q144 (HeckeWeil.Money.flipEq _ _ q153)
                      have q155 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 (Real.log (Real.exp
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                      have q156 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 q4 + HeckeWeil.Money.scale 0 (Real.log (Nat.cast u.t))) _ (HeckeWeil.Money.payRight _ _ _ q59 _ q155)
                      have q157 := HeckeWeil.Money.payRight _ _ _ q135 _ (HeckeWeil.Money.payRight _ _ _ q95 _ q156)
                      have q158 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 q4) _ q131
                      have q159 := HeckeWeil.Money.payRight _ _ _ q95 _ (HeckeWeil.Money.payLeft _ _ _ q60 _ q158)
                      have q160 := HeckeWeil.Money.payLe _ _ _ _ _ _ q157 (HeckeWeil.Money.payRight _ _ _ q135 _ q159) (@HeckeWeil.Money.DB.logPosLe _ _ (@Real.exp_pos _) q151)
                      let q161 := HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 q4 + q5
                      let q162 := q161 + q60
                      have q163 := HeckeWeil.Money.payLeft _ _ _ q162 _
                        (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962389100407779053041088399702477807240085504000 q40 _ q50 q13
                        (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962389100407779053041088399702477807240085504000 q14 _ q39 q13
                        (@HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962389100407779053041088399702477807240085504000 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962389100407779053041088399702477807240085504000 q13)))
                      have q164 := HeckeWeil.Money.payLeft _ _ _ q162 _
                        (@HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962389100407779053041088399702477807240085504000 q50 _ q40 q18
                        (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962389100407779053041088399702477807240085504000 _ q19 q43 q18
                        (@HeckeWeil.Money.payLeaf 80817062143722885072551469265044950220799999999999999999999999999999999999999999999999999999999999285392907747802007780679594347078337561624576000 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962389100407779053041088399702477807240085504000 q18)))
                      have q165 := HeckeWeil.Money.DB.logPosLe _ _ q114 (HeckeWeil.Money.flipEq _ _ q119)
                      have q166 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q135 _ q163) (HeckeWeil.Money.payRight _ _ _ q135 _ q164) q165
                      have q167 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 q8
                      have q168 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log (Real.exp
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q167
                      let q169 := q43 + q19
                      let q170 := q169 + q40
                      have q171 := HeckeWeil.Money.payRight _ _ _ q170 _ (HeckeWeil.Money.payRight _ _ _ q161 _ q168)
                      let q172 := q161 + q9
                      let q173 := q170 + q172
                      have q174 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999850735820314864184878717655199269737581248512
                        (Real.log 1) + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payRight _ _ _ q134 _ q98)
                      have q175 := HeckeWeil.Money.payLeft _ _ _ q173 _ (HeckeWeil.Money.payRight _ _ _ q87 _ q174)
                      have q176 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.DB.evenPos _ 10000 q120) (HeckeWeil.Money.flipEq _ _ q126)
                      have q177 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q135 _ q171) q175 q176
                      have q178 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q154 q160) (HeckeWeil.Money.stepLL _ _ _ q166 q177)
                      have q179 := HeckeWeil.Money.payLeaf 0 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962389100407779053041088399702477807240085502267 q3
                      have q180 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q179
                      have q181 := HeckeWeil.Money.payRight _ _ _
                        (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q180
                      have q182 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999850735820314864184878717655199269737581248512
                        (Real.log 1) + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (q134 + q25)) _ q181
                      have q183 := HeckeWeil.Money.payLt _ _ _ _ _ _
                        (@HeckeWeil.Money.payZero 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962389100407779053041088399702477807240085502267 _)
                        (HeckeWeil.Money.payLeft _ _ _ q173 _ q182) (HeckeWeil.Money.DB.mulPP _ _ q152 q113)
                      let q184 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962389100407779053041088399702477807240085502267 q3
                      let q185 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q184
                      have q186 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999850735820314864184878717655199269737581248512
                        (Real.log 1) + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _
                        (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 _ q134 q25 q23
                        (@HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 q23))
                      have q187 := HeckeWeil.Money.payLeft _ _ _ q173 _ (HeckeWeil.Money.payRight _ _ _ q185 _ q186)
                      have q188 := HeckeWeil.Money.payRight _ _ _ q169 _
                        (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 q39 _ q14 q12
                        (@HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 q12))
                      have q189 := HeckeWeil.Money.payRight _ _ _ (q185 + (HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999850735820314864184878717655199269737581248512
                        (Real.log 1) + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q26)) _ (HeckeWeil.Money.payLeft _ _ _ q172 _ q188)
                      have q190 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q7) (HeckeWeil.Money.NormLemma.qp_nat 99)
                      have q191 := HeckeWeil.Money.NormLemma.tr _ _ _ q190 (HeckeWeil.Money.NormLemma.rpnat q7 99)
                      have q192 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q7 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X u) 100) q191
                      have q193 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q192 (HeckeWeil.Money.NormLemma.qp_nat 94)
                      have q194 := HeckeWeil.Money.NormLemma.tr _ _ _ q193 (HeckeWeil.Money.NormLemma.rpnat q11 94)
                      have q195 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (Param.X u ^ OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 95))) :) _ (HeckeWeil.Money.Translate.rpowN (Param.P u) 95) q194
                      have q196 := HeckeWeil.Money.NormLemma.co Real.log _ _ (HeckeWeil.Money.NormLemma.qp_nat 1)
                      have q197 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q121 q196
                      have q198 := HeckeWeil.Money.NormLemma.ticomm (Nat.cast (Param.d u)) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                      have q199 := HeckeWeil.Money.Translate.r_le _ _ _ _ q195 (HeckeWeil.Money.NormLemma.tr _ _ _ q197 q198)
                      let q203 := q169 + q15
                      let q204 := q203 + q172
                      have q205 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q74
                      have q206 := HeckeWeil.Money.payRight _ _ _ q185 _ (HeckeWeil.Money.payLeft _ _ _ q26 _ q205)
                      let q207 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999925367910157432092439358827599634868790624256 (Real.log 1) + HeckeWeil.Money.scale 0
                        (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q26
                      have q208 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999925367910157432092439358827599634868790624256
                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                      have q209 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1) _ q208
                      have q210 := HeckeWeil.Money.payLeft _ _ _ q207 _ (HeckeWeil.Money.payLeft _ _ _ q184 _ q209)
                      let q211 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999926218616074734438598017264118214289319264256
                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q184
                      have q212 := HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999925367910157432092439358827599634868790624256 1 (q185 + q207 + q204)
                        (q211 + q207 + q204) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q204 _ q210)
                      have q213 := HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999925367910157432092439358827599634868790624256 (Real.log (Real.log
                        (HeckeWeil.Money.NormLemma.qp 1 0)))
                      have q214 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999925367910157432092439358827599634868790624256
                        (Real.log 1)) _ q213
                      have q215 := HeckeWeil.Money.payRight _ _ _ q211 _ (HeckeWeil.Money.payLeft _ _ _ q26 _ q214)
                      have q216 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q212 (HeckeWeil.Money.payLeft _ _ _ q204 _ q215)
                      have q217 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                      let q219 := HeckeWeil.Money.scale 100 q18
                      let q221 := HeckeWeil.Money.scale 95 q16
                      let q223 := HeckeWeil.Money.scale 10000 q18
                      let q227 := Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q24
                      let q235 := HeckeWeil.Money.scale 1931000 q13
                      let q236 := q235 + HeckeWeil.Money.scale 3862 q8
                      let q237 := HeckeWeil.Money.scale 3862 q12 + q236
                      let q238 := HeckeWeil.Money.scale 3862 q24
                      have q239 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 38620000 q18) _ (HeckeWeil.Money.payLeaf 0 366890 q16)
                      have q240 := HeckeWeil.Money.payLeft _ _ _ q237 _ (HeckeWeil.Money.payRight _ _ _ q238 _ q239)
                      let q241 := HeckeWeil.Money.scale 1931000 q3
                      let q242 := HeckeWeil.Money.scale 13862 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q241
                      let q243 := HeckeWeil.Money.scale 3862 q23
                      let q244 := HeckeWeil.Money.scale 3862 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q243
                      let q245 := HeckeWeil.Money.scale 3862 (Real.log 1) + q244
                      let q246 := HeckeWeil.Money.scale 6931 1 + q242 + q245
                      have q247 := HeckeWeil.Money.payLeft _ _ _ q237 _ (@HeckeWeil.Money.payRight 36689000 _ _ q238 q18 (@HeckeWeil.Money.payRight 36689000 _ _ q31 q18 (@HeckeWeil.Money.payLeaf 38620000 36689000 q18)))
                      let q248 := q238 + (q31 + HeckeWeil.Money.scale 75309000 q18)
                      have q249 := HeckeWeil.Money.payScale 366890 100 (q246 + (q238 + (q31 + HeckeWeil.Money.scale 38620000 q18) + q237)) (q246 + (q248 + q237)) q18 (HeckeWeil.Money.payRight _ _ _ q246 _ q247)
                      have q251 := HeckeWeil.Money.payRight _ _ _ q246 _ (@HeckeWeil.Money.payRight 3862 _ q237 q248 q12 (@HeckeWeil.Money.payLeft 3862 q39 _ q236 q12 (@HeckeWeil.Money.payLeaf 0 3862 q12)))
                      let q252 := q39 + q236
                      have q253 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 75309000 q18) _ (HeckeWeil.Money.payLeaf 0 366890 q16)
                      have q254 := HeckeWeil.Money.payLeft _ _ _ q252 _ (HeckeWeil.Money.payRight _ _ _ q238 _ q253)
                      let q255 := HeckeWeil.Money.scale 366890 q16
                      let q256 := q246 + (q238 + (q255 + HeckeWeil.Money.scale 75309000 q18) + q252)
                      have q257 := HeckeWeil.Money.payScale 3862 95 (q246 + (q248 + q252)) q256 q16 (HeckeWeil.Money.payRight _ _ _ q246 _ q254)
                      have q259 := HeckeWeil.Money.payLeft _ _ _ q252 _ (@HeckeWeil.Money.payRight 38620000 _ _ q238 q18 (@HeckeWeil.Money.payRight 38620000 _ _ q255 q18 (@HeckeWeil.Money.payLeaf 36689000 38620000 q18)))
                      let q260 := q255 + HeckeWeil.Money.scale 36689000 q18
                      let q261 := q238 + q260
                      have q262 := HeckeWeil.Money.payScale 3862 10000 (q246 + (q261 + q252)) q256 q18 (HeckeWeil.Money.payRight _ _ _ q246 _ q259)
                      have q263 := HeckeWeil.Money.payRight _ _ _ q261 _ (@HeckeWeil.Money.payRight 3862 q236 _ q39 q8 (@HeckeWeil.Money.payRight 3862 _ _ q235 q8 (@HeckeWeil.Money.payLeaf 3862 3862 q8)))
                      let q266 := q39 + (q235 + HeckeWeil.Money.scale 7724 q8)
                      let q267 := q261 + q266
                      have q268 := HeckeWeil.Money.payLeft _ _ _ q244 _ (HeckeWeil.Money.payLeaf 3862 3862 (Real.log 1))
                      have q269 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1 + q242) _ q268
                      let q271 := HeckeWeil.Money.scale 7724 (Real.log 1) + q244
                      have q272 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 13862 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 1931000 q3)
                      have q273 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1) _ q272
                      have q274 := HeckeWeil.Money.payLeft _ _ _ q267 _ (HeckeWeil.Money.payLeft _ _ _ q271 _ q273)
                      have q275 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7724 q8) _ (HeckeWeil.Money.payLeaf 1931000 1931000 q13)
                      have q276 := HeckeWeil.Money.payRight _ _ _ q261 _ (HeckeWeil.Money.payRight _ _ _ q39 _ q275)
                      let q277 := HeckeWeil.Money.scale 13862 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q86
                      let q278 := HeckeWeil.Money.scale 6931 1 + q277
                      let q279 := q278 + q271
                      have q281 := HeckeWeil.Money.payLeaf 0 3862 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                      have q282 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7724 (Real.log 1)) _ (HeckeWeil.Money.payLeft _ _ _ q243 _ q281)
                      let q283 := q91 + q260
                      let q284 := q283 + (q39 + (HeckeWeil.Money.scale 3862000 q13 + HeckeWeil.Money.scale 7724 q8))
                      have q285 := HeckeWeil.Money.payLeft _ _ _ q284 _ (HeckeWeil.Money.payRight _ _ _ q278 _ q282)
                      have q286 := HeckeWeil.Money.payLeft _ _ _ q260 _ (HeckeWeil.Money.payLeaf 0 3862 q24)
                      have q287 := HeckeWeil.Money.payLeft _ _ _ (q39 + (HeckeWeil.Money.scale 3862000 q13 + HeckeWeil.Money.scale 7724 q8)) _ q286
                      have q288 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q285 (HeckeWeil.Money.payRight _ _ _ q279 _ q287)
                      have q289 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeaf 3862 3862 q23)
                      have q290 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7724 (Real.log 1)) _ q289
                      have q291 := HeckeWeil.Money.payLeft _ _ _ q284 _ (HeckeWeil.Money.payRight _ _ _ q278 _ q290)
                      have q294 := HeckeWeil.Money.payLeft _ _ _ q277 _ (HeckeWeil.Money.payLeaf 0 6931 1)
                      let q295 := HeckeWeil.Money.scale 7724 (Real.log 1) + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 7724 q23)
                      have q296 := HeckeWeil.Money.payLeft _ _ _ q284 _ (HeckeWeil.Money.payLeft _ _ _ q295 _ q294)
                      let q297 := HeckeWeil.Money.scale 0 1 + q277
                      let q298 := q297 + q295 + q284
                      have q299 := HeckeWeil.Money.payScale 1 6931 q298 (q278 + q295 + q284) 1 q296
                      have q300 := HeckeWeil.Money.payLeaf 13862 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                      have q301 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payLeft _ _ _ q86 _ q300)
                      have q302 := HeckeWeil.Money.payLeft _ _ _ q284 _ (HeckeWeil.Money.payLeft _ _ _ q295 _ q301)
                      let q303 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 23862 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q86)
                      let q304 := q303 + q295
                      have q305 := HeckeWeil.Money.payScale 1 10000 q298 (q304 + q284) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q302
                      have q306 := HeckeWeil.Money.payLeft _ _ _ q266 _ (@HeckeWeil.Money.payRight 1931000 q260 _ q91 q18 (@HeckeWeil.Money.payRight 1931000 _ _ q255 q18 (@HeckeWeil.Money.payLeaf 36689000 1931000 q18)))
                      let q308 := q255 + HeckeWeil.Money.scale 38620000 q18
                      have q309 := HeckeWeil.Money.payRight _ _ _ (q91 + q308) _ (@HeckeWeil.Money.payRight 3862 q236 _ q39 q8 (@HeckeWeil.Money.payRight 3862 _ _ q235 q8 (@HeckeWeil.Money.payLeaf 3862 3862 q8)))
                      let q312 := q238 + q308
                      let q313 := q312 + q252
                      have q314 := HeckeWeil.Money.payLeft _ _ _ q313 _ (@HeckeWeil.Money.payLeft 1931000 q303 _ q295 q3 (@HeckeWeil.Money.payRight 1931000 _ _ _ q3 (@HeckeWeil.Money.payRight 1931000 q86 q241 _ q3
                        (HeckeWeil.Money.payLeaf 0 1931000 q3))))
                      have q316 := HeckeWeil.Money.payRight _ _ _ q312 _ (@HeckeWeil.Money.payLeft 3862 q39 _ q236 q12 (@HeckeWeil.Money.payLeaf 0 3862 q12))
                      let q317 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 23862 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q241)
                      let q318 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q243
                      have q319 := HeckeWeil.Money.payRight _ _ _ (q317 + (HeckeWeil.Money.scale 7724 (Real.log 1) + q318)) _ q316
                      let q321 := HeckeWeil.Money.scale 3862 (Real.log 1) + q318
                      have q322 := HeckeWeil.Money.payLeaf 23862 3862 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                      have q323 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payLeft _ _ _ q241 _ q322)
                      let q324 := q312 + q237
                      have q325 := HeckeWeil.Money.payLeft _ _ _ q324 _ (HeckeWeil.Money.payLeft _ _ _ q321 _ q323)
                      let q326 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q241)
                      have q327 := HeckeWeil.Money.payScale 3862 1 (q317 + q321 + q324) (q326 + q321 + q324) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q325
                      have q328 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q327 (@HeckeWeil.Money.payLeft 3862 _ _ q324 _ (@HeckeWeil.Money.payRight 3862 q321 q245 q326 _ (@HeckeWeil.Money.payRight 3862 q318 q244 _ _
                        (HeckeWeil.Money.payLeft _ _ _ q243 _ q281))))
                      have q330 := HeckeWeil.Money.payLeaf 13862 13862 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                      have q331 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payLeft _ _ _ q241 _ q330)
                      have q332 := HeckeWeil.Money.payLeft _ _ _ q324 _ (HeckeWeil.Money.payLeft _ _ _ q245 _ q331)
                      have q333 := HeckeWeil.Money.payScale 6931 2 (HeckeWeil.Money.scale 0 1 + q242 + q245 + q324) (q326 + q245 + q324) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q332
                      have q338 := fun (q218 : q16 = q219) (q220 : q12 = q221) (q222 : q8 = q223) (q224 : Real.log 1 = 0) (q225 : q13 = q3) (q226 : q23 = q227) (q228 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log
                        (HeckeWeil.Money.NormLemma.qp 1 0))) (q229 : q13 ≤ q18) (q230 : q8 ≤ q24) (q231 : 0 < q3) (q232 : q23 < q12) (q233 : Real.log 1 ≤ HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log
                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) => have q250 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q246 _ q240) q249 (HeckeWeil.Money.weakenEq _ _ q218) :);
                        have q258 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q251 q257 (HeckeWeil.Money.weakenEq _ _ q220) :); have q264 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q262 (HeckeWeil.Money.payRight _ _ _ q246 _ q263)
                        (HeckeWeil.Money.flipEq _ _ q222) :); have q265 := (HeckeWeil.Money.stepLL _ _ _ q250 (HeckeWeil.Money.stepLL _ _ _ q258 q264) :); have q270 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 3862 _)
                        (HeckeWeil.Money.payLeft _ _ _ q267 _ q269) (HeckeWeil.Money.flipEq _ _ q224) :); have q280 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q274 (HeckeWeil.Money.payRight _ _ _ q279 _ q276)
                        (HeckeWeil.Money.flipEq _ _ q225) :); have q292 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q288 q291 (HeckeWeil.Money.flipEq _ _ q226) :); have q293 := (HeckeWeil.Money.stepLL _ _ _ q270
                        (HeckeWeil.Money.stepLL _ _ _ q280 q292) :); have q307 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1931000 _ q284 q304 q13 (@HeckeWeil.Money.payRight 1931000 q266 _ q283 q13
                        (HeckeWeil.Money.payRight _ _ _ q39 _ q275))) (HeckeWeil.Money.payRight _ _ _ q304 _ q306) q229 :); have q310 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q304 _ q309)
                        (@HeckeWeil.Money.payRight 3862 _ _ q304 q24 (@HeckeWeil.Money.payLeft 3862 _ _ q252 q24 (@HeckeWeil.Money.payLeft 3862 q91 q238 q308 q24 (HeckeWeil.Money.payLeaf 0 3862 q24)))) q230 :);
                        have q311 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q299 q305 q228) (HeckeWeil.Money.stepLL _ _ _ q307 q310) :); have q315 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                        (@HeckeWeil.Money.payZero 1931000 _) q314 q231 :); have q320 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 3862 _ _ q313 q23 (@HeckeWeil.Money.payRight 3862 _ q295 _ q23 q290)) q319 q232 :);
                        have q329 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 3862 _ _ _ _ (@HeckeWeil.Money.payRight 3862 _ _ q317 _ (@HeckeWeil.Money.payLeft 3862 _ _ q318 _ (HeckeWeil.Money.payLeaf 3862 3862
                        (Real.log 1))))) q328 q233 :); have q337 := (fun (q234 : HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) => have q334 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q333
                        (@HeckeWeil.Money.payLeft 6931 _ q246 q324 _ (@HeckeWeil.Money.payLeft 6931 _ _ q245 _ (@HeckeWeil.Money.payLeft 6931 _ _ q242 _ (HeckeWeil.Money.payLeaf 0 6931 1)))) q234 :);
                        have q335 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepTT _ _ _ q315 q320) (HeckeWeil.Money.stepLL _ _ _ q329 q334) :); have q336 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q265 q293)
                        (HeckeWeil.Money.stepTT _ _ _ q311 q335) :); (HeckeWeil.Money.crash _ q336 :) :); (HeckeWeil.Money.refuteLe _ _ q337 :)
                      let q352 := HeckeWeil.Money.scale 965500 q13
                      let q353 := q352 + HeckeWeil.Money.scale 1931 q8
                      let q354 := HeckeWeil.Money.scale 1931 q12 + q353
                      let q355 := HeckeWeil.Money.scale 1931 q24
                      have q356 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 19310000 q18) _ (HeckeWeil.Money.payLeaf 0 183445 q16)
                      have q357 := HeckeWeil.Money.payLeft _ _ _ q354 _ (HeckeWeil.Money.payRight _ _ _ q355 _ q356)
                      let q358 := HeckeWeil.Money.scale 965500 q3
                      let q359 := HeckeWeil.Money.scale 13862 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q358
                      let q360 := HeckeWeil.Money.scale 1931 q23
                      let q361 := HeckeWeil.Money.scale 1931 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q360
                      let q362 := HeckeWeil.Money.scale 1931 (Real.log 1) + q361
                      let q363 := HeckeWeil.Money.scale 6931 1 + q359 + q362
                      have q364 := HeckeWeil.Money.payLeft _ _ _ q354 _ (@HeckeWeil.Money.payRight 18344500 _ _ q355 q18 (@HeckeWeil.Money.payRight 18344500 _ _ q31 q18 (@HeckeWeil.Money.payLeaf 19310000 18344500 q18)))
                      let q365 := q355 + (q31 + HeckeWeil.Money.scale 37654500 q18)
                      have q366 := HeckeWeil.Money.payScale 183445 100 (q363 + (q355 + (q31 + HeckeWeil.Money.scale 19310000 q18) + q354)) (q363 + (q365 + q354)) q18 (HeckeWeil.Money.payRight _ _ _ q363 _ q364)
                      have q368 := HeckeWeil.Money.payRight _ _ _ q363 _ (@HeckeWeil.Money.payRight 1931 _ q354 q365 q12 (@HeckeWeil.Money.payLeft 1931 q39 _ q353 q12 (@HeckeWeil.Money.payLeaf 0 1931 q12)))
                      let q369 := q39 + q353
                      have q370 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 37654500 q18) _ (HeckeWeil.Money.payLeaf 0 183445 q16)
                      have q371 := HeckeWeil.Money.payLeft _ _ _ q369 _ (HeckeWeil.Money.payRight _ _ _ q355 _ q370)
                      let q372 := HeckeWeil.Money.scale 183445 q16
                      let q373 := q363 + (q355 + (q372 + HeckeWeil.Money.scale 37654500 q18) + q369)
                      have q374 := HeckeWeil.Money.payScale 1931 95 (q363 + (q365 + q369)) q373 q16 (HeckeWeil.Money.payRight _ _ _ q363 _ q371)
                      have q376 := HeckeWeil.Money.payLeft _ _ _ q369 _ (@HeckeWeil.Money.payRight 19310000 _ _ q355 q18 (@HeckeWeil.Money.payRight 19310000 _ _ q372 q18 (@HeckeWeil.Money.payLeaf 18344500 19310000 q18)))
                      let q377 := q372 + HeckeWeil.Money.scale 18344500 q18
                      let q378 := q355 + q377
                      have q379 := HeckeWeil.Money.payScale 1931 10000 (q363 + (q378 + q369)) q373 q18 (HeckeWeil.Money.payRight _ _ _ q363 _ q376)
                      have q380 := HeckeWeil.Money.payRight _ _ _ q378 _ (@HeckeWeil.Money.payRight 1931 q353 _ q39 q8 (@HeckeWeil.Money.payRight 1931 _ _ q352 q8 (@HeckeWeil.Money.payLeaf 1931 1931 q8)))
                      let q383 := q39 + (q352 + HeckeWeil.Money.scale 3862 q8)
                      let q384 := q378 + q383
                      have q385 := HeckeWeil.Money.payLeft _ _ _ q361 _ (HeckeWeil.Money.payLeaf 1931 1931 (Real.log 1))
                      have q386 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1 + q359) _ q385
                      have q388 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 13862 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 965500 q3)
                      have q389 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1) _ q388
                      let q390 := HeckeWeil.Money.scale 3862 (Real.log 1) + q361
                      have q391 := HeckeWeil.Money.payLeft _ _ _ q384 _ (HeckeWeil.Money.payLeft _ _ _ q390 _ q389)
                      have q392 := HeckeWeil.Money.payRight _ _ _ q378 _ (@HeckeWeil.Money.payRight 965500 _ q236 q39 q13 (@HeckeWeil.Money.payLeft 965500 q352 q235 _ q13 (@HeckeWeil.Money.payLeaf 965500 965500 q13)))
                      let q393 := q278 + q390
                      have q395 := HeckeWeil.Money.payLeaf 0 1931 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                      have q396 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3862 (Real.log 1)) _ (HeckeWeil.Money.payLeft _ _ _ q360 _ q395)
                      let q397 := q91 + q377
                      let q398 := q397 + q252
                      have q399 := HeckeWeil.Money.payLeft _ _ _ q398 _ (HeckeWeil.Money.payRight _ _ _ q278 _ q396)
                      have q400 := HeckeWeil.Money.payLeft _ _ _ q377 _ (HeckeWeil.Money.payLeaf 0 1931 q24)
                      have q401 := HeckeWeil.Money.payRight _ _ _ q393 _ (HeckeWeil.Money.payLeft _ _ _ q252 _ q400)
                      have q402 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeaf 1931 1931 q23)
                      have q403 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3862 (Real.log 1)) _ q402
                      have q404 := HeckeWeil.Money.payLeft _ _ _ q398 _ (HeckeWeil.Money.payRight _ _ _ q278 _ q403)
                      have q408 := HeckeWeil.Money.payRight _ _ _ q397 _ (@HeckeWeil.Money.payRight 965500 _ q236 q39 q13 (@HeckeWeil.Money.payLeft 965500 q352 q235 _ q13 (@HeckeWeil.Money.payLeaf 965500 965500 q13)))
                      let q409 := q303 + q321
                      have q410 := HeckeWeil.Money.payLeft _ _ _ q383 _ (@HeckeWeil.Money.payRight 965500 q377 _ q91 q18 (@HeckeWeil.Money.payRight 965500 _ _ q372 q18 (@HeckeWeil.Money.payLeaf 18344500 965500 q18)))
                      let q412 := q372 + HeckeWeil.Money.scale 19310000 q18
                      have q413 := HeckeWeil.Money.payRight _ _ _ (q91 + q412) _ (@HeckeWeil.Money.payRight 1931 q353 _ q39 q8 (@HeckeWeil.Money.payRight 1931 _ _ q352 q8 (@HeckeWeil.Money.payLeaf 1931 1931 q8)))
                      let q416 := q355 + q412
                      let q417 := q416 + q369
                      have q418 := HeckeWeil.Money.payLeft _ _ _ q417 _ (@HeckeWeil.Money.payLeft 965500 q303 _ q321 q3 (@HeckeWeil.Money.payRight 965500 _ _ _ q3 (@HeckeWeil.Money.payRight 965500 q86 q358 _ q3
                        (HeckeWeil.Money.payLeaf 0 965500 q3))))
                      have q420 := HeckeWeil.Money.payRight _ _ _ q416 _ (@HeckeWeil.Money.payLeft 1931 q39 _ q353 q12 (@HeckeWeil.Money.payLeaf 0 1931 q12))
                      let q421 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 23862 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q358)
                      let q422 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q360
                      have q423 := HeckeWeil.Money.payRight _ _ _ (q421 + (HeckeWeil.Money.scale 3862 (Real.log 1) + q422)) _ q420
                      let q425 := q416 + q354
                      let q426 := HeckeWeil.Money.scale 1931 (Real.log 1) + q422
                      have q427 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payLeft _ _ _ q358 _ q322)
                      have q428 := HeckeWeil.Money.payLeft _ _ _ q425 _ (HeckeWeil.Money.payLeft _ _ _ q426 _ q427)
                      let q429 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q358)
                      have q430 := HeckeWeil.Money.payScale 1931 2 (q421 + q426 + q425) (q429 + q426 + q425) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q428
                      have q431 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q430 (@HeckeWeil.Money.payLeft 1931 _ _ q425 _ (@HeckeWeil.Money.payRight 1931 q426 q362 q429 _ (@HeckeWeil.Money.payRight 1931 q422 q361 _ _
                        (HeckeWeil.Money.payLeft _ _ _ q360 _ q395))))
                      have q433 := HeckeWeil.Money.payLeft _ _ _ q425 _ (@HeckeWeil.Money.payLeft 13862 _ q429 q362 _ (@HeckeWeil.Money.payRight 13862 q359 _ _ _ (@HeckeWeil.Money.payLeft 13862 _ _ q358 _ q330)))
                      have q434 := HeckeWeil.Money.payScale 6931 2 (HeckeWeil.Money.scale 0 1 + q359 + q362 + q425) (q429 + q362 + q425) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q433
                      have q439 := fun (q339 : q16 = q219) (q340 : q12 = q221) (q341 : q8 = q223) (q342 : Real.log 1 = 0) (q343 : q13 = q3) (q344 : q23 = q227) (q345 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log
                        (HeckeWeil.Money.NormLemma.qp 1 0))) (q346 : q13 ≤ q18) (q347 : q8 ≤ q24) (q348 : 0 < q3) (q349 : q23 < q12) (q350 : Real.log 1 < HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log
                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) => have q367 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q363 _ q357) q366 (HeckeWeil.Money.weakenEq _ _ q339) :);
                        have q375 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q368 q374 (HeckeWeil.Money.weakenEq _ _ q340) :); have q381 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q379 (HeckeWeil.Money.payRight _ _ _ q363 _ q380)
                        (HeckeWeil.Money.flipEq _ _ q341) :); have q382 := (HeckeWeil.Money.stepLL _ _ _ q367 (HeckeWeil.Money.stepLL _ _ _ q375 q381) :); have q387 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 1931 _)
                        (HeckeWeil.Money.payLeft _ _ _ q384 _ q386) (HeckeWeil.Money.flipEq _ _ q342) :); have q394 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q391 (HeckeWeil.Money.payRight _ _ _ q393 _ q392)
                        (HeckeWeil.Money.flipEq _ _ q343) :); have q405 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q399 q401) q404 (HeckeWeil.Money.flipEq _ _ q344) :);
                        have q406 := (HeckeWeil.Money.stepLL _ _ _ q387 (HeckeWeil.Money.stepLL _ _ _ q394 q405) :); have q407 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 6931 _ _ _
                        (@HeckeWeil.Money.payLeft 6931 _ _ q398 _ (@HeckeWeil.Money.payLeft 6931 q297 q278 q321 _ q294))) (@HeckeWeil.Money.payScale 1 10000 _ _ _ (@HeckeWeil.Money.payLeft 10000 _ _ q398 _
                        (@HeckeWeil.Money.payLeft 10000 q297 q303 q321 _ q301))) q345 :); have q411 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q409 _ q408) (HeckeWeil.Money.payRight _ _ _ q409 _ q410) q346 :);
                        have q414 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q409 _ q413) (@HeckeWeil.Money.payRight 1931 _ _ q409 q24 (@HeckeWeil.Money.payLeft 1931 _ _ q369 q24
                        (@HeckeWeil.Money.payLeft 1931 q91 q355 q412 q24 (HeckeWeil.Money.payLeaf 0 1931 q24)))) q347 :); have q415 := (HeckeWeil.Money.stepTL _ _ _ q407 (HeckeWeil.Money.stepLL _ _ _ q411 q414) :);
                        have q419 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payZero 965500 _) q418 q348 :); have q424 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1931 _ _ q417 q23
                        (@HeckeWeil.Money.payRight 1931 _ q321 _ q23 q403)) q423 q349 :); have q432 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1931 _ _ _ _ (@HeckeWeil.Money.payRight 1931 _ _ q421 _
                        (@HeckeWeil.Money.payLeft 1931 _ _ q422 _ (HeckeWeil.Money.payLeaf 1931 1931 (Real.log 1))))) q431 q350 :); have q438 := (fun (q351 : HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) =>
                        have q435 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q434 (@HeckeWeil.Money.payLeft 6931 _ q363 q425 _ (@HeckeWeil.Money.payLeft 6931 _ _ q362 _ (@HeckeWeil.Money.payLeft 6931 _ _ q359 _
                        (HeckeWeil.Money.payLeaf 0 6931 1)))) q351 :); have q436 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTT _ _ _ q419 q424) (HeckeWeil.Money.stepTT _ _ _ q432 q435) :);
                        have q437 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q382 q406) (HeckeWeil.Money.stepTT _ _ _ q415 q436) :); (HeckeWeil.Money.crash _ q437 :) :); (HeckeWeil.Money.refuteLt _ _ q438 :)
                      let q453 := HeckeWeil.Money.scale 4431000 q13
                      let q454 := q453 + HeckeWeil.Money.scale 8862 q8
                      let q455 := HeckeWeil.Money.scale 8862 q12 + q454
                      let q456 := HeckeWeil.Money.scale 8862 q24
                      have q457 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 88620000 q18) _ (HeckeWeil.Money.payLeaf 0 841890 q16)
                      have q458 := HeckeWeil.Money.payLeft _ _ _ q455 _ (HeckeWeil.Money.payRight _ _ _ q456 _ q457)
                      let q459 := HeckeWeil.Money.scale 4431000 q3
                      let q460 := HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q459
                      let q461 := HeckeWeil.Money.scale 8862 q23
                      let q462 := HeckeWeil.Money.scale 8862 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q461
                      let q463 := HeckeWeil.Money.scale 8862 (Real.log 1) + q462
                      let q464 := HeckeWeil.Money.scale 6931 1 + q460 + q463
                      have q465 := HeckeWeil.Money.payLeft _ _ _ q455 _ (@HeckeWeil.Money.payRight 84189000 _ _ q456 q18 (@HeckeWeil.Money.payRight 84189000 _ _ q31 q18 (@HeckeWeil.Money.payLeaf 88620000 84189000 q18)))
                      let q466 := q456 + (q31 + HeckeWeil.Money.scale 172809000 q18)
                      have q467 := HeckeWeil.Money.payScale 841890 100 (q464 + (q456 + (q31 + HeckeWeil.Money.scale 88620000 q18) + q455)) (q464 + (q466 + q455)) q18 (HeckeWeil.Money.payRight _ _ _ q464 _ q465)
                      have q469 := HeckeWeil.Money.payRight _ _ _ q464 _ (@HeckeWeil.Money.payRight 8862 _ q455 q466 q12 (@HeckeWeil.Money.payLeft 8862 q39 _ q454 q12 (@HeckeWeil.Money.payLeaf 0 8862 q12)))
                      let q470 := q39 + q454
                      have q471 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 172809000 q18) _ (HeckeWeil.Money.payLeaf 0 841890 q16)
                      have q472 := HeckeWeil.Money.payLeft _ _ _ q470 _ (HeckeWeil.Money.payRight _ _ _ q456 _ q471)
                      let q473 := HeckeWeil.Money.scale 841890 q16
                      let q474 := q464 + (q456 + (q473 + HeckeWeil.Money.scale 172809000 q18) + q470)
                      have q475 := HeckeWeil.Money.payScale 8862 95 (q464 + (q466 + q470)) q474 q16 (HeckeWeil.Money.payRight _ _ _ q464 _ q472)
                      have q477 := HeckeWeil.Money.payLeft _ _ _ q470 _ (@HeckeWeil.Money.payRight 88620000 _ _ q456 q18 (@HeckeWeil.Money.payRight 88620000 _ _ q473 q18 (@HeckeWeil.Money.payLeaf 84189000 88620000 q18)))
                      let q478 := q473 + HeckeWeil.Money.scale 84189000 q18
                      let q479 := q456 + q478
                      have q480 := HeckeWeil.Money.payScale 8862 10000 (q464 + (q479 + q470)) q474 q18 (HeckeWeil.Money.payRight _ _ _ q464 _ q477)
                      have q481 := HeckeWeil.Money.payRight _ _ _ q479 _ (@HeckeWeil.Money.payRight 8862 q454 _ q39 q8 (@HeckeWeil.Money.payRight 8862 _ _ q453 q8 (@HeckeWeil.Money.payLeaf 8862 8862 q8)))
                      let q484 := q39 + (q453 + HeckeWeil.Money.scale 17724 q8)
                      let q485 := q479 + q484
                      have q486 := HeckeWeil.Money.payLeft _ _ _ q462 _ (HeckeWeil.Money.payLeaf 8862 8862 (Real.log 1))
                      have q487 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1 + q460) _ q486
                      let q489 := HeckeWeil.Money.scale 17724 (Real.log 1) + q462
                      have q490 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 4431000 q3)
                      have q491 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1) _ q490
                      have q492 := HeckeWeil.Money.payLeft _ _ _ q485 _ (HeckeWeil.Money.payLeft _ _ _ q489 _ q491)
                      have q493 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 17724 q8) _ (HeckeWeil.Money.payLeaf 4431000 4431000 q13)
                      have q494 := HeckeWeil.Money.payRight _ _ _ q479 _ (HeckeWeil.Money.payRight _ _ _ q39 _ q493)
                      let q495 := HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q86
                      let q496 := HeckeWeil.Money.scale 6931 1 + q495
                      let q497 := q496 + q489
                      have q499 := HeckeWeil.Money.payLeaf 0 8862 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                      have q500 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17724 (Real.log 1)) _ (HeckeWeil.Money.payLeft _ _ _ q461 _ q499)
                      let q501 := q91 + q478
                      let q502 := q501 + (q39 + (HeckeWeil.Money.scale 8862000 q13 + HeckeWeil.Money.scale 17724 q8))
                      have q503 := HeckeWeil.Money.payLeft _ _ _ q502 _ (HeckeWeil.Money.payRight _ _ _ q496 _ q500)
                      have q504 := HeckeWeil.Money.payLeft _ _ _ q478 _ (HeckeWeil.Money.payLeaf 0 8862 q24)
                      have q505 := HeckeWeil.Money.payLeft _ _ _ (q39 + (HeckeWeil.Money.scale 8862000 q13 + HeckeWeil.Money.scale 17724 q8)) _ q504
                      have q506 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q503 (HeckeWeil.Money.payRight _ _ _ q497 _ q505)
                      have q507 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeaf 8862 8862 q23)
                      have q508 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17724 (Real.log 1)) _ q507
                      have q509 := HeckeWeil.Money.payLeft _ _ _ q502 _ (HeckeWeil.Money.payRight _ _ _ q496 _ q508)
                      let q512 := HeckeWeil.Money.scale 17724 (Real.log 1) + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 17724 q23)
                      let q513 := HeckeWeil.Money.scale 0 1 + q495 + q512 + q502
                      have q514 := HeckeWeil.Money.payScale 1 6931 q513 (q496 + q512 + q502) 1 (@HeckeWeil.Money.payLeft 6931 _ _ q502 _ (@HeckeWeil.Money.payLeft 6931 _ q496 _ _ (@HeckeWeil.Money.payLeft 6931 _ _ q495 _
                        (HeckeWeil.Money.payLeaf 0 6931 1))))
                      have q515 := HeckeWeil.Money.payLeaf 27724 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                      have q516 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payLeft _ _ _ q86 _ q515)
                      have q517 := HeckeWeil.Money.payLeft _ _ _ q502 _ (HeckeWeil.Money.payLeft _ _ _ q512 _ q516)
                      let q518 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 37724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q86) + q512
                      have q519 := HeckeWeil.Money.payScale 1 10000 q513 (q518 + q502) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q517
                      have q520 := HeckeWeil.Money.payLeft _ _ _ q484 _ (@HeckeWeil.Money.payRight 4431000 q478 _ q91 q18 (@HeckeWeil.Money.payRight 4431000 _ _ q473 q18 (@HeckeWeil.Money.payLeaf 84189000 4431000 q18)))
                      let q522 := q473 + HeckeWeil.Money.scale 88620000 q18
                      have q523 := HeckeWeil.Money.payRight _ _ _ (q91 + q522) _ (@HeckeWeil.Money.payRight 8862 q454 _ q39 q8 (@HeckeWeil.Money.payRight 8862 _ _ q453 q8 (@HeckeWeil.Money.payLeaf 8862 8862 q8)))
                      let q526 := q456 + q522
                      let q527 := q526 + q470
                      have q528 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 37724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 4431000 q3)
                      have q529 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q528
                      have q530 := HeckeWeil.Money.payLeft _ _ _ q527 _ (HeckeWeil.Money.payLeft _ _ _ q512 _ q529)
                      have q532 := HeckeWeil.Money.payRight _ _ _ q526 _ (@HeckeWeil.Money.payLeft 8862 q39 _ q454 q12 (@HeckeWeil.Money.payLeaf 0 8862 q12))
                      let q533 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 37724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q459)
                      let q534 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q461
                      have q535 := HeckeWeil.Money.payRight _ _ _ (q533 + (HeckeWeil.Money.scale 17724 (Real.log 1) + q534)) _ q532
                      let q537 := HeckeWeil.Money.scale 8862 (Real.log 1) + q534
                      have q538 := HeckeWeil.Money.payLeaf 37724 17724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                      have q539 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payLeft _ _ _ q459 _ q538)
                      let q540 := q526 + q455
                      have q541 := HeckeWeil.Money.payLeft _ _ _ q540 _ (HeckeWeil.Money.payLeft _ _ _ q537 _ q539)
                      let q542 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 55448 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q459)
                      have q543 := HeckeWeil.Money.payScale 8862 2 (q533 + q537 + q540) (q542 + q537 + q540) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q541
                      have q544 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q543 (@HeckeWeil.Money.payLeft 8862 _ _ q540 _ (@HeckeWeil.Money.payRight 8862 q537 q463 q542 _ (@HeckeWeil.Money.payRight 8862 q534 q462 _ _
                        (HeckeWeil.Money.payLeft _ _ _ q461 _ q499))))
                      have q546 := HeckeWeil.Money.payLeaf 27724 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                      have q547 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payLeft _ _ _ q459 _ q546)
                      have q548 := HeckeWeil.Money.payLeft _ _ _ q540 _ (HeckeWeil.Money.payLeft _ _ _ q463 _ q547)
                      have q549 := HeckeWeil.Money.payScale 6931 4 (HeckeWeil.Money.scale 0 1 + q460 + q463 + q540) (q542 + q463 + q540) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q548
                      have q554 := fun (q440 : q16 = q219) (q441 : q12 = q221) (q442 : q8 = q223) (q443 : Real.log 1 = 0) (q444 : q13 = q3) (q445 : q23 = q227) (q446 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log
                        (HeckeWeil.Money.NormLemma.qp 1 0))) (q447 : q13 ≤ q18) (q448 : q8 ≤ q24) (q449 : 0 < q3) (q450 : q23 < q12) (q451 : Real.log 1 ≤ HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log
                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) => have q468 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q464 _ q458) q467 (HeckeWeil.Money.weakenEq _ _ q440) :);
                        have q476 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q469 q475 (HeckeWeil.Money.weakenEq _ _ q441) :); have q482 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q480 (HeckeWeil.Money.payRight _ _ _ q464 _ q481)
                        (HeckeWeil.Money.flipEq _ _ q442) :); have q483 := (HeckeWeil.Money.stepLL _ _ _ q468 (HeckeWeil.Money.stepLL _ _ _ q476 q482) :); have q488 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 8862 _)
                        (HeckeWeil.Money.payLeft _ _ _ q485 _ q487) (HeckeWeil.Money.flipEq _ _ q443) :); have q498 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q492 (HeckeWeil.Money.payRight _ _ _ q497 _ q494)
                        (HeckeWeil.Money.flipEq _ _ q444) :); have q510 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q506 q509 (HeckeWeil.Money.flipEq _ _ q445) :); have q511 := (HeckeWeil.Money.stepLL _ _ _ q488
                        (HeckeWeil.Money.stepLL _ _ _ q498 q510) :); have q521 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 4431000 _ q502 q518 q13 (@HeckeWeil.Money.payRight 4431000 q484 _ q501 q13
                        (HeckeWeil.Money.payRight _ _ _ q39 _ q493))) (HeckeWeil.Money.payRight _ _ _ q518 _ q520) q447 :); have q524 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q518 _ q523)
                        (@HeckeWeil.Money.payRight 8862 _ _ q518 q24 (@HeckeWeil.Money.payLeft 8862 _ _ q470 q24 (@HeckeWeil.Money.payLeft 8862 q91 q456 q522 q24 (HeckeWeil.Money.payLeaf 0 8862 q24)))) q448 :);
                        have q525 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q514 q519 q446) (HeckeWeil.Money.stepLL _ _ _ q521 q524) :); have q531 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                        (@HeckeWeil.Money.payZero 4431000 _) q530 q449 :); have q536 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 8862 _ _ q527 q23 (@HeckeWeil.Money.payRight 8862 _ q512 _ q23 q508)) q535 q450 :);
                        have q545 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 8862 _ _ _ _ (@HeckeWeil.Money.payRight 8862 _ _ q533 _ (@HeckeWeil.Money.payLeft 8862 _ _ q534 _ (HeckeWeil.Money.payLeaf 8862 8862
                        (Real.log 1))))) q544 q451 :); have q553 := (fun (q452 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) => have q550 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q549
                        (@HeckeWeil.Money.payLeft 6931 _ q464 q540 _ (@HeckeWeil.Money.payLeft 6931 _ _ q463 _ (@HeckeWeil.Money.payLeft 6931 _ _ q460 _ (HeckeWeil.Money.payLeaf 0 6931 1)))) q452 :);
                        have q551 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepTT _ _ _ q531 q536) (HeckeWeil.Money.stepLL _ _ _ q545 q550) :); have q552 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q483 q511)
                        (HeckeWeil.Money.stepTT _ _ _ q525 q551) :); (HeckeWeil.Money.crash _ q552 :) :); (HeckeWeil.Money.refuteLe _ _ q553 :)
                      have q560 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 30715692 2500 1)
                      have q564 := fun (q555 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q556 : HeckeWeil.Money.scale 10000 (Real.log
                        (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q558 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _ (@HeckeWeil.Money.payLeft 30718192 _ _ _ _
                        (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) q555 :);
                        have q559 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4431 10000 _ _ _ (@HeckeWeil.Money.payRight 44310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44330000 44310000 _)))
                        (@HeckeWeil.Money.payScale 4431 6932 _ _ _ (@HeckeWeil.Money.payLeft 30715692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 30715692 _))) q556 :); have q563 := (fun (q557 : HeckeWeil.Money.scale 4 (Real.log
                        (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q561 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 2500 4 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
                        (@HeckeWeil.Money.payLeaf 44320000 10000 _))) q560 q557 :); have q562 := (HeckeWeil.Money.stepTT _ _ _ q558 (HeckeWeil.Money.stepTT _ _ _ q559 q561) :); (HeckeWeil.Money.crash _ q562 :) :);
                        (HeckeWeil.Money.refuteLt _ _ q563 :)
                      have q565 := HeckeWeil.Money.protectCut _ q564 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                      have q566 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                        (HeckeWeil.Money.Bridge.dyadic _ _ _ q217 2) HeckeWeil.Money.DB.onePos q565
                      have q574 := HeckeWeil.Money.payLeft _ _ _ q9 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q5 q4 q141)
                      let q575 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 17014118346046923173168730371588410572800000000000000000000000000000000000000000000000000000000000001701411834604692317316873037158841057280000 (Real.log
                        (HeckeWeil.Money.NormLemma.qp 1 0)) + q184 + q27
                      have q576 := HeckeWeil.Money.payRight _ _ _ q575 _ (HeckeWeil.Money.payRight _ _ _ q203 _ q574)
                      have q577 := HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 1
                      have q578 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 17014118346046923173168730371588410572800000000000000000000000000000000000000000000000000000000000001701411834604692317316873037158841057280000
                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q577
                      have q579 := HeckeWeil.Money.payLeft _ _ _ q27 _ (HeckeWeil.Money.payLeft _ _ _ q184 _ q578)
                      have q580 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q576 (HeckeWeil.Money.payLeft _ _ _ q204 _ q579)
                      have q581 := HeckeWeil.Money.payLeaf 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999926218616074734438598017264118214289319264256 75482795759870253719299608918944551738015744
                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                      have q582 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1) _ q581
                      have q583 := HeckeWeil.Money.payLeft _ _ _ q27 _ (HeckeWeil.Money.payLeft _ _ _ q184 _ q582)
                      let q584 := q211 + q27 + q204
                      have q585 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 128 q584
                        (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 17014118346046923173168730371588410572800000000000000000000000000000000000000000000000000000000000001701411834604692317316873037158841057280000
                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q184 + q27 + q204) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q204 _ q583)
                      have q586 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q580 (HeckeWeil.Money.payNeg _ _ _ _ q585)
                      let q587 := q203 + q10
                      have q588 := HeckeWeil.Money.payScale 1733 340282366920938463463374607431768211456 (q575 + q587) q584 (q4 + 1 + -HeckeWeil.Money.scale 128 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) q586
                      have q589 := HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962389100407779053041088399702477807240085502267 1733 q3
                      have q590 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q589
                      have q591 := HeckeWeil.Money.payRight _ _ _
                        (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 17014118346046923173168730371588410572800000000000000000000000000000000000000000000000000000000000001701411834604692317316873037158841057280000 (Real.log
                        (HeckeWeil.Money.NormLemma.qp 1 0))) _ q590
                      have q592 := HeckeWeil.Money.payLeft _ _ _ q587 _ (HeckeWeil.Money.payLeft _ _ _ q27 _ q591)
                      have q593 := HeckeWeil.Money.payLe _ _ _ _ _ _ q588 q592 (@HeckeWeil.Money.Bridge.tangent _ q3 q4 (@HeckeWeil.Money.Bridge.right q3) 128 (HeckeWeil.Money.DB.mulPP _ _ q152 q113))
                      have q594 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                      have q595 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q594
                      have q596 := HeckeWeil.Money.payLeft _ _ _ q27 _ (HeckeWeil.Money.payLeft _ _ _ q22 _ q595)
                      let q597 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (Real.log
                        (HeckeWeil.Money.NormLemma.qp 1 0)) + q22 + q27 + q587
                      have q598 := HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 10000 q597
                        (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 17014118346046923173168730371588410572800000000000000000000000000000000000000000000000000000000000001701411834604692317316873037158841057280000 (Real.log
                        (HeckeWeil.Money.NormLemma.qp 1 0)) + q22 + q27 + q587) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q587 _ q596)
                      have q599 := HeckeWeil.Money.payLeaf 0 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1
                      have q600 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (Real.log
                        (HeckeWeil.Money.NormLemma.qp 1 0))) _ q599
                      have q601 := HeckeWeil.Money.payLeft _ _ _ q27 _ (HeckeWeil.Money.payLeft _ _ _ q22 _ q600)
                      have q602 := HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 6932 q597 (q28 + q587) 1
                        (HeckeWeil.Money.payLeft _ _ _ q587 _ q601)
                      have q603 := HeckeWeil.Money.payLt _ _ _ _ _ _ q598 q602 HeckeWeil.Money.LogConst.upper
                      have q607 := fun (q1 : (¬Param.P u ^ 95 ≤ Nat.cast (Param.d u) * Real.log 2 :)) => have q200 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q199 q1) :); have q201 := (HeckeWeil.Money.DB.logPosLt _ _
                        (HeckeWeil.Money.DB.mulPP _ _ q113 q127) q200 :); have q202 := (HeckeWeil.Money.stepTT _ _ _ q183 (HeckeWeil.Money.payLt _ _ _ _ _ _ q187 q189 q201) :); have q567 := (HeckeWeil.Money.protectCut _ q554
                        (HeckeWeil.Money.DB.powLog q7 100) (HeckeWeil.Money.DB.powLog q11 95) (HeckeWeil.Money.DB.powLog q7 10000) Real.log_one q89 q128 HeckeWeil.Money.LogConst.lower q165 q176
                        (HeckeWeil.Money.DB.mulPP _ _ q152 q113) q201 q566 :); have q568 := (HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                        (HeckeWeil.Money.Bridge.dyadic _ _ _ q217 2) HeckeWeil.Money.DB.onePos q567 :); have q569 := (HeckeWeil.Money.protectCut _ q439 (HeckeWeil.Money.DB.powLog q7 100) (HeckeWeil.Money.DB.powLog q11 95)
                        (HeckeWeil.Money.DB.powLog q7 10000) Real.log_one q89 q128 HeckeWeil.Money.LogConst.lower q165 q176 (HeckeWeil.Money.DB.mulPP _ _ q152 q113) q201 q568 :); have q570 := (HeckeWeil.Money.Bridge.cmpLe _ _ _
                        (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q217 1) HeckeWeil.Money.DB.onePos q569 :);
                        have q571 := (HeckeWeil.Money.protectCut _ q338 (HeckeWeil.Money.DB.powLog q7 100) (HeckeWeil.Money.DB.powLog q11 95)
                        (HeckeWeil.Money.DB.powLog q7 10000) Real.log_one q89 q128 HeckeWeil.Money.LogConst.lower q165 q176 (HeckeWeil.Money.DB.mulPP _ _ q152 q113) q201 q570 :); have q572 := (HeckeWeil.Money.Bridge.cmpLt _ _ _
                        (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q217 1) HeckeWeil.Money.DB.onePos q571 :);
                        have q573 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q204 _ q206) q216 q572 :); have q604 := (HeckeWeil.Money.stepTT _ _ _ q573 (HeckeWeil.Money.stepLT _ _ _ q593 q603) :);
                        have q605 := (HeckeWeil.Money.stepLT _ _ _ q178 (HeckeWeil.Money.stepTT _ _ _ q202 q604) :); have q606 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q71 q130) q605 :);
                        (HeckeWeil.Money.crash _ q606 :)
                      exact Classical.byContradiction q607)
                   | (set_option backward.isDefEq.respectTransparency false in
                      let q2 : ℝ := Nat.cast (Param.d u)
                      have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                      let q4 := Nat.cast u.t * Real.log (HeckeWeil.Money.NormLemma.qp 1 0)
                      let q5 := HeckeWeil.Money.scale 500 q4
                      let q6 := q5 + HeckeWeil.Money.scale 1 (Real.log 1)
                      let q7 : ℝ := Nat.cast (Param.r u)
                      let q8 := q7 ^ 100
                      let q9 := HeckeWeil.Money.scale 105 (Real.log q8)
                      let q10 := Real.log q7
                      let q11 := HeckeWeil.Money.scale 1 (Real.log (q8 ^ 105))
                      have q12 := HeckeWeil.Money.payLeft _ _ _ q11 _ (HeckeWeil.Money.payLeaf 0 10500 q10)
                      have q13 := HeckeWeil.Money.payRight _ _ _ q6 _ (HeckeWeil.Money.payRight _ _ _ q9 _ q12)
                      let q14 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q2
                      let q15 := HeckeWeil.Money.scale 1 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 1 (Real.log q14)
                      let q16 := HeckeWeil.Money.scale (nat_lit 500) (Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.t)))
                      let q17 := q15 + (HeckeWeil.Money.scale 1 (Real.log q2) + (HeckeWeil.Money.scale 1 (Real.log (q7 ^ 10000)) + q16))
                      let q18 := q9 + (HeckeWeil.Money.scale 10500 q10 + q11)
                      let q19 := q6 + q18
                      have q20 := HeckeWeil.Money.payScale 105 100 (q6 + (q9 + (HeckeWeil.Money.scale 0 q10 + q11)) + q17) (q19 + q17) q10 (HeckeWeil.Money.payLeft _ _ _ q17 _ q13)
                      have q21 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q10 + q11) _ (HeckeWeil.Money.payLeaf 105 105 (Real.log q8))
                      have q22 := HeckeWeil.Money.payLeft _ _ _ q17 _ (HeckeWeil.Money.payRight _ _ _ q6 _ q21)
                      have q23 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q7 100)
                      have q24 := HeckeWeil.Money.payLeaf 1 1 (Real.log (q8 ^ 105) :)
                      have q25 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q10) _ q24
                      have q26 := HeckeWeil.Money.payRight _ _ _ q6 _ (HeckeWeil.Money.payRight _ _ _ q9 _ q25)
                      have q27 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q8 105)
                      have q28 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 105 _ _ _ q22) (HeckeWeil.Money.payLeft _ _ _ q17 _ q26) q27
                      have q29 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q20 q22 q23) q28
                      have q30 := HeckeWeil.Money.payLeaf 0 1 (Real.log (q7 ^ 10000) :)
                      have q31 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log q2)) _ (HeckeWeil.Money.payLeft _ _ _ q16 _ q30)
                      let q32 := HeckeWeil.Money.scale 2 (Real.log (q8 ^ 105))
                      let q33 := q6 + (q9 + (HeckeWeil.Money.scale 0 q10 + q32))
                      have q34 := HeckeWeil.Money.payRight _ _ _ q33 _ (HeckeWeil.Money.payRight _ _ _ q15 _ q31)
                      have q35 := HeckeWeil.Money.payRight _ _ _ q6 _ (@HeckeWeil.Money.payRight 10000 _ _ q9 q10 (@HeckeWeil.Money.payLeft 10000 _ _ q32 q10 (@HeckeWeil.Money.payLeaf 0 10000 q10)))
                      let q36 := HeckeWeil.Money.scale 0 (Real.log (q7 ^ 10000)) + q16
                      let q37 := q15 + (HeckeWeil.Money.scale 1 (Real.log q2) + q36)
                      let q38 := q9 + (HeckeWeil.Money.scale 10000 q10 + q32)
                      have q39 := HeckeWeil.Money.payScale 1 10000 (q33 + q37) (q6 + q38 + q37) q10 (HeckeWeil.Money.payLeft _ _ _ q37 _ q35)
                      have q40 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog q7 10000)
                      have q41 := HeckeWeil.Money.payLeft _ _ _ q37 _ (@HeckeWeil.Money.payLeft 1 _ q6 q38 _ (@HeckeWeil.Money.payRight 1 _ _ q5 _ (@HeckeWeil.Money.payLeaf 0 1 _)))
                      have q42 := HeckeWeil.Money.payLe _ _ _ _ _ _ q41 (@HeckeWeil.Money.payZero 1 _) (HeckeWeil.Money.weakenEq _ _ Real.log_one)
                      have q43 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 0 500 q4)
                      have q44 := HeckeWeil.Money.payLeft _ _ _ q37 _ (HeckeWeil.Money.payLeft _ _ _ q38 _ q43)
                      have q45 := HeckeWeil.Money.payLeaf 500 500 (Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.t)))
                      have q46 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (q7 ^ 10000)) :) _ q45
                      have q47 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log q2)) _ q46
                      let q48 := HeckeWeil.Money.scale 0 q4 + HeckeWeil.Money.scale 0 (Real.log 1)
                      let q49 := q48 + q38
                      have q50 := HeckeWeil.Money.payRight _ _ _ q49 _ (HeckeWeil.Money.payRight _ _ _ q15 _ q47)
                      have q51 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                      have q52 := HeckeWeil.Money.DB.rpLog _ _ _ (HeckeWeil.Money.NormLemma.rr q4) q51
                      have q53 := HeckeWeil.Money.payLe _ _ _ _ _ _ q44 q50 (HeckeWeil.Money.flipEq _ _ q52)
                      have q54 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q34 q39 q40) (HeckeWeil.Money.stepLL _ _ _ q42 q53)
                      have q55 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeaf 0 1 (Real.log q14))
                      have q56 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale (nat_lit 1) (Real.log q2) + (HeckeWeil.Money.scale (nat_lit 0) (Real.log (q7 ^ nat_lit 10000)) + HeckeWeil.Money.scale (nat_lit 1000) (Real.log
                        (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.t)))) :) _ q55
                      have q57 := HeckeWeil.Money.payLeaf 1 1 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                      have q58 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log q14)) _ q57
                      have q59 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale (nat_lit 1) (Real.log q2) + (HeckeWeil.Money.scale (nat_lit 0) (Real.log (q7 ^ nat_lit 10000)) + HeckeWeil.Money.scale (nat_lit 1000) (Real.log
                        (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.t)))) :) _ q58
                      let q60 := HeckeWeil.Money.scale 2 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 0 (Real.log q14)
                      have q61 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale (nat_lit 0) (Real.log (q7 ^ nat_lit 10000)) + HeckeWeil.Money.scale (nat_lit 1000) (Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp
                        (nat_lit 1) (nat_lit 0)) (Nat.cast u.t))) :) _ (HeckeWeil.Money.payLeaf 1 1 (Real.log q2))
                      have q62 := HeckeWeil.Money.payRight _ _ _ q49 _ (HeckeWeil.Money.payRight _ _ _ q60 _ q61)
                      have q63 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q49 _ q59) q62
                      have q64 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.oddSame q8 52) (HeckeWeil.Money.DB.evenNN q7 50)
                      have q65 := HeckeWeil.Money.NormLemma.co Real.log _ _ (HeckeWeil.Money.NormLemma.qp_nat 1)
                      have q66 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) q65
                      have q67 := HeckeWeil.Money.NormLemma.ticomm q2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                      have q68 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q7) (HeckeWeil.Money.NormLemma.qp_nat 99)
                      have q69 := HeckeWeil.Money.NormLemma.tr _ _ _ q68 (HeckeWeil.Money.NormLemma.rpnat q7 99)
                      have q70 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q7 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X u) 100) q69
                      have q71 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q70 (HeckeWeil.Money.NormLemma.qp_nat 104)
                      have q72 := HeckeWeil.Money.NormLemma.tr _ _ _ q71 (HeckeWeil.Money.NormLemma.rpnat q8 104)
                      have q73 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (Param.X u ^ OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 105))) :) _ (HeckeWeil.Money.Translate.rpowN (Param.P u) 105) q72
                      have q74 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q66 q67) q73
                      have q78 := HeckeWeil.Money.payRight _ _ _ q48 _ (@HeckeWeil.Money.payRight 500 _ _ q9 q10 (@HeckeWeil.Money.payLeft 500 _ _ q32 q10 (@HeckeWeil.Money.payLeaf 10000 500 q10)))
                      let q79 := HeckeWeil.Money.scale 2 (Real.log q2) + q36
                      let q80 := q60 + q79
                      have q81 := HeckeWeil.Money.DB.rpPos _ (Nat.cast u.t) (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                      have q82 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr (Nat.cast u.t))
                      have q83 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) q82
                      have q84 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) q83
                      have q85 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q7) q84
                      have q86 := HeckeWeil.Money.Translate.yes _ _ q85 (Param.r_eq u)
                      have q87 := HeckeWeil.Money.DB.logPosLe _ _ q81 (HeckeWeil.Money.flipEq _ _ q86)
                      have q88 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 500 _ _ q49 _ (@HeckeWeil.Money.payRight 500 _ _ q60 _ (@HeckeWeil.Money.payRight 500 q36 _ _ _ q46)))
                        (HeckeWeil.Money.payLeft _ _ _ q80 _ q78) q87
                      have q89 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                      have q90 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
                        (HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                        (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                      have q91 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q90
                      have q92 := HeckeWeil.Money.NormLemma.tr _ _ _ q91 (@HeckeWeil.Money.NormLemma.ti1' _)
                      have q93 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q92
                      have q94 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q93) (HeckeWeil.Money.NormLemma.rr (Nat.cast u.t))
                      have q95 := HeckeWeil.Money.Translate.yes _ _ q94 (Param.t_big u)
                      have q96 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q95
                      have q102 := fun (q97 : 0 < q14) (q98 : 0 ≤ q2) => have q101 := (fun (q99 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q99 q98) q97 :);
                        (HeckeWeil.Money.refuteLe _ _ q101 :)
                      have q103 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q2)
                      have q105 := HeckeWeil.Money.payZero 500 (q48 + (q9 + (HeckeWeil.Money.scale 10500 q10 + q32)) + q80)
                      have q106 := HeckeWeil.Money.payLeft _ _ _ (q9 + (HeckeWeil.Money.scale 10500 q10 + q32)) _ q43
                      let q109 := q5 + HeckeWeil.Money.scale 0 (Real.log 1)
                      have q110 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10500 q10) _ q24
                      have q111 := HeckeWeil.Money.payRight _ _ _ q109 _ (HeckeWeil.Money.payRight _ _ _ q9 _ q110)
                      have q112 := HeckeWeil.Money.stepTL _ _ _ q81 (HeckeWeil.Money.flipEq _ _ q86)
                      have q113 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.oddSame q8 52) (HeckeWeil.Money.DB.evenPos _ 100 q112)
                      have q115 := HeckeWeil.Money.payRight _ _ _ q5 _ (HeckeWeil.Money.payLeaf 0 1 (Real.log 1))
                      have q116 := HeckeWeil.Money.payLeft _ _ _ (q15 + q79) _ (HeckeWeil.Money.payLeft _ _ _ q18 _ q115)
                      have q117 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                      have q126 := fun (q118 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q119 : HeckeWeil.Money.scale 10000 (Real.log
                        (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q121 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3068 6931 _ _ _ (@HeckeWeil.Money.payLeft 21264308 _ _ _ _
                        (@HeckeWeil.Money.payLeaf 10000 21264308 _))) (@HeckeWeil.Money.payScale 3068 10000 _ _ _ (@HeckeWeil.Money.payRight 30680000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30690000 30680000 _))) q118 :);
                        have q122 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3069 10000 _ _ _ (@HeckeWeil.Money.payRight 30690000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30680000 30690000 _)))
                        (@HeckeWeil.Money.payScale 3069 6932 _ _ _ (@HeckeWeil.Money.payLeft 21274308 _ _ _ _ (@HeckeWeil.Money.payLeaf 10000 21274308 _))) q119 :); have q125 := (fun (q120 : 1 < Real.log
                        (HeckeWeil.Money.NormLemma.qp 1 0)) => have q123 := (HeckeWeil.Money.stepTT _ _ _ q122 (@HeckeWeil.Money.payLt 9999 _ _ _ _ _ (@HeckeWeil.Money.payLeft 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 21274308 10000 _))
                        (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30680000 10000 _)) q120) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q121 q123) :) :); (HeckeWeil.Money.refuteLt _ _ q125 :)
                      have q127 := HeckeWeil.Money.protectCut _ q126 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                      have q130 := HeckeWeil.Money.payRight _ _ _ q19 _ (HeckeWeil.Money.payRight _ _ _ q15 _ q31)
                      have q131 := HeckeWeil.Money.Translate.rpowN (Param.X u) 10000
                      have q132 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q7) (HeckeWeil.Money.NormLemma.qp_nat 9999)
                      have q133 := HeckeWeil.Money.NormLemma.tr _ _ _ q132 (HeckeWeil.Money.NormLemma.rpnat q7 9999)
                      have q134 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q7 (Nat.cast (OfNat.ofNat (nat_lit 10000)))) _ q131 q133
                      have q135 := HeckeWeil.Money.Translate.r_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) q134
                      have q136 := HeckeWeil.Money.Translate.yes _ _ q135 (Param.d_real u)
                      have q137 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 10000 q112) (HeckeWeil.Money.flipEq _ _ q136)
                      have q138 := HeckeWeil.Money.DB.logPosLe _ _ q137 (HeckeWeil.Money.weakenEq _ _ q136)
                      have q139 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 q37 _ q19 _ (@HeckeWeil.Money.payRight 1 _ q79 q15 _ (@HeckeWeil.Money.payLeft 1 _ _ q36 _ (HeckeWeil.Money.payLeaf 1 1
                        (Real.log q2))))) q130 q138
                      have q142 := fun (q1 : (¬q2 * Real.log 2 ≤ Param.P u ^ 105 :)) => have q75 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q74 q1) :); have q76 := (HeckeWeil.Money.DB.mulLogP _ _
                        (HeckeWeil.Money.stepLT _ _ _ q64 q75) :); have q77 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q49 _ q56) q63 (HeckeWeil.Money.weakenEq _ _ q76) :);
                        have q104 := (HeckeWeil.Money.protectCut _ q102 (HeckeWeil.Money.stepLT _ _ _ q64 q75) q103 :); have q107 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q105 (HeckeWeil.Money.payLeft _ _ _ q80 _ q106)
                        (HeckeWeil.Money.DB.mulPP _ _ q96 q104) :); have q108 := (HeckeWeil.Money.stepLT _ _ _ q77 (HeckeWeil.Money.stepLT _ _ _ q88 q107) :); have q114 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                        (HeckeWeil.Money.payLeft _ _ _ q80 _ q111) (@HeckeWeil.Money.payRight 1 q80 _ _ _ (@HeckeWeil.Money.payLeft 1 q60 _ q79 _ (@HeckeWeil.Money.payRight 1 _ _ _ _ (HeckeWeil.Money.payLeaf 0 1 (Real.log q14)))))
                        (HeckeWeil.Money.DB.logPosLt _ _ q113 q75) :); have q128 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ q117 _ _ _ (HeckeWeil.Money.Bridge.right 1) q104 q127 :); have q129 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                        (@HeckeWeil.Money.payRight 1 _ _ _ _ (@HeckeWeil.Money.payLeft 1 q15 _ q79 _ (@HeckeWeil.Money.payLeft 1 _ _ _ _ q57))) q116 q128 :); have q140 := (HeckeWeil.Money.stepTL _ _ _ q114
                        (HeckeWeil.Money.stepLL _ _ _ q129 q139) :); have q141 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q29 q54) (HeckeWeil.Money.stepTT _ _ _ q108 q140) :); (HeckeWeil.Money.crash _ q141 :)
                      exact Classical.byContradiction q142))

lemma r_lt_W : u.r < u.W := by (set_option backward.isDefEq.respectTransparency false in
                                let q2 := HeckeWeil.Money.scale (nat_lit 6000099) (Real.log (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) * Nat.cast u.t) + HeckeWeil.Money.scale (nat_lit 6000099) (Real.log (HPow.hPow (β := ℝ)
                                  (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.t)))
                                let q3 : ℝ := Nat.cast (Param.r u)
                                let q4 := q3 ^ 6000100
                                have q5 := HeckeWeil.Money.payScale 1 6000100 (q2 + (HeckeWeil.Money.scale 1 (Real.log q4) + HeckeWeil.Money.scale 0 (Real.log q3))) (q2 + (HeckeWeil.Money.scale 1
                                  (Real.log q4) + HeckeWeil.Money.scale 6000100 (Real.log q3))) (Real.log q3) (@HeckeWeil.Money.payRight 6000100 _ _ _ _ (@HeckeWeil.Money.payRight 6000100 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 6000100 _)))
                                have q6 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q3 6000100)
                                have q7 := HeckeWeil.Money.payLe _ _ _ _ _ _ q5 (@HeckeWeil.Money.payRight 1 _ _ q2 _ (@HeckeWeil.Money.payLeft 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 1 1 _))) q6
                                have q8 := HeckeWeil.Money.NormLemma.ticomm (Nat.cast u.t) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                have q9 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                have q10 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.rpLog _ _ _ q8 q9)
                                have q11 := HeckeWeil.Money.payLeaf 0 6000099 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)
                                have q12 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale (nat_lit 6000099) (Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.t)))) _ q11
                                have q13 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2 (Real.log q4) + HeckeWeil.Money.scale 0 (Real.log q3)) _ q12
                                have q14 := HeckeWeil.Money.payLeaf 6000099 6000099 (Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.t)))
                                have q15 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) _ q14
                                have q16 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2 (Real.log q4) + HeckeWeil.Money.scale 0 (Real.log q3)) _ q15
                                have q17 := HeckeWeil.Money.stepLL _ _ _ q7 (HeckeWeil.Money.payLe _ _ _ _ _ _ q13 q16 q10)
                                have q18 := HeckeWeil.Money.DB.rpPos _ (Nat.cast u.t) (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                have q19 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr (Nat.cast u.t))
                                have q20 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) q19
                                have q21 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) q20
                                have q22 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q3) q21
                                have q23 := HeckeWeil.Money.Translate.yes _ _ q22 (Param.r_eq u)
                                have q24 := HeckeWeil.Money.DB.logPosLe _ _ q18 (HeckeWeil.Money.flipEq _ _ q23)
                                have q25 := HeckeWeil.Money.payLe _ _ _ _ _ _ q16 (@HeckeWeil.Money.payRight 6000099 _ _ _ _ (@HeckeWeil.Money.payRight 6000099 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 6000099 _))) q24
                                have q34 := fun (q26 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q27 : HeckeWeil.Money.scale 10000 (Real.log
                                  (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q29 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                                  (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q26 :);
                                  have q30 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _)))
                                  (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) q27 :); have q33 := (fun (q28 : Real.log
                                  (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q31 := (HeckeWeil.Money.stepTL _ _ _ q30 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
                                  (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q28) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q29 q31) :) :); (HeckeWeil.Money.refuteLe _ _ q33 :)
                                have q35 := HeckeWeil.Money.protectCut _ q34 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                have q36 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                have q37 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
                                  (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                  (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                have q38 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q37
                                have q39 := HeckeWeil.Money.NormLemma.tr _ _ _ q38 (@HeckeWeil.Money.NormLemma.ti1' _)
                                have q40 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q39
                                have q41 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q40) (HeckeWeil.Money.NormLemma.rr (Nat.cast u.t))
                                have q42 := HeckeWeil.Money.Translate.yes _ _ q41 (Param.t_big u)
                                have q43 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q42
                                have q44 := HeckeWeil.Money.payZero 6000099 (HeckeWeil.Money.scale (nat_lit 0) (Real.log (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) * Nat.cast u.t) + HeckeWeil.Money.scale (nat_lit 6000099)
                                  (Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.t))) + (HeckeWeil.Money.scale (nat_lit 2) (Real.log q4) + HeckeWeil.Money.scale (nat_lit 6000099)
                                  (Real.log q3)))
                                have q45 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2 (Real.log q4) + HeckeWeil.Money.scale 6000099 (Real.log q3)) _ q12
                                have q46 := HeckeWeil.Money.payLt _ _ _ _ _ _ q44 q45 (HeckeWeil.Money.DB.mulPP _ _ q35 q43)
                                have q47 := HeckeWeil.Money.stepTL _ _ _ q18 (HeckeWeil.Money.flipEq _ _ q23)
                                have q51 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Nat.cast (Param.W u))) _ (HeckeWeil.Money.payLeaf 0 1 q4)
                                have q52 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q3) _ q51
                                have q53 := HeckeWeil.Money.payLeaf 1 1 (Nat.cast (Param.W u))
                                have q54 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q4) _ q53
                                have q55 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q3) _ q54
                                have q60 := fun (q48 : Nat.cast (Param.W u) = q4) (q49 : Nat.cast (Param.W u) ≤ q3) => have q56 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q52 q55 (HeckeWeil.Money.flipEq _ _ q48) :); have q59 := (fun
                                  (q50 : q3 < q4) => have q57 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 0 _ _ _ q3 q4 (@HeckeWeil.Money.payLeft 1 _ _ _ q3 (@HeckeWeil.Money.payLeaf 0 1 q3))
                                  (@HeckeWeil.Money.payRight 1 _ _ _ q4 (@HeckeWeil.Money.payRight 1 _ _ _ q4 (HeckeWeil.Money.payLeaf 0 1 q4))) q50) (@HeckeWeil.Money.payLe 1 _ _ _ _ q3 (@HeckeWeil.Money.payRight 1 _ _ _ _
                                  (@HeckeWeil.Money.payLeft 1 _ _ _ _ q53)) (@HeckeWeil.Money.payLeft 1 _ _ _ q3 (@HeckeWeil.Money.payLeaf 0 1 q3)) q49) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q56 q57) :) :);
                                  (HeckeWeil.Money.refuteLt _ _ q59 :)
                                have q61 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.W u))
                                have q62 := HeckeWeil.Money.Translate.rpowN (Param.X u) 6000100
                                have q63 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q3) (HeckeWeil.Money.NormLemma.qp_nat 6000099)
                                have q64 := HeckeWeil.Money.NormLemma.tr _ _ _ q63 (HeckeWeil.Money.NormLemma.rpnat q3 6000099)
                                have q65 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q3 (Nat.cast (OfNat.ofNat (nat_lit 6000100)))) _ q62 q64
                                have q66 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.r_eq _ _ _ _ q61 q65) (Param.W_real u)
                                have q67 := HeckeWeil.Money.Translate.n_lt _ _ _ _ (HeckeWeil.Money.NormLemma.rr q3) q61
                                have q73 := fun (q1 : ¬Param.r u < Param.W u) => have q68 := (HeckeWeil.Money.refuteLt _ _ (HeckeWeil.Money.Translate.no _ _ q67 q1) :); have q69 := (HeckeWeil.Money.Bridge.cmpLe _ _ _
                                  (HeckeWeil.Money.Bridge.right q4) _ _ _ (HeckeWeil.Money.Bridge.right q3) (HeckeWeil.Money.DB.evenPos _ 6000100 q47) (HeckeWeil.Money.protectCut _ q60 q66 q68) :);
                                  have q70 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ q2 _ (@HeckeWeil.Money.payLeft 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 1 1 _))) (@HeckeWeil.Money.payRight 1 _ _ q2 _
                                  (@HeckeWeil.Money.payRight 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 6000099 1 _))) q69 :); have q71 := (HeckeWeil.Money.stepLT _ _ _ q25 (HeckeWeil.Money.stepTL _ _ _ q46 q70) :);
                                  (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q17 q71) :)
                                exact Classical.byContradiction q73)

lemma step_lt (i : Vertex u) (b : Fin u.r) (k : Fin u.d) : (b:ℕ) * (i k:ℕ) < u.r :=
  lt_of_le_of_lt (Nat.mul_le_mul_left _ (show (i k:ℕ) ≤ 1 by omega))
    (by rw [mul_one]; exact b.isLt)

def step (i : Vertex u) (b : Fin u.r) : u.Box :=
  fun k => ⟨_, (step_lt i b k).trans r_lt_W⟩

lemma tag_sub (q : Key u) (i : Vertex u) (e : Dir u) (x : u.Box) (z : u.Γ)
    (b : Fin u.r) (hx : ∀ k, u.r ≤ (x k:ℕ)) :
    tag q e (x - step i b) z b = tag q (e - dir i) x z b := by
  rw [tag, tag]
  refine congrArg (· + z) (Finset.sum_congr rfl fun k _ => ?_)
  refine congrArg (fun c : ℤ => c • q k) ?_
  have h : step i b k ≤ x k := (step_lt i b k).le.trans (hx k)
  rw [Pi.sub_apply, Fin.sub_val_of_le h, Nat.cast_sub h, Pi.sub_apply]
  simp only [step, dir, Nat.cast_mul]
  ring

def rotate (i : Vertex u) : Equiv.Perm ((u.Box × u.Γ) × Fin u.r) where
  toFun w := ((w.1.1 - step i w.2, w.1.2), w.2)
  invFun w := ((w.1.1 + step i w.2, w.1.2), w.2)
  left_inv := by intro w; simp
  right_inv := by intro w; simp

variable (p : Packet u)

lemma boundary :
    prob (fun w => ∃ k, ((p.m w).1 k:ℕ) < u.r) ≤ 1/u.P^59000 := by
  refine (prob_exists_le (fun k w => ((p.m w).1 k:ℕ) < u.r)).trans ?_
  have e (k : Fin u.d) : prob (fun w => ((p.m w).1 k:ℕ) < u.r) = (u.r:ℝ)/u.W := by
    let b : Fin u.W := ⟨u.r, r_lt_W⟩
    have he : Finset.univ.filter (· < b) = Finset.Iio b := by ext; simp
    refine ((p.m.balanced.fst.apply k).prob_eq_frac (· < b)).trans ?_
    rw [frac_card, he, Fin.card_Iio, Fintype.card_fin]
  simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : ℝ := Nat.cast (Param.r u)
   let q3 : ℝ := Nat.cast (Param.W u)
   let q4 := q2 ^ 100
   let q5 := q4 ^ 59000
   let q6 := HeckeWeil.Money.scale 1 (Real.log q5)
   let q7 := q5⁻¹
   let q8 := q3⁻¹
   let q9 := Real.log q8
   let q10 := HeckeWeil.Money.scale 1 (Real.log q7) + HeckeWeil.Money.scale 1 q9
   let q11 := q6 + q10
   let q12 : ℝ := Nat.cast u.t
   let q13 := HeckeWeil.Money.scale 90099 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q12)
   let q14 := Real.log q4
   let q15 := Real.log q2
   have q16 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6000100 q15) _ (HeckeWeil.Money.payLeaf 0 59000 q14)
   have q17 := HeckeWeil.Money.payLeft _ _ _ q11 _ (HeckeWeil.Money.payRight _ _ _ q13 _ q16)
   let q18 := Real.log q3
   let q19 := q2 * Nat.cast (Param.d u)
   let q20 := HeckeWeil.Money.scale 1 (Real.log q19)
   let q21 := q20 + HeckeWeil.Money.scale 1 (Real.log (Nat.cast (Param.d u)))
   let q22 := HeckeWeil.Money.scale 1 q18 + q21
   let q23 := q8 * q19
   let q24 := Real.log q23
   let q25 := HeckeWeil.Money.scale 1 q24
   let q26 := Real.log (q2 ^ 10000)
   let q27 := HeckeWeil.Money.scale 90099 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q12))
   let q28 := Real.log (q2 ^ 6000100)
   let q29 := q27 + HeckeWeil.Money.scale 1 q28
   let q30 := q22 + (q25 + HeckeWeil.Money.scale 1 q26 + q29)
   have q31 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q14) _ (HeckeWeil.Money.payLeaf 6000100 5900000 q15)
   have q32 := HeckeWeil.Money.payLeft _ _ _ q11 _ (HeckeWeil.Money.payRight _ _ _ q13 _ q31)
   let q33 := q13 + (HeckeWeil.Money.scale 0 q14 + HeckeWeil.Money.scale 11900100 q15)
   have q34 := HeckeWeil.Money.payScale 59000 100 (q13 + (HeckeWeil.Money.scale 0 q14 + HeckeWeil.Money.scale 6000100 q15) + q11 + q30) (q33 + q11 + q30) q15 (HeckeWeil.Money.payLeft _ _ _ q30 _ q32)
   have q35 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog q2 100)
   have q36 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q30 _ q17) q34 q35
   have q37 := HeckeWeil.Money.payLeft _ _ _ q30 _ (@HeckeWeil.Money.payRight 1 _ q11 q33 _ (@HeckeWeil.Money.payLeft 1 _ q6 q10 _ (@HeckeWeil.Money.payLeaf 0 1 _)))
   let q38 := HeckeWeil.Money.scale 0 (Real.log q5) + q10
   have q39 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 11900100 q15) _ (HeckeWeil.Money.payLeaf 0 59000 q14)
   have q40 := HeckeWeil.Money.payLeft _ _ _ q38 _ (HeckeWeil.Money.payRight _ _ _ q13 _ q39)
   let q41 := HeckeWeil.Money.scale 59000 q14
   let q42 := q13 + (q41 + HeckeWeil.Money.scale 11900100 q15)
   have q43 := HeckeWeil.Money.payScale 1 59000 (q33 + q38 + q30) (q42 + q38 + q30) q14 (HeckeWeil.Money.payLeft _ _ _ q30 _ q40)
   have q44 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog q4 59000)
   have q45 := HeckeWeil.Money.payRight _ _ _ q42 _ (@HeckeWeil.Money.payLeft 1 _ q6 q10 _ (@HeckeWeil.Money.payLeaf 0 1 _))
   have q46 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q30 _ q45)
   have q47 := HeckeWeil.Money.payRight _ _ _ q42 _ (@HeckeWeil.Money.payRight 1 q10 _ q6 _ (@HeckeWeil.Money.payLeft 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 1 1 _)))
   have q48 := HeckeWeil.Money.payLe _ _ _ _ _ _ q46 (HeckeWeil.Money.payLeft _ _ _ q30 _ q47) (@HeckeWeil.Money.flipEq _ _ (@Real.log_inv q5))
   have q49 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q37 q43 q44) q48
   let q50 := HeckeWeil.Money.scale 2 (Real.log q7)
   have q51 := HeckeWeil.Money.payRight _ _ _ q50 _ (HeckeWeil.Money.payLeaf 0 1 q9)
   have q52 := HeckeWeil.Money.payRight _ _ _ q42 _ (HeckeWeil.Money.payRight _ _ _ q6 _ q51)
   let q53 := q6 + (q50 + HeckeWeil.Money.scale 0 q9)
   let q54 := q42 + q53
   have q55 := HeckeWeil.Money.payLeft _ _ _ q21 _ (HeckeWeil.Money.payLeaf 0 1 q18)
   have q56 := HeckeWeil.Money.payLeft _ _ _ (q25 + HeckeWeil.Money.scale 1 q26 + q29) _ q55
   have q57 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q54 _ q56)
   have q58 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q30 _ q52) q57 (HeckeWeil.Money.weakenEq _ _ (Real.log_inv q3))
   let q59 := HeckeWeil.Money.scale 0 q18 + q21
   have q60 := HeckeWeil.Money.payRight _ _ _ q59 _ (@HeckeWeil.Money.payLeft 1 _ _ q29 q26 (@HeckeWeil.Money.payRight 1 _ _ q25 q26 (@HeckeWeil.Money.payLeaf 0 1 q26)))
   have q61 := HeckeWeil.Money.payLeft _ _ _ q53 _ (@HeckeWeil.Money.payRight 10000 _ _ q13 q15 (@HeckeWeil.Money.payRight 10000 _ _ q41 q15 (@HeckeWeil.Money.payLeaf 11900100 10000 q15)))
   let q62 := q25 + HeckeWeil.Money.scale 0 q26
   let q63 := q62 + q29
   let q64 := q59 + q63
   let q65 := q13 + (q41 + HeckeWeil.Money.scale 11910100 q15) + q53 + q64
   have q66 := HeckeWeil.Money.payScale 1 10000 (q54 + q64) q65 q15 (HeckeWeil.Money.payLeft _ _ _ q64 _ q61)
   have q67 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog q2 10000)
   have q68 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q54 _ q60) q66 q67
   have q69 := HeckeWeil.Money.payLeft _ _ _ q53 _ (@HeckeWeil.Money.payRight 6000100 _ _ q13 q15 (@HeckeWeil.Money.payRight 6000100 _ _ q41 q15 (@HeckeWeil.Money.payLeaf 5910000 6000100 q15)))
   let q70 := q41 + HeckeWeil.Money.scale 5910000 q15
   let q71 := q13 + q70 + q53
   have q72 := HeckeWeil.Money.payScale 1 6000100 (q71 + q64) q65 q15 (HeckeWeil.Money.payLeft _ _ _ q64 _ q69)
   have q73 := HeckeWeil.Money.payRight _ _ _ q59 _ (@HeckeWeil.Money.payRight 1 q29 _ q62 q28 (@HeckeWeil.Money.payRight 1 _ _ q27 q28 (@HeckeWeil.Money.payLeaf 1 1 q28)))
   have q74 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q2 6000100)
   have q75 := HeckeWeil.Money.payLe _ _ _ _ _ _ q72 (HeckeWeil.Money.payRight _ _ _ q71 _ q73) q74
   let q76 := q27 + HeckeWeil.Money.scale 2 q28
   have q77 := HeckeWeil.Money.payLeft _ _ _ (q59 + (q62 + q76)) _ (@HeckeWeil.Money.payLeft 90099 _ _ q53 _ (@HeckeWeil.Money.payLeft 90099 _ q13 q70 _ (@HeckeWeil.Money.payLeaf 0 90099 _)))
   have q78 := HeckeWeil.Money.payRight _ _ _ q59 _ (@HeckeWeil.Money.payRight 90099 q76 _ q62 _ (@HeckeWeil.Money.payLeft 90099 q27 _ _ _ (@HeckeWeil.Money.payLeaf 90099 90099 _)))
   let q79 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q12)
   let q80 := q79 + q70
   let q81 := q80 + q53
   have q82 := HeckeWeil.Money.NormLemma.ticomm q12 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q83 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q84 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.rpLog _ _ _ q82 q83)
   have q85 := HeckeWeil.Money.payLe _ _ _ _ _ _ q77 (HeckeWeil.Money.payRight _ _ _ q81 _ q78) q84
   have q86 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q58 q68) (HeckeWeil.Money.stepLL _ _ _ q75 q85)
   have q87 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q36 q49) q86
   have q88 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q26) _ (HeckeWeil.Money.payLeaf 0 1 q24)
   have q89 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 180198 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q12)) + HeckeWeil.Money.scale 2 q28 :) _ q88
   have q90 := HeckeWeil.Money.payRight _ _ _ q81 _ (HeckeWeil.Money.payRight _ _ _ q59 _ q89)
   let q91 := HeckeWeil.Money.scale 0 q24 + HeckeWeil.Money.scale 0 q26
   let q92 := q91 + (HeckeWeil.Money.scale 180198 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q12)) + HeckeWeil.Money.scale 2 q28)
   have q93 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.log (Nat.cast (Param.d u)))) _ (HeckeWeil.Money.payLeaf 1 1 (Real.log q19))
   have q94 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q18) _ q93
   let q95 := q6 + (q50 + HeckeWeil.Money.scale 1 q9)
   have q96 := HeckeWeil.Money.payRight _ _ _ (q80 + q95) _ (HeckeWeil.Money.payLeft _ _ _ q92 _ q94)
   have q97 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 q81 _ _ q9 (@HeckeWeil.Money.payRight 1 q53 _ q80 q9 (HeckeWeil.Money.payRight _ _ _ q6 _ q51))) q96
   have q98 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q5) (HeckeWeil.Money.DB.evenNN q4 29500)
   have q99 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.d u))
   have q100 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv q2 q3) (HeckeWeil.Money.NormLemma.ticomm q2 q8)
   have q101 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q99 q100
   have q102 := HeckeWeil.Money.NormLemma.tr _ _ _ q101 (@HeckeWeil.Money.NormLemma.tr _ _ q23 (@HeckeWeil.Money.NormLemma.ticomm _ _) (@HeckeWeil.Money.NormLemma.tiass q8 q2 _))
   have q103 := HeckeWeil.Money.Translate.rdiv 1 (Param.P u ^ 59000 :)
   have q104 := HeckeWeil.Money.Translate.rpowN (Param.P u) 59000
   have q105 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) (HeckeWeil.Money.NormLemma.qp_nat 99)
   have q106 := HeckeWeil.Money.NormLemma.tr _ _ _ q105 (HeckeWeil.Money.NormLemma.rpnat q2 99)
   have q107 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q2 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X u) 100) q106
   have q108 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q107 (HeckeWeil.Money.NormLemma.qp_nat 58999)
   have q109 := HeckeWeil.Money.NormLemma.tr _ _ _ q108 (HeckeWeil.Money.NormLemma.rpnat q4 58999)
   have q110 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (Param.X u ^ OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 59000))) :) _ q104 q109
   have q111 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q110)
   have q112 := HeckeWeil.Money.NormLemma.tr _ _ _ q111 (HeckeWeil.Money.NormLemma.ti1' q7)
   have q113 := HeckeWeil.Money.Translate.r_le _ _ _ _ q102 (HeckeWeil.Money.NormLemma.tr _ _ _ q103 q112)
   have q117 := HeckeWeil.Money.payLeft _ _ _ q95 _ (@HeckeWeil.Money.payRight 1 q70 _ q79 q15 (@HeckeWeil.Money.payRight 1 _ _ q41 q15 (@HeckeWeil.Money.payLeaf 5910000 1 q15)))
   let q118 := q59 + q92
   have q119 := HeckeWeil.Money.payLeaf 1 1 (Real.log (Nat.cast (Param.d u)))
   have q120 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q18) _ (HeckeWeil.Money.payRight _ _ _ q20 _ q119)
   let q121 := q79 + (q41 + HeckeWeil.Money.scale 5910001 q15) + q95
   have q122 := HeckeWeil.Money.payRight _ _ _ q121 _ (HeckeWeil.Money.payLeft _ _ _ q92 _ q120)
   have q123 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q118 _ q117) q122
   have q129 := fun (q124 : 0 < q23) (q125 : 0 ≤ q8) => have q128 := (fun (q126 : q19 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q125 q126) q124 :); (HeckeWeil.Money.refuteLe _ _ q128 :)
   have q130 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q3)
   have q131 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q3) q130
   let q134 := q20 + HeckeWeil.Money.scale 2 (Real.log (Nat.cast (Param.d u)))
   let q135 := HeckeWeil.Money.scale 0 q18 + q134
   have q136 := HeckeWeil.Money.payRight _ _ _ q135 _ (@HeckeWeil.Money.payRight 90099 q76 _ q91 _ (@HeckeWeil.Money.payLeft 90099 q27 _ _ _ (@HeckeWeil.Money.payLeaf 90099 90099 _)))
   have q137 := HeckeWeil.Money.payLeft _ _ _ q95 _ (@HeckeWeil.Money.payRight 90099 _ _ q79 q15 (@HeckeWeil.Money.payRight 90099 _ _ q41 q15 (@HeckeWeil.Money.payLeaf 5910001 90099 q15)))
   have q138 := HeckeWeil.Money.payLeft _ _ _ (q135 + (q91 + q76)) _ q137
   have q139 := HeckeWeil.Money.DB.rpPos _ q12 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q140 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q12)
   have q141 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) q140
   have q142 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) q141
   have q143 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) q142
   have q144 := HeckeWeil.Money.Translate.yes _ _ q143 (Param.r_eq u)
   have q145 := HeckeWeil.Money.DB.logPosLe _ _ q139 (HeckeWeil.Money.flipEq _ _ q144)
   have q146 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q121 _ q136) q138 q145
   have q148 := HeckeWeil.Money.payRight _ _ _ q91 _ (@HeckeWeil.Money.payRight 1 _ _ q27 q28 (@HeckeWeil.Money.payLeaf 1 1 q28))
   let q149 := q41 + HeckeWeil.Money.scale 6000100 q15
   let q150 := q79 + q149
   let q151 := q150 + q95
   have q152 := HeckeWeil.Money.payRight _ _ _ q151 _ (HeckeWeil.Money.payRight _ _ _ q135 _ q148)
   have q153 := HeckeWeil.Money.stepTL _ _ _ q139 (HeckeWeil.Money.flipEq _ _ q144)
   have q154 := HeckeWeil.Money.Translate.rpowN (Param.X u) 6000100
   have q155 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) (HeckeWeil.Money.NormLemma.qp_nat 6000099)
   have q156 := HeckeWeil.Money.NormLemma.tr _ _ _ q155 (HeckeWeil.Money.NormLemma.rpnat q2 6000099)
   have q157 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q2 (Nat.cast (OfNat.ofNat (nat_lit 6000100)))) _ q154 q156
   have q158 := HeckeWeil.Money.Translate.r_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q3) q157
   have q159 := HeckeWeil.Money.Translate.yes _ _ q158 (Param.W_real u)
   have q160 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.DB.evenPos _ 6000100 q153) (HeckeWeil.Money.flipEq _ _ q159)
   have q161 := HeckeWeil.Money.payLe _ _ _ _ _ _ q152 (@HeckeWeil.Money.payRight 1 _ _ q151 q18 (@HeckeWeil.Money.payLeft 1 q135 _ _ q18 (@HeckeWeil.Money.payLeft 1 _ _ q134 q18 (HeckeWeil.Money.payLeaf 0 1 q18)))) q160
   have q162 := HeckeWeil.Money.payRight _ _ _ q150 _ (@HeckeWeil.Money.payRight 1 q10 _ q6 _ (@HeckeWeil.Money.payLeft 1 _ q50 _ _ (@HeckeWeil.Money.payLeaf 1 1 _)))
   let q163 := HeckeWeil.Money.scale 1 q18 + q134
   have q164 := HeckeWeil.Money.payLeft _ _ _ (q163 + (q91 + q29)) _ q162
   have q165 := HeckeWeil.Money.DB.evenPos _ 59000 (HeckeWeil.Money.DB.evenPos _ 100 q153)
   have q166 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q5) q165
   have q168 := HeckeWeil.Money.payLeft _ _ _ (q163 + q63) _ (@HeckeWeil.Money.payLeft 90099 q150 _ q11 _ (@HeckeWeil.Money.payLeft 90099 q79 q13 q149 _ (@HeckeWeil.Money.payLeaf 0 90099 _)))
   have q177 := fun (q169 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q170 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q172 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q169 :); have q173 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 48045692 _))) q170 :); have q176 := (fun (q171 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q174 := (HeckeWeil.Money.stepTL _ _ _ q173 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _
     (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q171) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q172 q174) :) :);
     (HeckeWeil.Money.refuteLe _ _ q176 :)
   have q178 := HeckeWeil.Money.protectCut _ q177 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have q179 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q180 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
     (HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
     (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
   have q181 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q180
   have q182 := HeckeWeil.Money.NormLemma.tr _ _ _ q181 (@HeckeWeil.Money.NormLemma.ti1' _)
   have q183 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q182
   have q184 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q183) (HeckeWeil.Money.NormLemma.rr q12)
   have q185 := HeckeWeil.Money.Translate.yes _ _ q184 (Param.t_big u)
   have q186 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q185
   have q187 := HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payZero 90099 _) q168 (HeckeWeil.Money.DB.mulPP _ _ q178 q186)
   have q188 := HeckeWeil.Money.payRight _ _ _ q22 _ (@HeckeWeil.Money.payLeft 1 q62 _ q29 q26 (@HeckeWeil.Money.payRight 1 _ _ q25 q26 (@HeckeWeil.Money.payLeaf 0 1 q26)))
   let q189 := q13 + q149 + q11
   have q195 := fun (q190 : 0 < q19) (q191 : 0 ≤ q2) => have q194 := (fun (q192 : @LE.le ℝ _ (Nat.cast (Param.d u)) 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q191 q192) q190 :); (HeckeWeil.Money.refuteLe _ _ q194 :)
   have q196 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q2)
   have q197 := HeckeWeil.Money.Translate.rpowN (Param.X u) 10000
   have q198 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) (HeckeWeil.Money.NormLemma.qp_nat 9999)
   have q199 := HeckeWeil.Money.NormLemma.tr _ _ _ q198 (HeckeWeil.Money.NormLemma.rpnat q2 9999)
   have q200 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q2 (Nat.cast (OfNat.ofNat (nat_lit 10000)))) _ q197 q199
   have q201 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.r_eq _ _ _ _ q99 q200) (Param.d_real u)
   have q207 := fun (q1 : (¬Nat.cast (Param.d u) * (q2 / q3) ≤ 1 / Param.P u ^ 59000 :)) => have q114 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q113 q1) :); have q115 := (HeckeWeil.Money.DB.mulLogP _ _
     (HeckeWeil.Money.stepLT _ _ _ q98 q114) :); have q116 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q90 q97 (HeckeWeil.Money.weakenEq _ _ q115) :); have q132 := (HeckeWeil.Money.protectCut _ q129
     (HeckeWeil.Money.stepLT _ _ _ q98 q114) q131 :); have q133 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q132) :); have q147 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q96 q123 q133) q146 :);
     have q167 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q164 (@HeckeWeil.Money.payRight 1 _ _ _ q24 (@HeckeWeil.Money.payRight 1 _ q63 q163 q24 (@HeckeWeil.Money.payLeft 1 q91 q62 q29 q24 q88))) (HeckeWeil.Money.DB.logPosLt _ _ q166 q114) :);
     have q202 := (HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.protectCut _ q195 q132 q196) (HeckeWeil.Money.weakenEq _ _ q201) :); have q203 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ _ _
     (@HeckeWeil.Money.payLeft 1 q22 q163 q63 _ (@HeckeWeil.Money.payRight 1 q21 q134 _ _ (HeckeWeil.Money.payRight _ _ _ q20 _ q119)))) (HeckeWeil.Money.payRight _ _ _ q189 _ q188) q202 :); have q204 := (HeckeWeil.Money.stepTT _ _ _
     (HeckeWeil.Money.stepLT _ _ _ q161 q167) (HeckeWeil.Money.stepTL _ _ _ q187 q203) :); have q205 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q116 q147) q204 :);
     (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q87 q205) :)
   exact Classical.byContradiction q207)

/-- Simultaneous gate to translate all tag directions by minus one vertex.
Orientation chosen for the left action: on readings precompose by inverse. -/
lemma gate (i : Vertex u) : ∃ g : Gate,
    (∀ w, p.b (g⁻¹ w) = p.b w) ∧
    ∀ (q : Key u) (e : Dir u),
      prob (fun w => p.tag q e (g⁻¹ w) ≠ p.tag q (e - dir i) w) ≤ 1/u.P^59000 := by
  obtain ⟨g, hg⟩ := p.full.balanced.exists_gate (p.full.balanced.equiv (rotate i))
  have hm (w) : p.m (g w) = ((p.m w).1 - step i (p.b w), (p.m w).2) :=
    congrArg Prod.fst (hg w)
  have hb (w) : p.b (g w) = p.b w := congrArg Prod.snd (hg w)
  refine ⟨g⁻¹, ?_⟩
  rw [inv_inv]
  refine ⟨hb, fun q e => (prob_mono ?_).trans (boundary p)⟩
  intro w h
  by_contra! hx
  rw [Packet.tag, hm, hb, Packet.tag] at h
  exact h (tag_sub _ _ _ _ _ _ hx)

end OAI.NumberTheory.ShaFiniteness.Edge
