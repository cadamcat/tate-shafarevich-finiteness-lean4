-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.Edge.Rays

/- Modified from ShaFiniteness.Edge.Shift; see also credits in ShaFiniteness. -/

/-!
# Box shifts

A simultaneous finite gate across all cells, with mismatch probability controlled
by a small boundary layer.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.EdgeV

open OAI.NumberTheory.HeckeWeil.AR

/-- Vertices of the direction cube. -/
abbrev Vertex (u : ParamV) := Fin u.d → Fin 2

variable {u : ParamV}

def dir (i : Vertex u) : Dir u := fun k => i k

lemma edge {i j : Vertex u} (h : i ≠ j) : IsEdgeV (dir i - dir j) := by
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
                      let q2 : ℝ := Nat.cast (ParamV.d u)
                      have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                      let q4 := Real.log (ParamV.P u ^ 100)
                      let q5 : ℝ := Nat.cast u.base.t
                      let q6 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q5)
                      let q7 := HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999964158228433401012112634484286515570171445074700 q6
                      let q8 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999928316456866802024225268968573031140342890496 q4 + q7
                      let q9 := q5 * Real.log (HeckeWeil.Money.NormLemma.qp 1 0)
                      let q10 := Real.log q9
                      let q11 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 q10
                      let q12 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log q5)
                      let q13 := q12 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log (Real.exp
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                      let q14 := q11 + q13
                      let q15 := q8 + q14
                      let q16 : ℝ := Nat.cast (Param.r u.base)
                      let q17 := Real.log (q16 ^ 100)
                      let q18 := HeckeWeil.Money.scale 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999641582284334010121126344842865155701714450747 q17
                      let q19 := Real.log (ParamV.P u)
                      let q20 := Real.log q16
                      let q21 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log q20)
                      let q22 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log q19) + q21
                      let q23 := q18 + q22
                      let q24 := Real.log (ParamV.P u ^ 95)
                      have q25 := HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999928316456866802024225268968573031140342890496 q24
                      let q26 := Real.log q2
                      let q27 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999928316456866802024225268968573031140342890496 q26
                      have q28 := HeckeWeil.Money.payLeft _ _ _ q23 _ (HeckeWeil.Money.payRight _ _ _ q27 _ q25)
                      let q29 := HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999964158228433401012112634484286515570171445074700 q20
                      let q30 := HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992831645686680202422526896857303114034289049600 q19 + q29
                      let q31 := HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999964158228433401012112634484286515570171445074700 q9
                      let q32 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q31
                      let q33 := Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q2)
                      let q34 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999928316456866802024225268968573031140342890496 q33
                      let q35 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999928906166208676010582450996767710394653343744 (Real.log (Real.log
                        (HeckeWeil.Money.NormLemma.qp 1 0))) + q34
                      let q36 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999928906166208676010582450996767710394653343744 (Real.log 1) + q35
                      let q37 := q32 + q36
                      let q38 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000004388961968546264301750605686654946391359488
                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q30 + q37
                      have q39 := HeckeWeil.Money.payRight _ _ _ q38 _ (HeckeWeil.Money.payLeft _ _ _ q15 _ q28)
                      have q40 := HeckeWeil.Money.payRight _ _ _
                        (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000004388961968546264301750605686654946391359488
                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                        (@HeckeWeil.Money.payLeft 808170621437228850725514692650449502207999999999999999999999999999999999999999999999999999999999993190063402346192301400552014437958332574597120 _ _ q29 q19
                        (@HeckeWeil.Money.payLeaf 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992831645686680202422526896857303114034289049600 808170621437228850725514692650449502207999999999999999999999999999999999999999999999999999999999993190063402346192301400552014437958332574597120 q19))
                      let q41 := HeckeWeil.Money.scale 0 q24
                      let q42 := q27 + q41
                      let q43 := q42 + q23
                      let q44 := q43 + q15
                      have q45 := HeckeWeil.Money.payLeft _ _ _ q44 _ (HeckeWeil.Money.payLeft _ _ _ q37 _ q40)
                      let q46 := HeckeWeil.Money.scale 1658876538739575009383951211229870030847999999999999999999999999999999999999999999999999999999999986021709089026394723927448871741072366863646720 q19
                      let q47 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000004388961968546264301750605686654946391359488
                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (q46 + q29) + q37 + q44
                      have q48 := HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999928316456866802024225268968573031140342890496 95 (q38 + q44) q47 q19 q45
                      have q49 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog (ParamV.P u) 95)
                      have q50 := HeckeWeil.Money.payLeaf 0 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999964158228433401012112634484286515570171445074700 q20
                      have q51 := HeckeWeil.Money.payRight _ _ _
                        (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000004388961968546264301750605686654946391359488
                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payRight _ _ _ q46 _ q50)
                      have q52 := HeckeWeil.Money.payLeft _ _ _ q44 _ (HeckeWeil.Money.payLeft _ _ _ q37 _ q51)
                      let q53 := HeckeWeil.Money.scale 0 q20
                      let q54 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000004388961968546264301750605686654946391359488
                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (q46 + q53) + q37
                      have q55 := HeckeWeil.Money.payScale 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999641582284334010121126344842865155701714450747 100 (q54 + q44) q47 q20 q52
                      have q56 := HeckeWeil.Money.payLeft _ _ _ q15 _
                        (@HeckeWeil.Money.payRight 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999641582284334010121126344842865155701714450747 q23 _ q42 q17
                        (@HeckeWeil.Money.payLeft 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999641582284334010121126344842865155701714450747 q18 _ q22 q17
                        (@HeckeWeil.Money.payLeaf 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999641582284334010121126344842865155701714450747 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999641582284334010121126344842865155701714450747 q17)))
                      have q57 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q16 100)
                      have q58 := HeckeWeil.Money.payLe _ _ _ _ _ _ q55 (HeckeWeil.Money.payRight _ _ _ q54 _ q56) q57
                      have q59 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q39 q48 q49) q58
                      have q60 := HeckeWeil.Money.payRight _ _ _
                        (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000004388961968546264301750605686654946391359488
                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                        (@HeckeWeil.Money.payLeft 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992831645686680202422526896857303114034289049600 _ q46 q53 q19
                        (@HeckeWeil.Money.payLeaf 808170621437228850725514692650449502207999999999999999999999999999999999999999999999999999999999993190063402346192301400552014437958332574597120 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992831645686680202422526896857303114034289049600 q19))
                      let q61 := HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999283164568668020242252689685730311403428901494 q17 + q22
                      let q62 := q42 + q61
                      let q63 := q62 + q15
                      have q64 := HeckeWeil.Money.payLeft _ _ _ q63 _ (HeckeWeil.Money.payLeft _ _ _ q37 _ q60)
                      let q65 := HeckeWeil.Money.scale 808170621437228850725514692650449502207999999999999999999999999999999999999999999999999999999999993190063402346192301400552014437958332574597120 q19
                      let q66 := q65 + q53
                      let q67 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000004388961968546264301750605686654946391359488
                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q66 + q37
                      have q68 := HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999928316456866802024225268968573031140342890496 100 (q67 + q63) (q54 + q63) q19 q64
                      have q69 := HeckeWeil.Money.payRight _ _ _ q62 _
                        (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999928316456866802024225268968573031140342890496 q8 _ q14 q4
                        (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999928316456866802024225268968573031140342890496 _ _ q7 q4
                        (@HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999928316456866802024225268968573031140342890496 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999928316456866802024225268968573031140342890496 q4)))
                      have q70 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog (ParamV.P u) 100)
                      have q71 := HeckeWeil.Money.payLe _ _ _ _ _ _ q68 (HeckeWeil.Money.payRight _ _ _ q67 _ q69) q70
                      have q72 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                      have q73 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000004388961968546264301750605686654946391359488 (Real.log
                        (HeckeWeil.Money.NormLemma.qp 1 0))) _ q72
                      have q74 := HeckeWeil.Money.payLeft _ _ _ q37 _ (HeckeWeil.Money.payLeft _ _ _ q66 _ q73)
                      let q75 := HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999856632913733604048450537937146062280685780992 q4
                      let q76 := q75 + q7
                      let q77 := q62 + (q76 + q14)
                      let q78 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000004388961968546264301750605686654946391359488
                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q66
                      let q79 := q78 + q37
                      let q80 := q79 + q77
                      have q81 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q80 (q67 + q77) 1
                        (HeckeWeil.Money.payLeft _ _ _ q77 _ q74)
                      have q82 := HeckeWeil.Money.payRight _ _ _ q78 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q32 _ q36 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q31 _
                        (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
                      have q83 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 1 q80 (q78 + (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q31 + q36) + q77)
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ q77 _ q82)
                      have q84 := HeckeWeil.Money.payLe _ _ _ _ _ _ q81 q83 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
                      have q85 := HeckeWeil.Money.payRight _ _ _ q76 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q13 _ q11 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q12 _
                        (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
                      have q86 := HeckeWeil.Money.payRight _ _ _ q79 _ (HeckeWeil.Money.payRight _ _ _ q62 _ q85)
                      have q87 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q77 _ q82) q86 (@HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
                      have q88 := HeckeWeil.Money.stepLL _ _ _ q71 (HeckeWeil.Money.stepLL _ _ _ q84 q87)
                      have q89 := HeckeWeil.Money.payRight _ _ _ q78 _
                        (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999928906166208676010582450996767710394653343744 q36 _ q32 _
                        (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999928906166208676010582450996767710394653343744 _ _ q35 _
                        (@HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999928906166208676010582450996767710394653343744 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999928906166208676010582450996767710394653343744 _)))
                      let q90 := q11 + (q12 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (Real.exp
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
                      let q91 := q62 + (q76 + q90)
                      have q92 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999928906166208676010582450996767710394653343744 _)
                        (HeckeWeil.Money.payLeft _ _ _ q91 _ q89) (HeckeWeil.Money.flipEq _ _ Real.log_one)
                      have q93 := HeckeWeil.Money.payLeaf 0 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999964158228433401012112634484286515570171445074700 q9
                      have q94 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q93
                      have q95 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999857812332417352021164901993535420789306687488
                        (Real.log 1) + q35) _ q94
                      have q96 := HeckeWeil.Money.payLeft _ _ _ q91 _ (HeckeWeil.Money.payRight _ _ _ q78 _ q95)
                      have q97 := HeckeWeil.Money.payRight _ _ _ q62 _
                        (@HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999964158228433401012112634484286515570171445074700 q76 _ q90 q6
                        (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999964158228433401012112634484286515570171445074700 q7 _ q75 q6
                        (@HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999964158228433401012112634484286515570171445074700 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999964158228433401012112634484286515570171445074700 q6)))
                      let q98 := HeckeWeil.Money.scale 0 q9
                      let q99 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q98
                      let q100 := q78 + (q99 + (HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999857812332417352021164901993535420789306687488 (Real.log 1) + q35))
                      have q101 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                      have q102 := HeckeWeil.Money.DB.rpLog _ _ _ (HeckeWeil.Money.NormLemma.rr q9) q101
                      have q103 := HeckeWeil.Money.payLe _ _ _ _ _ _ q96 (HeckeWeil.Money.payRight _ _ _ q100 _ q97) (HeckeWeil.Money.flipEq _ _ q102)
                      have q104 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999928316456866802024225268968573031140342890496
                        (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                      have q105 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999857812332417352021164901993535420789306687488
                        (Real.log 1)) _ (HeckeWeil.Money.payLeft _ _ _ q34 _ q104)
                      have q106 := HeckeWeil.Money.payRight _ _ _ q78 _ (HeckeWeil.Money.payRight _ _ _ q99 _ q105)
                      let q107 := HeckeWeil.Money.scale 0 q26
                      let q108 := q107 + q41
                      let q109 := q108 + q61
                      let q110 := q75 + HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999928316456866802024225268968573031140342890149400 q6
                      let q111 := q110 + q90
                      let q112 := q109 + q111
                      have q113 := HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999928316456866802024225268968573031140342890496 q26
                      have q114 := HeckeWeil.Money.payLeft _ _ _ q61 _ (HeckeWeil.Money.payLeft _ _ _ q41 _ q113)
                      have q115 := HeckeWeil.Money.payRight _ _ _ q100 _ (HeckeWeil.Money.payLeft _ _ _ q111 _ q114)
                      have q116 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q112 _ q106) q115
                      have q117 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999928316456866802024225268968573031140342890496 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999928316456866802024225268968573031140342890496 q33
                      have q118 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q117
                      have q119 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999857812332417352021164901993535420789306687488
                        (Real.log 1)) _ q118
                      have q120 := HeckeWeil.Money.payRight _ _ _ q78 _ (HeckeWeil.Money.payRight _ _ _ q99 _ q119)
                      have q129 := fun (q121 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q122 : HeckeWeil.Money.scale 10000 (Real.log
                        (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q124 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                        (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q121 :);
                        have q125 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _)))
                        (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) q122 :); have q128 := (fun (q123 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) =>
                        have q126 := (HeckeWeil.Money.stepTL _ _ _ q125 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _))
                        (@HeckeWeil.Money.payZero 10000 _) q123) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q124 q126) :) :); (HeckeWeil.Money.refuteLe _ _ q128 :)
                      have q130 := HeckeWeil.Money.protectCut _ q129 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                      have q131 := HeckeWeil.Money.DB.rpPos _ q5 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                      have q132 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q5 q5
                        (@HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr q5)))
                      have q133 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q16) q132
                      have q134 := HeckeWeil.Money.Translate.yes _ _ q133 (Param.r_eq u.base)
                      have q135 := HeckeWeil.Money.stepTL _ _ _ q131 (HeckeWeil.Money.flipEq _ _ q134)
                      have q136 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q16 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100) (@HeckeWeil.Money.NormLemma.tr _ _ _
                        (@HeckeWeil.Money.NormLemma.co₂ _ q16 q16 _ _ (HeckeWeil.Money.NormLemma.rr q16) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat q16 99))
                      have q137 := HeckeWeil.Money.Translate.r_le _ _ _ _ q136 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
                      have q138 := HeckeWeil.Money.Translate.yes _ _ q137 (@And.left _ _ (@ParamV.P_bounds u))
                      have q139 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 100 q135) q138
                      have q140 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (ParamV.P u)) (HeckeWeil.Money.NormLemma.qp_nat 99)
                      have q141 := HeckeWeil.Money.NormLemma.tr _ _ _ q140 (HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 99)
                      have q142 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (ParamV.P u) 100) q141
                      have q143 := HeckeWeil.Money.Translate.r_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) q142
                      have q144 := HeckeWeil.Money.Translate.yes _ _ q143 (ParamV.d_real u)
                      have q145 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 100 q139) (HeckeWeil.Money.flipEq _ _ q144)
                      have q146 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q130 q145)
                      have q147 := HeckeWeil.Money.payLe _ _ _ _ _ _ q116 (HeckeWeil.Money.payLeft _ _ _ q112 _ q120) (HeckeWeil.Money.flipEq _ _ q146)
                      have q148 := HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 (Real.log q5)
                      have q149 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (Real.exp
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q148
                      have q150 := HeckeWeil.Money.payRight _ _ _ q110 _ (HeckeWeil.Money.payRight _ _ _ q11 _ q149)
                      let q151 := q99 + (HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999857812332417352021164901993535420789306687488
                        (Real.log 1) + (HeckeWeil.Money.scale 0 (Real.log (Real.log
                        (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999856632913733604048450537937146062280685780992 q33))
                      let q152 := q78 + q151
                      have q153 := HeckeWeil.Money.payRight _ _ _ q152 _ (HeckeWeil.Money.payRight _ _ _ q109 _ q150)
                      have q154 := HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                      have q155 := HeckeWeil.Money.payLeft _ _ _
                        (HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999856632913733604048450537937146062280685780992 q33) _ q154
                      have q156 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999857812332417352021164901993535420789306687488
                        (Real.log 1)) _ q155
                      have q157 := HeckeWeil.Money.payRight _ _ _ q78 _ (HeckeWeil.Money.payRight _ _ _ q99 _ q156)
                      have q158 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q153 (HeckeWeil.Money.payLeft _ _ _ q112 _ q157)
                      have q159 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 q10
                      have q160 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log q5) + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (Real.exp
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q159
                      have q161 := HeckeWeil.Money.payRight _ _ _ q109 _ (HeckeWeil.Money.payRight _ _ _ q110 _ q160)
                      have q162 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                      have q163 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
                        (HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                        (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                      have q164 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q163
                      have q165 := HeckeWeil.Money.NormLemma.tr _ _ _ q164 (@HeckeWeil.Money.NormLemma.ti1' _)
                      have q166 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q165
                      have q167 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q166) (HeckeWeil.Money.NormLemma.rr q5)
                      have q168 := HeckeWeil.Money.Translate.yes _ _ q167 (Param.t_big u.base)
                      have q169 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q168
                      have q170 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q169 q130)
                      have q171 := HeckeWeil.Money.payLe _ _ _ _ _ _ q158 (HeckeWeil.Money.payRight _ _ _ q152 _ q161) (HeckeWeil.Money.flipEq _ _ q170)
                      have q172 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 (Real.log (Real.exp
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                      have q173 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log q5)) _ q172
                      have q174 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 q10) _ q173
                      have q175 := HeckeWeil.Money.payRight _ _ _ q109 _ (HeckeWeil.Money.payRight _ _ _ q110 _ q174)
                      have q176 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log (Real.exp
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q148
                      have q177 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 q10) _ q176
                      have q178 := HeckeWeil.Money.payRight _ _ _ q109 _ (HeckeWeil.Money.payRight _ _ _ q110 _ q177)
                      have q179 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q152 _ q175) (HeckeWeil.Money.payRight _ _ _ q152 _ q178) (@HeckeWeil.Money.DB.logPosLe _ q5 (@Real.exp_pos _) q168)
                      have q180 := HeckeWeil.Money.stepLL _ _ _ q147 (HeckeWeil.Money.stepLL _ _ _ q171 q179)
                      have q181 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q92 q103) q180
                      have q182 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q59 q88) q181
                      let q183 := HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 q10 + q13
                      have q184 := HeckeWeil.Money.payLeft _ _ _ q183 _
                        (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999964158228433401012112634484286515570171445074700 q7 _ q75 q6
                        (@HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999964158228433401012112634484286515570171445074700 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999964158228433401012112634484286515570171445074700 q6))
                      have q185 := HeckeWeil.Money.payRight _ _ _ q152 _ (HeckeWeil.Money.payRight _ _ _ q109 _ q184)
                      let q186 := q76 + q183
                      have q187 := HeckeWeil.Money.payLeft _ _ _ (q109 + q186) _
                        (@HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999964158228433401012112634484286515570171445074700 q78 _ q151 q20
                        (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999964158228433401012112634484286515570171445074700 q66 _ _ q20
                        (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999964158228433401012112634484286515570171445074700 q53 q29 q65 q20 q50)))
                      have q188 := HeckeWeil.Money.DB.logPosLe _ _ q131 (HeckeWeil.Money.flipEq _ _ q134)
                      have q189 := HeckeWeil.Money.payRight _ _ _ q108 _
                        (@HeckeWeil.Money.payLeft 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999641582284334010121126344842865155701714450747 q18 _ q22 q17
                        (@HeckeWeil.Money.payLeaf 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999641582284334010121126344842865155701714450747 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999641582284334010121126344842865155701714450747 q17))
                      have q190 := HeckeWeil.Money.payRight _ _ _
                        (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000004388961968546264301750605686654946391359488
                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (q65 + q29) + q151) _ (HeckeWeil.Money.payLeft _ _ _ q186 _ q189)
                      have q191 := HeckeWeil.Money.payRight _ _ _
                        (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000004388961968546264301750605686654946391359488
                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                        (@HeckeWeil.Money.payLeft 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999641582284334010121126344842865155701714450747 q65 _ q29 q19
                        (@HeckeWeil.Money.payLeaf 808170621437228850725514692650449502207999999999999999999999999999999999999999999999999999999999993190063402346192301400552014437958332574597120 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999641582284334010121126344842865155701714450747 q19))
                      let q192 := q108 + q23
                      have q193 := HeckeWeil.Money.payLeft _ _ _ (q192 + q186) _ (HeckeWeil.Money.payLeft _ _ _ q151 _ q191)
                      have q194 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.DB.evenPos _ 100 q135) q138
                      have q195 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q185 q187 q188) (HeckeWeil.Money.payLe _ _ _ _ _ _ q190 q193 q194)
                      have q196 := HeckeWeil.Money.payLeft _ _ _ q183 _
                        (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999928316456866802024225268968573031140342890496 _ q75 q7 q4
                        (@HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999928316456866802024225268968573031140342890496 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999928316456866802024225268968573031140342890496 q4))
                      let q197 := HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992831645686680202422526896857303114034289047867 q19 + q29
                      let q198 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000004388961968546264301750605686654946391359488
                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q197
                      let q199 := q198 + q151
                      have q200 := HeckeWeil.Money.payRight _ _ _ q199 _ (HeckeWeil.Money.payRight _ _ _ q192 _ q196)
                      have q201 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.DB.evenPos _ 100 q139) (HeckeWeil.Money.flipEq _ _ q144)
                      have q202 := HeckeWeil.Money.payLe _ _ _ _ _ _ q200
                        (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999928316456866802024225268968573031140342890496 _ _ q199 q26
                        (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999928316456866802024225268968573031140342890496 q192 q43 _ q26
                        (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999928316456866802024225268968573031140342890496 q108 q42 q23 q26
                        (HeckeWeil.Money.payLeft _ _ _ q41 _ q113)))) q201
                      let q203 := q8 + q183
                      let q204 := q43 + q203
                      have q205 := HeckeWeil.Money.payZero 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999964158228433401012112634484286515570171445074700 (q199 + q204)
                      have q206 := HeckeWeil.Money.payLeft _ _ _ q204 _
                        (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999964158228433401012112634484286515570171445074700 q151 _ q198 q9
                        (@HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999964158228433401012112634484286515570171445074700 q99 q32 _ q9 q94))
                      have q207 := HeckeWeil.Money.payLt _ _ _ _ _ _ q205 q206 (HeckeWeil.Money.DB.mulPP _ _ q169 q130)
                      have q208 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q117
                      have q209 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999857812332417352021164901993535420789306687488
                        (Real.log 1)) _ q208
                      have q210 := HeckeWeil.Money.payRight _ _ _ q198 _ (HeckeWeil.Money.payRight _ _ _ q32 _ q209)
                      have q211 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (ParamV.P u)) (HeckeWeil.Money.NormLemma.qp_nat 94)
                      have q212 := HeckeWeil.Money.NormLemma.tr _ _ _ q211 (HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 94)
                      have q213 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (ParamV.P u) 95) q212
                      have q214 := HeckeWeil.Money.NormLemma.co Real.log _ _ (HeckeWeil.Money.NormLemma.qp_nat 1)
                      have q215 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) q214
                      have q216 := HeckeWeil.Money.NormLemma.ticomm q2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                      have q217 := HeckeWeil.Money.Translate.r_le _ _ _ _ q213 (HeckeWeil.Money.NormLemma.tr _ _ _ q215 q216)
                      have q222 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999928906166208676010582450996767710394653343744 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999928906166208676010582450996767710394653343744
                        (Real.log 1)
                      let q223 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q34
                      have q224 := HeckeWeil.Money.payRight _ _ _ q32 _ (HeckeWeil.Money.payLeft _ _ _ q223 _ q222)
                      let q225 := q27 + HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999928316456866802024225268968573031140342890496 q24
                      let q226 := q225 + q23
                      let q227 := q226 + q203
                      have q228 := HeckeWeil.Money.payLeft _ _ _ q227 _ (HeckeWeil.Money.payRight _ _ _ q198 _ q224)
                      let q229 := q32 + (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999928906166208676010582450996767710394653343744 (Real.log 1) + q223)
                      have q230 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000004388961968546264301750605686654946391359488 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999928906166208676010582450996767710394653343744
                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                      have q231 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1) _ q230
                      have q232 := HeckeWeil.Money.payLeft _ _ _ q229 _ (HeckeWeil.Money.payLeft _ _ _ q197 _ q231)
                      let q233 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999933295128177222274884201602454365341044703232
                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q197
                      have q234 := HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999928906166208676010582450996767710394653343744 1 (q198 + q229 + q227)
                        (q233 + q229 + q227) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q227 _ q232)
                      have q235 := HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999928906166208676010582450996767710394653343744 (Real.log (Real.log
                        (HeckeWeil.Money.NormLemma.qp 1 0)))
                      have q236 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999928906166208676010582450996767710394653343744
                        (Real.log 1)) _ (HeckeWeil.Money.payLeft _ _ _ q34 _ q235)
                      have q237 := HeckeWeil.Money.payRight _ _ _ q233 _ (HeckeWeil.Money.payRight _ _ _ q32 _ q236)
                      have q238 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q234 (HeckeWeil.Money.payLeft _ _ _ q227 _ q237)
                      have q239 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                      let q242 := HeckeWeil.Money.scale 100 q20
                      let q244 := HeckeWeil.Money.scale 100 q19
                      let q248 := Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q26
                      let q257 := HeckeWeil.Money.scale 3862 q33
                      let q258 := q257 + HeckeWeil.Money.scale 3862 q26
                      let q259 := HeckeWeil.Money.scale 3862 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q258
                      let q260 := HeckeWeil.Money.scale 1931000 q6
                      let q261 := HeckeWeil.Money.scale 3862 q4 + q260
                      let q262 := HeckeWeil.Money.scale 19310 q17
                      have q263 := HeckeWeil.Money.payLeft _ _ _ q262 _ (HeckeWeil.Money.payLeaf 0 3862 q24)
                      have q264 := HeckeWeil.Money.payRight _ _ _ q259 _ (HeckeWeil.Money.payLeft _ _ _ q261 _ q263)
                      let q265 := HeckeWeil.Money.scale 386200 q19
                      let q266 := HeckeWeil.Money.scale 13862 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q265
                      let q267 := HeckeWeil.Money.scale 1931000 q20
                      let q268 := HeckeWeil.Money.scale 1931000 q9
                      let q269 := q268 + HeckeWeil.Money.scale 3862 (Real.log 1)
                      let q270 := q267 + q269
                      let q271 := HeckeWeil.Money.scale 6931 1 + q266 + q270
                      have q272 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 13862 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 386200 366890 q19)
                      have q273 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1) _ q272
                      let q274 := q41 + q262
                      let q275 := q274 + q261
                      let q276 := q259 + q275
                      have q277 := HeckeWeil.Money.payLeft _ _ _ q276 _ (HeckeWeil.Money.payLeft _ _ _ q270 _ q273)
                      let q278 := HeckeWeil.Money.scale 6931 1 + (HeckeWeil.Money.scale 13862 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 753090 q19)
                      let q279 := q278 + q270 + q276
                      have q280 := HeckeWeil.Money.payScale 3862 95 (q271 + q276) q279 q19 q277
                      have q282 := HeckeWeil.Money.payLeft _ _ _ q276 _ (@HeckeWeil.Money.payRight 1931000 _ q270 q278 q20 (@HeckeWeil.Money.payLeft 1931000 q53 q267 q269 q20 (@HeckeWeil.Money.payLeaf 0 1931000 q20)))
                      let q283 := q53 + q269
                      let q284 := q278 + q283
                      have q285 := HeckeWeil.Money.payScale 19310 100 (q284 + q276) q279 q20 q282
                      have q286 := HeckeWeil.Money.payRight _ _ _ q259 _ (@HeckeWeil.Money.payLeft 19310 q274 _ q261 q17 (@HeckeWeil.Money.payRight 19310 q262 _ q41 q17 (@HeckeWeil.Money.payLeaf 19310 19310 q17)))
                      have q288 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 13862 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 366890 386200 q19)
                      have q289 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1) _ q288
                      let q290 := q41 + HeckeWeil.Money.scale 38620 q17
                      let q291 := q259 + (q290 + q261)
                      have q292 := HeckeWeil.Money.payLeft _ _ _ q291 _ (HeckeWeil.Money.payLeft _ _ _ q283 _ q289)
                      let q293 := HeckeWeil.Money.scale 13862 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 366890 q19
                      let q294 := HeckeWeil.Money.scale 6931 1 + q293
                      let q295 := q294 + q283
                      have q296 := HeckeWeil.Money.payScale 3862 100 (q295 + q291) (q284 + q291) q19 q292
                      have q297 := HeckeWeil.Money.payRight _ _ _ q259 _ (@HeckeWeil.Money.payRight 3862 q261 _ q290 q4 (@HeckeWeil.Money.payLeft 3862 _ _ q260 q4 (@HeckeWeil.Money.payLeaf 3862 3862 q4)))
                      have q300 := HeckeWeil.Money.payRight _ _ _ q294 _ (@HeckeWeil.Money.payRight 3862 q269 _ q53 _ (@HeckeWeil.Money.payRight 3862 _ _ q268 _ (@HeckeWeil.Money.payLeaf 3862 3862 _)))
                      let q301 := HeckeWeil.Money.scale 7724 q4 + q260
                      let q302 := q290 + q301
                      let q303 := q259 + q302
                      have q305 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7724 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 0 1931000 q9)
                      have q306 := HeckeWeil.Money.payRight _ _ _ q294 _ (HeckeWeil.Money.payRight _ _ _ q53 _ q305)
                      have q307 := HeckeWeil.Money.payRight _ _ _ q259 _ (@HeckeWeil.Money.payRight 1931000 q301 _ q290 q6 (@HeckeWeil.Money.payRight 1931000 q260 _ _ q6 (@HeckeWeil.Money.payLeaf 1931000 1931000 q6)))
                      let q308 := q98 + HeckeWeil.Money.scale 7724 (Real.log 1)
                      let q309 := q53 + q308
                      let q310 := q294 + q309
                      let q312 := q290 + (HeckeWeil.Money.scale 7724 q4 + HeckeWeil.Money.scale 3862000 q6)
                      have q313 := HeckeWeil.Money.payLeaf 0 3862 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                      have q314 := HeckeWeil.Money.payLeft _ _ _ (q257 + q107) _ q313
                      have q315 := HeckeWeil.Money.payRight _ _ _ q310 _ (HeckeWeil.Money.payLeft _ _ _ q312 _ q314)
                      have q316 := HeckeWeil.Money.payRight _ _ _ q257 _ (HeckeWeil.Money.payLeaf 0 3862 q26)
                      have q317 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3862 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q316
                      have q318 := HeckeWeil.Money.payRight _ _ _ q310 _ (HeckeWeil.Money.payLeft _ _ _ q312 _ q317)
                      have q319 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@HeckeWeil.Money.payLeft 3862 q257 _ q107 q33 (@HeckeWeil.Money.payLeaf 3862 3862 q33))
                      have q320 := HeckeWeil.Money.payRight _ _ _ q310 _ (HeckeWeil.Money.payLeft _ _ _ q312 _ q319)
                      let q322 := HeckeWeil.Money.scale 7724 q33
                      let q323 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (q322 + q107)
                      let q324 := q323 + q312
                      have q325 := HeckeWeil.Money.payLeft _ _ _ q324 _ (@HeckeWeil.Money.payLeft 6931 _ q294 q309 _ (@HeckeWeil.Money.payLeft 6931 _ _ q293 _ (@HeckeWeil.Money.payLeaf 0 6931 _)))
                      let q326 := HeckeWeil.Money.scale 0 1 + q293 + q309 + q324
                      have q327 := HeckeWeil.Money.payScale 1 6931 q326 (q310 + q324) 1 q325
                      have q328 := HeckeWeil.Money.payLeaf 13862 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                      have q329 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 366890 q19) _ q328
                      have q330 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q329
                      have q331 := HeckeWeil.Money.payLeft _ _ _ q324 _ (HeckeWeil.Money.payLeft _ _ _ q309 _ q330)
                      let q332 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 23862 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 366890 q19)
                      let q333 := q332 + q309
                      have q334 := HeckeWeil.Money.payScale 1 10000 q326 (q333 + q324) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q331
                      have q337 := HeckeWeil.Money.payRight _ _ _ q323 _ (@HeckeWeil.Money.payRight 1931000 q301 _ q290 q6 (@HeckeWeil.Money.payRight 1931000 q260 _ _ q6 (@HeckeWeil.Money.payLeaf 1931000 1931000 q6)))
                      have q338 := HeckeWeil.Money.payLeft _ _ _ (q323 + q302) _ (@HeckeWeil.Money.payRight 1931000 q309 _ q332 q20 (@HeckeWeil.Money.payLeft 1931000 q53 q267 q308 q20 (@HeckeWeil.Money.payLeaf 0 1931000 q20)))
                      have q340 := HeckeWeil.Money.payLeft _ _ _ q301 _ (@HeckeWeil.Money.payRight 19310 q262 _ q41 q17 (@HeckeWeil.Money.payLeaf 19310 19310 q17))
                      let q341 := q267 + q308
                      have q342 := HeckeWeil.Money.payRight _ _ _ (q332 + q341) _ (HeckeWeil.Money.payRight _ _ _ q323 _ q340)
                      have q343 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 23862 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 366890 19310 q19)
                      have q344 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q343
                      have q345 := HeckeWeil.Money.payLeft _ _ _ (q323 + (q274 + q301)) _ (HeckeWeil.Money.payLeft _ _ _ q341 _ q344)
                      have q346 := HeckeWeil.Money.payLeft _ _ _ q260 _ (HeckeWeil.Money.payLeaf 3862 3862 q4)
                      have q347 := HeckeWeil.Money.payRight _ _ _ q323 _ (HeckeWeil.Money.payRight _ _ _ q274 _ q346)
                      let q348 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 23862 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q265)
                      let q349 := q348 + q341
                      have q350 := HeckeWeil.Money.payRight _ _ _ q349 _ (@HeckeWeil.Money.payLeft 3862 q323 _ q275 q26 (@HeckeWeil.Money.payRight 3862 _ _ _ q26 (@HeckeWeil.Money.payRight 3862 q107 _ q322 q26
                        (HeckeWeil.Money.payLeaf 0 3862 q26))))
                      have q353 := HeckeWeil.Money.payZero 1931000 (q349 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (q322 + HeckeWeil.Money.scale 3862 q26) + q275))
                      have q354 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (q322 + HeckeWeil.Money.scale 3862 q26) + q275) _
                        (@HeckeWeil.Money.payRight 1931000 q341 _ q348 q9 (@HeckeWeil.Money.payRight 1931000 q308 _ q267 q9 q305))
                      have q355 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3862 q26) _ (HeckeWeil.Money.payLeaf 3862 3862 q33)
                      have q356 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q355
                      let q357 := q348 + (q267 + (q268 + HeckeWeil.Money.scale 7724 (Real.log 1)))
                      have q358 := HeckeWeil.Money.payRight _ _ _ q357 _ (HeckeWeil.Money.payLeft _ _ _ q275 _ q356)
                      have q361 := HeckeWeil.Money.payRight _ _ _ q348 _ (@HeckeWeil.Money.payRight 3862 q269 _ q267 _ (@HeckeWeil.Money.payRight 3862 _ _ q268 _ (@HeckeWeil.Money.payLeaf 3862 3862 _)))
                      let q362 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q258
                      let q363 := HeckeWeil.Money.scale 3862 q24 + q262 + q261
                      let q364 := q362 + q363
                      have q365 := HeckeWeil.Money.payLeaf 23862 3862 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                      have q366 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payLeft _ _ _ q265 _ q365)
                      have q367 := HeckeWeil.Money.payLeft _ _ _ q364 _ (HeckeWeil.Money.payLeft _ _ _ q270 _ q366)
                      let q368 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q265) + q270
                      have q369 := HeckeWeil.Money.payScale 3862 1 (q348 + q270 + q364) (q368 + q364) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q367
                      have q370 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q369 (@HeckeWeil.Money.payRight 3862 q364 _ q368 _ (@HeckeWeil.Money.payLeft 3862 q362 q259 q363 _ (@HeckeWeil.Money.payLeft 3862 _ _ q258 _ q313)))
                      have q372 := HeckeWeil.Money.payLeaf 13862 13862 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                      have q373 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payLeft _ _ _ q265 _ q372)
                      let q374 := q259 + q363
                      have q375 := HeckeWeil.Money.payLeft _ _ _ q374 _ (HeckeWeil.Money.payLeft _ _ _ q270 _ q373)
                      have q376 := HeckeWeil.Money.payScale 6931 2 (HeckeWeil.Money.scale 0 1 + q266 + q270 + q374) (q368 + q374) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q375
                      have q377 := HeckeWeil.Money.payLeft _ _ _ q266 _ (HeckeWeil.Money.payLeaf 0 6931 1)
                      have q378 := HeckeWeil.Money.payLeft _ _ _ q374 _ (HeckeWeil.Money.payLeft _ _ _ q270 _ q377)
                      have q383 := fun (q240 : q24 = HeckeWeil.Money.scale 95 q19) (q241 : q17 = q242) (q243 : q4 = q244) (q245 : Real.log 1 = 0) (q246 : q6 = q9) (q247 : q33 = q248)
                        (q249 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q250 : q6 ≤ q20) (q251 : q17 ≤ q19) (q252 : q4 ≤ q26) (q253 : 0 < q9) (q254 : q33 < q24)
                        (q255 : Real.log 1 ≤ HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) => have q281 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                        (HeckeWeil.Money.payRight _ _ _ q271 _ q264) q280 (HeckeWeil.Money.weakenEq _ _ q240) :); have q287 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q285 (HeckeWeil.Money.payRight _ _ _ q284 _ q286)
                        (HeckeWeil.Money.flipEq _ _ q241) :); have q298 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q296 (HeckeWeil.Money.payRight _ _ _ q295 _ q297) (HeckeWeil.Money.flipEq _ _ q243) :);
                        have q299 := (HeckeWeil.Money.stepLL _ _ _ q281 (HeckeWeil.Money.stepLL _ _ _ q287 q298) :); have q304 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 3862 _)
                        (HeckeWeil.Money.payLeft _ _ _ q303 _ q300) (HeckeWeil.Money.flipEq _ _ q245) :); have q311 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q303 _ q306)
                        (HeckeWeil.Money.payRight _ _ _ q310 _ q307) (HeckeWeil.Money.flipEq _ _ q246) :); have q321 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q315 q318) q320
                        (HeckeWeil.Money.flipEq _ _ q247) :); have q335 := (HeckeWeil.Money.stepLT _ _ _ q321 (HeckeWeil.Money.payLt _ _ _ _ _ _ q327 q334 q249) :); have q336 := (HeckeWeil.Money.stepLT _ _ _
                        (HeckeWeil.Money.stepLL _ _ _ q304 q311) q335 :); have q339 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q333 _ q337) q338 q250 :); have q351 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                        (HeckeWeil.Money.payRight _ _ _ q349 _ q347) q350 q252 :); have q352 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q342 q345 q251) q351 :); have q359 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q358
                        (@HeckeWeil.Money.payRight 3862 _ _ q357 q24 (@HeckeWeil.Money.payRight 3862 q275 _ _ q24 (HeckeWeil.Money.payLeft _ _ _ q261 _ q263))) q254 :); have q360 := (HeckeWeil.Money.stepTT _ _ _
                        (HeckeWeil.Money.payLt _ _ _ _ _ _ q353 q354 q253) q359 :); have q371 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q364 _ q361) q370 q255 :); have q382 := (fun (q256 : HeckeWeil.Money.scale 2
                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) => have q379 := (HeckeWeil.Money.stepLL _ _ _ q371 (HeckeWeil.Money.payLe _ _ _ _ _ _ q376 q378 q256) :); have q380 := (HeckeWeil.Money.stepLT _ _ _
                        (HeckeWeil.Money.stepLL _ _ _ q339 q352) (HeckeWeil.Money.stepTL _ _ _ q360 q379) :); have q381 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q299 q336) q380 :); (HeckeWeil.Money.crash _ q381 :) :);
                        (HeckeWeil.Money.refuteLe _ _ q382 :)
                      let q398 := HeckeWeil.Money.scale 1931 q33 + HeckeWeil.Money.scale 1931 q26
                      let q399 := HeckeWeil.Money.scale 1931 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q398
                      let q400 := HeckeWeil.Money.scale 965500 q6
                      let q401 := HeckeWeil.Money.scale 1931 q4 + q400
                      let q402 := HeckeWeil.Money.scale 9655 q17
                      have q403 := HeckeWeil.Money.payLeft _ _ _ q402 _ (HeckeWeil.Money.payLeaf 0 1931 q24)
                      have q404 := HeckeWeil.Money.payRight _ _ _ q399 _ (HeckeWeil.Money.payLeft _ _ _ q401 _ q403)
                      let q405 := HeckeWeil.Money.scale 193100 q19
                      let q406 := HeckeWeil.Money.scale 13862 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q405
                      let q407 := HeckeWeil.Money.scale 965500 q20
                      let q408 := HeckeWeil.Money.scale 965500 q9
                      let q409 := q408 + HeckeWeil.Money.scale 1931 (Real.log 1)
                      let q410 := q407 + q409
                      let q411 := HeckeWeil.Money.scale 6931 1 + q406 + q410
                      have q412 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 13862 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 193100 183445 q19)
                      have q413 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1) _ q412
                      let q414 := q41 + q402
                      let q415 := q414 + q401
                      let q416 := q399 + q415
                      have q417 := HeckeWeil.Money.payLeft _ _ _ q416 _ (HeckeWeil.Money.payLeft _ _ _ q410 _ q413)
                      let q418 := HeckeWeil.Money.scale 6931 1 + (HeckeWeil.Money.scale 13862 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 376545 q19)
                      let q419 := q418 + q410 + q416
                      have q420 := HeckeWeil.Money.payScale 1931 95 (q411 + q416) q419 q19 q417
                      have q422 := HeckeWeil.Money.payLeft _ _ _ q416 _ (@HeckeWeil.Money.payRight 965500 _ q410 q418 q20 (@HeckeWeil.Money.payLeft 965500 q53 q407 q409 q20 (@HeckeWeil.Money.payLeaf 0 965500 q20)))
                      let q423 := q53 + q409
                      let q424 := q418 + q423
                      have q425 := HeckeWeil.Money.payScale 9655 100 (q424 + q416) q419 q20 q422
                      have q426 := HeckeWeil.Money.payRight _ _ _ q41 _ (HeckeWeil.Money.payLeaf 9655 9655 q17)
                      have q427 := HeckeWeil.Money.payRight _ _ _ q399 _ (HeckeWeil.Money.payLeft _ _ _ q401 _ q426)
                      have q429 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 13862 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 183445 193100 q19)
                      have q430 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1) _ q429
                      let q431 := q399 + (q274 + q401)
                      have q432 := HeckeWeil.Money.payLeft _ _ _ q431 _ (HeckeWeil.Money.payLeft _ _ _ q423 _ q430)
                      let q433 := HeckeWeil.Money.scale 13862 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 183445 q19
                      let q434 := HeckeWeil.Money.scale 6931 1 + q433
                      let q435 := q434 + q423
                      have q436 := HeckeWeil.Money.payScale 1931 100 (q435 + q431) (q424 + q431) q19 q432
                      have q437 := HeckeWeil.Money.payRight _ _ _ q399 _ (@HeckeWeil.Money.payRight 1931 q401 _ q274 q4 (@HeckeWeil.Money.payLeft 1931 _ _ q400 q4 (@HeckeWeil.Money.payLeaf 1931 1931 q4)))
                      have q440 := HeckeWeil.Money.payRight _ _ _ q434 _ (@HeckeWeil.Money.payRight 1931 q409 _ q53 _ (@HeckeWeil.Money.payRight 1931 _ _ q408 _ (@HeckeWeil.Money.payLeaf 1931 1931 _)))
                      let q441 := HeckeWeil.Money.scale 3862 q4 + q400
                      let q442 := q274 + q441
                      let q443 := q399 + q442
                      have q445 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3862 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 0 965500 q9)
                      have q446 := HeckeWeil.Money.payRight _ _ _ q434 _ (HeckeWeil.Money.payRight _ _ _ q53 _ q445)
                      have q447 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3862 q4) _ (HeckeWeil.Money.payLeaf 965500 965500 q6)
                      have q448 := HeckeWeil.Money.payRight _ _ _ q399 _ (HeckeWeil.Money.payRight _ _ _ q274 _ q447)
                      let q449 := q98 + HeckeWeil.Money.scale 3862 (Real.log 1)
                      let q450 := q53 + q449
                      let q451 := q434 + q450
                      have q453 := HeckeWeil.Money.payLeaf 0 1931 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                      have q454 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1931 q33 + q107) _ q453
                      have q455 := HeckeWeil.Money.payRight _ _ _ q451 _ (HeckeWeil.Money.payLeft _ _ _ q275 _ q454)
                      have q456 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1931 q33) _ (HeckeWeil.Money.payLeaf 0 1931 q26)
                      have q457 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1931 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q456
                      have q458 := HeckeWeil.Money.payRight _ _ _ q451 _ (HeckeWeil.Money.payLeft _ _ _ q275 _ q457)
                      have q459 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@HeckeWeil.Money.payLeft 1931 _ q257 q107 q33 (@HeckeWeil.Money.payLeaf 1931 1931 q33))
                      have q460 := HeckeWeil.Money.payRight _ _ _ q451 _ (HeckeWeil.Money.payLeft _ _ _ q275 _ q459)
                      let q462 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (q257 + q107)
                      let q463 := q462 + q275
                      let q464 := HeckeWeil.Money.scale 0 1 + q433 + q450 + q463
                      have q465 := HeckeWeil.Money.payScale 1 6931 q464 (q451 + q463) 1 (@HeckeWeil.Money.payLeft 6931 _ q451 _ _ (@HeckeWeil.Money.payLeft 6931 _ q434 q450 _ (@HeckeWeil.Money.payLeft 6931 _ _ q433 _
                        (HeckeWeil.Money.payLeaf 0 6931 1))))
                      have q466 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 183445 q19) _ q328
                      have q467 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q466
                      have q468 := HeckeWeil.Money.payLeft _ _ _ q463 _ (HeckeWeil.Money.payLeft _ _ _ q450 _ q467)
                      let q469 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 23862 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 183445 q19)
                      let q470 := q469 + q450
                      have q471 := HeckeWeil.Money.payScale 1 10000 q464 (q470 + q463) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q468
                      have q474 := HeckeWeil.Money.payLeft _ _ _ (q462 + q442) _ (@HeckeWeil.Money.payRight 965500 q450 _ q469 q20 (@HeckeWeil.Money.payLeft 965500 q53 q407 q449 q20 (@HeckeWeil.Money.payLeaf 0 965500 q20)))
                      let q476 := q407 + q449
                      have q477 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 23862 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 183445 9655 q19)
                      have q478 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q477
                      have q479 := HeckeWeil.Money.payLeft _ _ _ (q462 + (q414 + q441)) _ (HeckeWeil.Money.payLeft _ _ _ q476 _ q478)
                      have q481 := HeckeWeil.Money.payLeft _ _ _ q400 _ (HeckeWeil.Money.payLeaf 1931 1931 q4)
                      have q482 := HeckeWeil.Money.payRight _ _ _ q462 _ (HeckeWeil.Money.payRight _ _ _ q414 _ q481)
                      let q483 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 23862 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q405)
                      let q484 := q483 + q476
                      have q485 := HeckeWeil.Money.payRight _ _ _ q484 _ (@HeckeWeil.Money.payLeft 1931 q462 _ q415 q26 (@HeckeWeil.Money.payRight 1931 _ _ _ q26 (@HeckeWeil.Money.payRight 1931 q107 _ q257 q26
                        (HeckeWeil.Money.payLeaf 0 1931 q26))))
                      have q488 := HeckeWeil.Money.payZero 965500 (q484 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (q257 + HeckeWeil.Money.scale 1931 q26) + q415))
                      have q489 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (q257 + HeckeWeil.Money.scale 1931 q26) + q415) _
                        (@HeckeWeil.Money.payRight 965500 q476 _ q483 q9 (@HeckeWeil.Money.payRight 965500 q449 _ q407 q9 q445))
                      have q490 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1931 q26) _ (HeckeWeil.Money.payLeaf 1931 1931 q33)
                      have q491 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q490
                      let q492 := q483 + (q407 + (q408 + HeckeWeil.Money.scale 3862 (Real.log 1)))
                      have q493 := HeckeWeil.Money.payRight _ _ _ q492 _ (HeckeWeil.Money.payLeft _ _ _ q415 _ q491)
                      have q496 := HeckeWeil.Money.payRight _ _ _ q483 _ (@HeckeWeil.Money.payRight 1931 q409 _ q407 _ (@HeckeWeil.Money.payRight 1931 _ _ q408 _ (@HeckeWeil.Money.payLeaf 1931 1931 _)))
                      let q497 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q398
                      let q498 := HeckeWeil.Money.scale 1931 q24 + q402 + q401
                      let q499 := q497 + q498
                      have q500 := HeckeWeil.Money.payLeft _ _ _ q499 _ (@HeckeWeil.Money.payLeft 3862 q483 _ q410 _ (@HeckeWeil.Money.payRight 3862 _ _ _ _ (@HeckeWeil.Money.payLeft 3862 _ _ q405 _ q365)))
                      let q501 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q405) + q410
                      have q502 := HeckeWeil.Money.payScale 1931 2 (q483 + q410 + q499) (q501 + q499) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q500
                      have q503 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q502 (@HeckeWeil.Money.payRight 1931 q499 _ q501 _ (@HeckeWeil.Money.payLeft 1931 q497 q399 q498 _ (@HeckeWeil.Money.payLeft 1931 _ _ q398 _ q453)))
                      let q505 := q399 + q498
                      have q506 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payLeft _ _ _ q405 _ q372)
                      have q507 := HeckeWeil.Money.payLeft _ _ _ q505 _ (HeckeWeil.Money.payLeft _ _ _ q410 _ q506)
                      have q508 := HeckeWeil.Money.payScale 6931 2 (HeckeWeil.Money.scale 0 1 + q406 + q410 + q505) (q501 + q505) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q507
                      have q513 := fun (q384 : q24 = HeckeWeil.Money.scale 95 q19) (q385 : q17 = q242) (q386 : q4 = q244) (q387 : Real.log 1 = 0) (q388 : q6 = q9) (q389 : q33 = q248)
                        (q390 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q391 : q6 ≤ q20) (q392 : q17 ≤ q19) (q393 : q4 ≤ q26) (q394 : 0 < q9) (q395 : q33 < q24)
                        (q396 : Real.log 1 < HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) => have q421 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                        (HeckeWeil.Money.payRight _ _ _ q411 _ q404) q420 (HeckeWeil.Money.weakenEq _ _ q384) :); have q428 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q425 (HeckeWeil.Money.payRight _ _ _ q424 _ q427)
                        (HeckeWeil.Money.flipEq _ _ q385) :); have q438 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q436 (HeckeWeil.Money.payRight _ _ _ q435 _ q437) (HeckeWeil.Money.flipEq _ _ q386) :);
                        have q439 := (HeckeWeil.Money.stepLL _ _ _ q421 (HeckeWeil.Money.stepLL _ _ _ q428 q438) :); have q444 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 1931 _)
                        (HeckeWeil.Money.payLeft _ _ _ q443 _ q440) (HeckeWeil.Money.flipEq _ _ q387) :); have q452 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q443 _ q446)
                        (HeckeWeil.Money.payRight _ _ _ q451 _ q448) (HeckeWeil.Money.flipEq _ _ q388) :); have q461 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q455 q458) q460
                        (HeckeWeil.Money.flipEq _ _ q389) :); have q472 := (HeckeWeil.Money.stepLT _ _ _ q461 (HeckeWeil.Money.payLt _ _ _ _ _ _ q465 q471 q390) :); have q473 := (HeckeWeil.Money.stepLT _ _ _
                        (HeckeWeil.Money.stepLL _ _ _ q444 q452) q472 :); have q475 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 965500 _ q463 q470 q6 (@HeckeWeil.Money.payRight 965500 q442 q275 q462 q6
                        (HeckeWeil.Money.payRight _ _ _ q274 _ q447))) q474 q391 :); have q480 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 9655 _ _ _ q17 (@HeckeWeil.Money.payRight 9655 _ q442 q462 q17
                        (@HeckeWeil.Money.payLeft 9655 q414 q274 q441 q17 q426))) q479 q392 :); have q486 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q484 _ q482) q485 q393 :);
                        have q487 := (HeckeWeil.Money.stepLL _ _ _ q475 (HeckeWeil.Money.stepLL _ _ _ q480 q486) :); have q494 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q493 (@HeckeWeil.Money.payRight 1931 _ _ q492 q24
                        (@HeckeWeil.Money.payRight 1931 q415 _ _ q24 (HeckeWeil.Money.payLeft _ _ _ q401 _ q403))) q395 :); have q495 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q488 q489 q394) q494 :);
                        have q504 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q499 _ q496) q503 q396 :); have q512 := (fun (q397 : HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) =>
                        have q509 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q508 (@HeckeWeil.Money.payLeft 6931 _ q411 q505 _ (@HeckeWeil.Money.payLeft 6931 _ _ q410 _ (@HeckeWeil.Money.payLeft 6931 _ _ q406 _
                        (HeckeWeil.Money.payLeaf 0 6931 1)))) q397 :); have q510 := (HeckeWeil.Money.stepTT _ _ _ q495 (HeckeWeil.Money.stepTT _ _ _ q504 q509) :); have q511 := (HeckeWeil.Money.stepTT _ _ _
                        (HeckeWeil.Money.stepLT _ _ _ q439 q473) (HeckeWeil.Money.stepLT _ _ _ q487 q510) :); (HeckeWeil.Money.crash _ q511 :) :); (HeckeWeil.Money.refuteLt _ _ q512 :)
                      let q528 := HeckeWeil.Money.scale 8862 q33 + HeckeWeil.Money.scale 8862 q26
                      let q529 := HeckeWeil.Money.scale 8862 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q528
                      let q530 := HeckeWeil.Money.scale 4431000 q6
                      let q531 := HeckeWeil.Money.scale 8862 q4 + q530
                      let q532 := HeckeWeil.Money.scale 44310 q17
                      have q533 := HeckeWeil.Money.payLeft _ _ _ q532 _ (HeckeWeil.Money.payLeaf 0 8862 q24)
                      have q534 := HeckeWeil.Money.payRight _ _ _ q529 _ (HeckeWeil.Money.payLeft _ _ _ q531 _ q533)
                      let q535 := HeckeWeil.Money.scale 886200 q19
                      let q536 := HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q535
                      let q537 := HeckeWeil.Money.scale 4431000 q20
                      let q538 := HeckeWeil.Money.scale 4431000 q9
                      let q539 := q538 + HeckeWeil.Money.scale 8862 (Real.log 1)
                      let q540 := q537 + q539
                      let q541 := HeckeWeil.Money.scale 6931 1 + q536 + q540
                      have q542 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 886200 841890 q19)
                      have q543 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1) _ q542
                      let q544 := q41 + q532
                      let q545 := q544 + q531
                      let q546 := q529 + q545
                      have q547 := HeckeWeil.Money.payLeft _ _ _ q546 _ (HeckeWeil.Money.payLeft _ _ _ q540 _ q543)
                      let q548 := HeckeWeil.Money.scale 6931 1 + (HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1728090 q19)
                      let q549 := q548 + q540 + q546
                      have q550 := HeckeWeil.Money.payScale 8862 95 (q541 + q546) q549 q19 q547
                      have q552 := HeckeWeil.Money.payLeft _ _ _ q546 _ (@HeckeWeil.Money.payRight 4431000 _ q540 q548 q20 (@HeckeWeil.Money.payLeft 4431000 q53 q537 q539 q20 (@HeckeWeil.Money.payLeaf 0 4431000 q20)))
                      let q553 := q53 + q539
                      let q554 := q548 + q553
                      have q555 := HeckeWeil.Money.payScale 44310 100 (q554 + q546) q549 q20 q552
                      have q556 := HeckeWeil.Money.payRight _ _ _ q529 _ (@HeckeWeil.Money.payLeft 44310 q544 _ q531 q17 (@HeckeWeil.Money.payRight 44310 q532 _ q41 q17 (@HeckeWeil.Money.payLeaf 44310 44310 q17)))
                      have q558 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 841890 886200 q19)
                      have q559 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1) _ q558
                      let q560 := q41 + HeckeWeil.Money.scale 88620 q17
                      let q561 := q529 + (q560 + q531)
                      have q562 := HeckeWeil.Money.payLeft _ _ _ q561 _ (HeckeWeil.Money.payLeft _ _ _ q553 _ q559)
                      let q563 := HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 841890 q19
                      let q564 := HeckeWeil.Money.scale 6931 1 + q563
                      let q565 := q564 + q553
                      have q566 := HeckeWeil.Money.payScale 8862 100 (q565 + q561) (q554 + q561) q19 q562
                      have q567 := HeckeWeil.Money.payRight _ _ _ q529 _ (@HeckeWeil.Money.payRight 8862 q531 _ q560 q4 (@HeckeWeil.Money.payLeft 8862 _ _ q530 q4 (@HeckeWeil.Money.payLeaf 8862 8862 q4)))
                      have q570 := HeckeWeil.Money.payRight _ _ _ q564 _ (@HeckeWeil.Money.payRight 8862 q539 _ q53 _ (@HeckeWeil.Money.payRight 8862 _ _ q538 _ (@HeckeWeil.Money.payLeaf 8862 8862 _)))
                      let q571 := HeckeWeil.Money.scale 17724 q4 + q530
                      let q572 := q560 + q571
                      let q573 := q529 + q572
                      have q575 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 17724 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 0 4431000 q9)
                      have q576 := HeckeWeil.Money.payRight _ _ _ q564 _ (HeckeWeil.Money.payRight _ _ _ q53 _ q575)
                      have q577 := HeckeWeil.Money.payRight _ _ _ q529 _ (@HeckeWeil.Money.payRight 4431000 q571 _ q560 q6 (@HeckeWeil.Money.payRight 4431000 q530 _ _ q6 (@HeckeWeil.Money.payLeaf 4431000 4431000 q6)))
                      let q578 := q98 + HeckeWeil.Money.scale 17724 (Real.log 1)
                      let q579 := q53 + q578
                      let q580 := q564 + q579
                      let q582 := q560 + (HeckeWeil.Money.scale 17724 q4 + HeckeWeil.Money.scale 8862000 q6)
                      have q583 := HeckeWeil.Money.payLeaf 0 8862 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                      have q584 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8862 q33 + q107) _ q583
                      have q585 := HeckeWeil.Money.payRight _ _ _ q580 _ (HeckeWeil.Money.payLeft _ _ _ q582 _ q584)
                      have q586 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8862 q33) _ (HeckeWeil.Money.payLeaf 0 8862 q26)
                      have q587 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8862 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q586
                      have q588 := HeckeWeil.Money.payRight _ _ _ q580 _ (HeckeWeil.Money.payLeft _ _ _ q582 _ q587)
                      have q589 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@HeckeWeil.Money.payLeft 8862 _ _ q107 q33 (@HeckeWeil.Money.payLeaf 8862 8862 q33))
                      have q590 := HeckeWeil.Money.payRight _ _ _ q580 _ (HeckeWeil.Money.payLeft _ _ _ q582 _ q589)
                      let q592 := HeckeWeil.Money.scale 17724 q33
                      let q593 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (q592 + q107)
                      let q594 := q593 + q582
                      let q595 := HeckeWeil.Money.scale 0 1 + q563 + q579 + q594
                      have q596 := HeckeWeil.Money.payScale 1 6931 q595 (q580 + q594) 1 (@HeckeWeil.Money.payLeft 6931 _ q580 _ _ (@HeckeWeil.Money.payLeft 6931 _ q564 q579 _ (@HeckeWeil.Money.payLeft 6931 _ _ q563 _
                        (HeckeWeil.Money.payLeaf 0 6931 1))))
                      have q597 := HeckeWeil.Money.payLeaf 27724 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                      have q598 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 841890 q19) _ q597
                      have q599 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q598
                      have q600 := HeckeWeil.Money.payLeft _ _ _ q594 _ (HeckeWeil.Money.payLeft _ _ _ q579 _ q599)
                      let q601 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 37724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 841890 q19)
                      let q602 := q601 + q579
                      have q603 := HeckeWeil.Money.payScale 1 10000 q595 (q602 + q594) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q600
                      have q606 := HeckeWeil.Money.payRight _ _ _ q593 _ (@HeckeWeil.Money.payRight 4431000 q571 _ q560 q6 (@HeckeWeil.Money.payRight 4431000 q530 _ _ q6 (@HeckeWeil.Money.payLeaf 4431000 4431000 q6)))
                      have q607 := HeckeWeil.Money.payLeft _ _ _ (q593 + q572) _ (@HeckeWeil.Money.payRight 4431000 q579 _ q601 q20 (@HeckeWeil.Money.payLeft 4431000 q53 q537 q578 q20 (@HeckeWeil.Money.payLeaf 0 4431000 q20)))
                      have q609 := HeckeWeil.Money.payLeft _ _ _ q571 _ (@HeckeWeil.Money.payRight 44310 q532 _ q41 q17 (@HeckeWeil.Money.payLeaf 44310 44310 q17))
                      let q610 := q537 + q578
                      have q611 := HeckeWeil.Money.payRight _ _ _ (q601 + q610) _ (HeckeWeil.Money.payRight _ _ _ q593 _ q609)
                      have q612 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 37724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 841890 44310 q19)
                      have q613 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q612
                      have q614 := HeckeWeil.Money.payLeft _ _ _ (q593 + (q544 + q571)) _ (HeckeWeil.Money.payLeft _ _ _ q610 _ q613)
                      have q615 := HeckeWeil.Money.payLeft _ _ _ q530 _ (HeckeWeil.Money.payLeaf 8862 8862 q4)
                      have q616 := HeckeWeil.Money.payRight _ _ _ q593 _ (HeckeWeil.Money.payRight _ _ _ q544 _ q615)
                      let q617 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 37724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q535)
                      let q618 := q617 + q610
                      have q619 := HeckeWeil.Money.payRight _ _ _ q618 _ (@HeckeWeil.Money.payLeft 8862 q593 _ q545 q26 (@HeckeWeil.Money.payRight 8862 _ _ _ q26 (@HeckeWeil.Money.payRight 8862 q107 _ q592 q26
                        (HeckeWeil.Money.payLeaf 0 8862 q26))))
                      have q622 := HeckeWeil.Money.payZero 4431000 (q618 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (q592 + HeckeWeil.Money.scale 8862 q26) + q545))
                      have q623 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (q592 + HeckeWeil.Money.scale 8862 q26) + q545) _
                        (@HeckeWeil.Money.payRight 4431000 q610 _ q617 q9 (@HeckeWeil.Money.payRight 4431000 q578 _ q537 q9 q575))
                      have q624 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8862 q26) _ (HeckeWeil.Money.payLeaf 8862 8862 q33)
                      have q625 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q624
                      let q626 := q617 + (q537 + (q538 + HeckeWeil.Money.scale 17724 (Real.log 1)))
                      have q627 := HeckeWeil.Money.payRight _ _ _ q626 _ (HeckeWeil.Money.payLeft _ _ _ q545 _ q625)
                      have q630 := HeckeWeil.Money.payRight _ _ _ q617 _ (@HeckeWeil.Money.payRight 8862 q539 _ q537 _ (@HeckeWeil.Money.payRight 8862 _ _ q538 _ (@HeckeWeil.Money.payLeaf 8862 8862 _)))
                      let q631 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q528
                      let q632 := HeckeWeil.Money.scale 8862 q24 + q532 + q531
                      let q633 := q631 + q632
                      have q634 := HeckeWeil.Money.payLeaf 37724 17724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                      have q635 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payLeft _ _ _ q535 _ q634)
                      have q636 := HeckeWeil.Money.payLeft _ _ _ q633 _ (HeckeWeil.Money.payLeft _ _ _ q540 _ q635)
                      let q637 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 55448 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q535) + q540
                      have q638 := HeckeWeil.Money.payScale 8862 2 (q617 + q540 + q633) (q637 + q633) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q636
                      have q639 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q638 (@HeckeWeil.Money.payRight 8862 q633 _ q637 _ (@HeckeWeil.Money.payLeft 8862 q631 q529 q632 _ (@HeckeWeil.Money.payLeft 8862 _ _ q528 _ q583)))
                      have q641 := HeckeWeil.Money.payLeaf 27724 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                      have q642 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payLeft _ _ _ q535 _ q641)
                      let q643 := q529 + q632
                      have q644 := HeckeWeil.Money.payLeft _ _ _ q643 _ (HeckeWeil.Money.payLeft _ _ _ q540 _ q642)
                      have q645 := HeckeWeil.Money.payScale 6931 4 (HeckeWeil.Money.scale 0 1 + q536 + q540 + q643) (q637 + q643) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q644
                      have q651 := fun (q514 : q24 = HeckeWeil.Money.scale 95 q19) (q515 : q17 = q242) (q516 : q4 = q244) (q517 : Real.log 1 = 0) (q518 : q6 = q9) (q519 : q33 = q248)
                        (q520 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q521 : q6 ≤ q20) (q522 : q17 ≤ q19) (q523 : q4 ≤ q26) (q524 : 0 < q9) (q525 : q33 < q24)
                        (q526 : Real.log 1 ≤ HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) => have q551 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                        (HeckeWeil.Money.payRight _ _ _ q541 _ q534) q550 (HeckeWeil.Money.weakenEq _ _ q514) :); have q557 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q555 (HeckeWeil.Money.payRight _ _ _ q554 _ q556)
                        (HeckeWeil.Money.flipEq _ _ q515) :); have q568 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q566 (HeckeWeil.Money.payRight _ _ _ q565 _ q567) (HeckeWeil.Money.flipEq _ _ q516) :);
                        have q569 := (HeckeWeil.Money.stepLL _ _ _ q551 (HeckeWeil.Money.stepLL _ _ _ q557 q568) :); have q574 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 8862 _)
                        (HeckeWeil.Money.payLeft _ _ _ q573 _ q570) (HeckeWeil.Money.flipEq _ _ q517) :); have q581 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q573 _ q576)
                        (HeckeWeil.Money.payRight _ _ _ q580 _ q577) (HeckeWeil.Money.flipEq _ _ q518) :); have q591 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q585 q588) q590
                        (HeckeWeil.Money.flipEq _ _ q519) :); have q604 := (HeckeWeil.Money.stepLT _ _ _ q591 (HeckeWeil.Money.payLt _ _ _ _ _ _ q596 q603 q520) :); have q605 := (HeckeWeil.Money.stepLT _ _ _
                        (HeckeWeil.Money.stepLL _ _ _ q574 q581) q604 :); have q608 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q602 _ q606) q607 q521 :); have q620 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                        (HeckeWeil.Money.payRight _ _ _ q618 _ q616) q619 q523 :); have q621 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q611 q614 q522) q620 :); have q628 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q627
                        (@HeckeWeil.Money.payRight 8862 _ _ q626 q24 (@HeckeWeil.Money.payRight 8862 q545 _ _ q24 (HeckeWeil.Money.payLeft _ _ _ q531 _ q533))) q525 :); have q629 := (HeckeWeil.Money.stepTT _ _ _
                        (HeckeWeil.Money.payLt _ _ _ _ _ _ q622 q623 q524) q628 :); have q640 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q633 _ q630) q639 q526 :); have q650 := (fun (q527 : HeckeWeil.Money.scale 4
                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) => have q646 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q645 (@HeckeWeil.Money.payLeft 6931 _ q541 q643 _ (@HeckeWeil.Money.payLeft 6931 _ _ q540 _
                        (@HeckeWeil.Money.payLeft 6931 _ _ q536 _ (HeckeWeil.Money.payLeaf 0 6931 1)))) q527 :); have q647 := (HeckeWeil.Money.stepTL _ _ _ q629 (HeckeWeil.Money.stepLL _ _ _ q640 q646) :);
                        have q648 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q608 q621) q647 :); have q649 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q569 q605) q648 :);
                        (HeckeWeil.Money.crash _ q649 :) :); (HeckeWeil.Money.refuteLe _ _ q650 :)
                      have q657 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 30715692 2500 1)
                      have q661 := fun (q652 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q653 : HeckeWeil.Money.scale 10000 (Real.log
                        (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q655 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _ (@HeckeWeil.Money.payLeft 30718192 _ _ _ _
                        (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) q652 :);
                        have q656 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4431 10000 _ _ _ (@HeckeWeil.Money.payRight 44310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44330000 44310000 _)))
                        (@HeckeWeil.Money.payScale 4431 6932 _ _ _ (@HeckeWeil.Money.payLeft 30715692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 30715692 _))) q653 :); have q660 := (fun (q654 : HeckeWeil.Money.scale 4 (Real.log
                        (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q658 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 2500 4 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
                        (@HeckeWeil.Money.payLeaf 44320000 10000 _))) q657 q654 :); have q659 := (HeckeWeil.Money.stepTT _ _ _ q655 (HeckeWeil.Money.stepTT _ _ _ q656 q658) :); (HeckeWeil.Money.crash _ q659 :) :);
                        (HeckeWeil.Money.refuteLt _ _ q660 :)
                      have q662 := HeckeWeil.Money.protectCut _ q661 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                      have q663 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                        (HeckeWeil.Money.Bridge.dyadic _ _ _ q239 2) HeckeWeil.Money.DB.onePos q662
                      have q670 := HeckeWeil.Money.payRight _ _ _ q8 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q11 _ q13 q10 q159)
                      let q671 := q233 + q37
                      have q672 := HeckeWeil.Money.payRight _ _ _ q671 _ (HeckeWeil.Money.payRight _ _ _ q226 _ q670)
                      have q673 := HeckeWeil.Money.payRight _ _ _ q225 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q22 _ q18 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q21 _ _ _
                        (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
                      have q674 := HeckeWeil.Money.payRight _ _ _ q671 _ (HeckeWeil.Money.payLeft _ _ _ q15 _ q673)
                      have q678 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q6) _ (HeckeWeil.Money.payLeaf 0 1 q9)
                      have q679 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q20) _ q678
                      have q680 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q20) _ (@HeckeWeil.Money.payRight 1 _ _ q98 q6 (@HeckeWeil.Money.payLeaf 1 1 q6))
                      have q685 := fun (q675 : q6 = q9) (q676 : q6 ≤ q20) => have q681 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q679 q680 (HeckeWeil.Money.flipEq _ _ q675) :); have q684 := (fun (q677 : q20 < q9) =>
                        have q682 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q6 q20 q680 (@HeckeWeil.Money.payLeft 1 _ _ _ q20 (@HeckeWeil.Money.payLeaf 1 1 q20)) q676) (@HeckeWeil.Money.payLt 0 _ _ _ q20 q9
                        (@HeckeWeil.Money.payLeft 1 _ _ _ q20 (@HeckeWeil.Money.payLeaf 1 1 q20)) q679 q677) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q681 q682) :) :); (HeckeWeil.Money.refuteLt _ _ q684 :)
                      have q686 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q9) _ _ _ (HeckeWeil.Money.Bridge.right q20) (HeckeWeil.Money.DB.mulPP _ _ q169 q130) (HeckeWeil.Money.protectCut _ q685 q102 q188)
                      have q688 := HeckeWeil.Money.payLeaf 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999929756872125978356741109433286289815181983744 3538256051243918143092169168075525862719488
                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                      have q689 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1) _ q688
                      have q690 := HeckeWeil.Money.payLeft _ _ _ q37 _ (HeckeWeil.Money.payLeft _ _ _ q197 _ q689)
                      let q691 := q226 + q15
                      let q692 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999929756872125978356741109433286289815181983744
                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q197 + q37
                      have q693 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 6 (q692 + q691) (q671 + q691) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q691 _ q690)
                      have q694 := HeckeWeil.Money.payRight _ _ _ q225 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q22 _ q18 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q21 _
                        (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
                      have q695 := HeckeWeil.Money.payRight _ _ _ q692 _ (HeckeWeil.Money.payLeft _ _ _ q15 _ q694)
                      let q697 := HeckeWeil.Money.NormLemma.qp 99 0 * q20
                      have q701 := fun (q696 : 0 < q697) => have q700 := (fun (q698 : q20 ≤ 0) => have q699 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 99 0 q20) q698 :); (HeckeWeil.Money.absurdLe _ _ q699 q696 :) :);
                        (HeckeWeil.Money.refuteLe _ _ q700 :)
                      let q703 := HeckeWeil.Money.scale 1 q697
                      let q708 := HeckeWeil.Money.scale 100 q9 + HeckeWeil.Money.scale 100 q6
                      let q709 := q53 + q703 + q708
                      have q710 := HeckeWeil.Money.payScale 1 100 q709 (q242 + q703 + q708) q20 (@HeckeWeil.Money.payLeft 100 _ _ _ q20 (@HeckeWeil.Money.payLeft 100 q53 q242 q703 q20 (@HeckeWeil.Money.payLeaf 0 100 q20)))
                      have q711 := HeckeWeil.Money.payScale 1 1 q709 (q53 + HeckeWeil.Money.scale 2 q697 + q708) q697 (@HeckeWeil.Money.payLeft 1 _ _ q708 q697 (@HeckeWeil.Money.payRight 1 q703 _ q53 q697
                        (@HeckeWeil.Money.payLeaf 1 1 q697)))
                      have q713 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 100 q6) _ (HeckeWeil.Money.payLeaf 0 100 q9)
                      have q714 := HeckeWeil.Money.payRight _ _ _ (q53 + HeckeWeil.Money.scale 2 q697) _ q713
                      have q715 := HeckeWeil.Money.payRight _ _ _ (q53 + HeckeWeil.Money.scale 2 q697) _ (@HeckeWeil.Money.payRight 100 _ _ q98 q6 (@HeckeWeil.Money.payLeaf 100 100 q6))
                      have q722 := fun (q702 : q703 = q242) (q704 : q6 = q9) (q705 : q6 ≤ q20) (q706 : 0 < q9) => have q712 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q710 q711 (HeckeWeil.Money.flipEq _ _ q702) :);
                        have q716 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q714 q715 (HeckeWeil.Money.flipEq _ _ q704) :); have q717 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q715 (@HeckeWeil.Money.payLeft 100 _ _ _ q20
                        (@HeckeWeil.Money.payLeft 100 q53 q242 _ q20 (@HeckeWeil.Money.payLeaf 0 100 q20))) q705 :); have q721 := (fun (q707 : q697 ≤ 0) => have q718 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                        (@HeckeWeil.Money.payLeft 1 _ _ q708 q697 (@HeckeWeil.Money.payRight 1 q703 _ q242 q697 (@HeckeWeil.Money.payLeaf 1 1 q697))) (@HeckeWeil.Money.payZero 1 _) q707 :); have q719 := (HeckeWeil.Money.stepTL _ _ _
                        (@HeckeWeil.Money.payLt 99 _ _ _ _ q9 (@HeckeWeil.Money.payZero 100 _) (@HeckeWeil.Money.payRight 100 _ q708 _ q9 q713) q706) q718 :); have q720 := (HeckeWeil.Money.stepLT _ _ _
                        (HeckeWeil.Money.stepLL _ _ _ q712 q716) (HeckeWeil.Money.stepLT _ _ _ q717 q719) :); (HeckeWeil.Money.crash _ q720 :) :); (HeckeWeil.Money.refuteLe _ _ q721 :)
                      have q723 := HeckeWeil.Money.protectCut _ q722 (HeckeWeil.Money.DB.mulScale 99 0 q20) q102 q188 (HeckeWeil.Money.DB.mulPP _ _ q169 q130)
                      let q730 := HeckeWeil.Money.scale 1 q19
                      let q731 := q730 + q53
                      let q732 := HeckeWeil.Money.scale 1 q17
                      let q733 := HeckeWeil.Money.scale 36 q9 + (q732 + HeckeWeil.Money.scale 36 q6)
                      let q734 := q730 + q242
                      let q735 := q734 + q733
                      have q736 := HeckeWeil.Money.payScale 1 100 (q731 + q733) q735 q20 (@HeckeWeil.Money.payLeft 100 _ _ _ q20 (@HeckeWeil.Money.payRight 100 q53 q242 _ q20 (@HeckeWeil.Money.payLeaf 0 100 q20)))
                      have q737 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 36 q6) _ (HeckeWeil.Money.payLeaf 1 1 q17)
                      have q738 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 36 q9) _ q737
                      have q740 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 q17) _ (HeckeWeil.Money.payLeaf 36 36 q6)
                      have q741 := HeckeWeil.Money.payRight _ _ _ q731 _ (HeckeWeil.Money.payRight _ _ _ q98 _ q740)
                      let q745 := q730 + HeckeWeil.Money.scale 36 q20
                      have q746 := HeckeWeil.Money.payRight _ _ _ q745 _ (@HeckeWeil.Money.payRight 1 _ _ q98 q17 q737)
                      have q747 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 36 q20) _ (HeckeWeil.Money.payLeaf 1 1 q19)
                      have q748 := HeckeWeil.Money.payLeft _ _ _ (q98 + (q732 + HeckeWeil.Money.scale 36 q6)) _ q747
                      have q749 := HeckeWeil.Money.payZero 36 (HeckeWeil.Money.scale 2 q19 + HeckeWeil.Money.scale 36 q20 + (q98 + (q732 + HeckeWeil.Money.scale 36 q6)))
                      have q750 := HeckeWeil.Money.payLeft _ _ _ (q732 + HeckeWeil.Money.scale 36 q6) _ (HeckeWeil.Money.payLeaf 0 36 q9)
                      have q751 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 q19 + HeckeWeil.Money.scale 36 q20) _ q750
                      have q752 := HeckeWeil.Money.payRight _ _ _ q730 _ (HeckeWeil.Money.payLeaf 36 64 q20)
                      have q753 := HeckeWeil.Money.payScale 1 64 (q745 + q733) q735 q20 (HeckeWeil.Money.payLeft _ _ _ q733 _ q752)
                      have q759 := fun (q724 : q17 = q242) (q725 : q6 = q9) (q726 : q6 ≤ q20) (q727 : q17 ≤ q19) (q728 : 0 < q9) => have q739 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q736 (HeckeWeil.Money.payRight _ _ _ q731 _ q738)
                        (HeckeWeil.Money.flipEq _ _ q724) :); have q742 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 36 _ _ q731 q9 (@HeckeWeil.Money.payLeft 36 q98 _ _ q9 (@HeckeWeil.Money.payLeaf 0 36 q9))) q741
                        (HeckeWeil.Money.flipEq _ _ q725) :); have q743 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q741 (@HeckeWeil.Money.payLeft 36 q731 _ _ q20 (@HeckeWeil.Money.payRight 36 q53 _ q730 q20
                        (@HeckeWeil.Money.payLeaf 0 36 q20))) q726 :); have q744 := (HeckeWeil.Money.stepLL _ _ _ q739 (HeckeWeil.Money.stepLL _ _ _ q742 q743) :); have q758 := (fun (q729 : q19 ≤ HeckeWeil.Money.scale 64 q20) =>
                        have q754 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 q745 _ q733 q19 q747) q753 q729 :); have q755 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q749 q751 q728) q754 :);
                        have q756 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q746 q748 q727) q755 :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q744 q756) :) :); (HeckeWeil.Money.refuteLe _ _ q758 :)
                      have q760 := HeckeWeil.Money.protectCut _ q759 (HeckeWeil.Money.DB.powLog q16 100) q102 q188 q194 (HeckeWeil.Money.DB.mulPP _ _ q169 q130)
                      have q761 := HeckeWeil.Money.Bridge.cmpLt _ (HeckeWeil.Money.scale 64 q20) _ (@HeckeWeil.Money.Bridge.dyadic _ q20 _ (HeckeWeil.Money.Bridge.right q20) 6) _ _ _ (HeckeWeil.Money.Bridge.right q19)
                        (HeckeWeil.Money.protectCut _ q701 q723) q760
                      have q762 := HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q693 q674) q695 q761
                      have q763 := HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 1
                      have q764 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 17014118346046923173168730371588410572800000000000000000000000000000000000000000000000000000000000005239667885848610460409042205234366919999488
                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q763
                      have q765 := HeckeWeil.Money.payLeft _ _ _ q37 _ (HeckeWeil.Money.payLeft _ _ _ q197 _ q764)
                      let q766 := q225 + (q18 + (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log q19) + q21)) + q15
                      have q767 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q691 _ _ _ (HeckeWeil.Money.payLeft _ _ _ q15 _ q694)) (HeckeWeil.Money.payLeft _ _ _ q766 _ q765)
                      have q768 := HeckeWeil.Money.payLeaf 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999929756872125978356741109433286289815181983744 75482795759870253719299608918944551738015744
                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                      have q769 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1) _ q768
                      have q770 := HeckeWeil.Money.payLeft _ _ _ q37 _ (HeckeWeil.Money.payLeft _ _ _ q197 _ q769)
                      let q771 := q692 + q766
                      have q772 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 128 q771
                        (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 17014118346046923173168730371588410572800000000000000000000000000000000000000000000000000000000000005239667885848610460409042205234366919999488
                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q197 + q37 + q766) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q766 _ q770)
                      have q773 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q767 (HeckeWeil.Money.payNeg _ _ _ _ q772)
                      have q774 := HeckeWeil.Money.payScale 1733 340282366920938463463374607431768211456
                        (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 17014118346046923173168730371588410572800000000000000000000000000000000000000000000000000000000000005239667885848610460409042205234366919999488 (Real.log
                        (HeckeWeil.Money.NormLemma.qp 1 0)) + q197 + q37 + q691) q771 (Real.log q19 + 1 + -HeckeWeil.Money.scale 128 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) q773
                      have q775 := HeckeWeil.Money.payRight _ _ _
                        (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 17014118346046923173168730371588410572800000000000000000000000000000000000000000000000000000000000005239667885848610460409042205234366919999488 (Real.log
                        (HeckeWeil.Money.NormLemma.qp 1 0))) _ (@HeckeWeil.Money.payLeft 1733 _ _ q29 q19
                        (@HeckeWeil.Money.payLeaf 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992831645686680202422526896857303114034289047867 1733 q19))
                      have q776 := HeckeWeil.Money.payLeft _ _ _ q691 _ (HeckeWeil.Money.payLeft _ _ _ q37 _ q775)
                      let q783 := HeckeWeil.Money.scale 68 q9 + (q732 + HeckeWeil.Money.scale 68 q6)
                      let q784 := q734 + q783
                      have q785 := HeckeWeil.Money.payScale 1 100 (q731 + q783) q784 q20 (@HeckeWeil.Money.payLeft 100 q731 q734 _ q20 (@HeckeWeil.Money.payRight 100 q53 q242 q730 q20 (@HeckeWeil.Money.payLeaf 0 100 q20)))
                      have q787 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 q17) _ (HeckeWeil.Money.payLeaf 68 68 q6)
                      have q788 := HeckeWeil.Money.payRight _ _ _ q731 _ (HeckeWeil.Money.payRight _ _ _ q98 _ q787)
                      let q792 := q730 + HeckeWeil.Money.scale 68 q20
                      have q793 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 68 q6) _ (HeckeWeil.Money.payLeaf 1 1 q17)
                      have q794 := HeckeWeil.Money.payRight _ _ _ q792 _ (HeckeWeil.Money.payRight _ _ _ q98 _ q793)
                      have q795 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 68 q20) _ (HeckeWeil.Money.payLeaf 1 1 q19)
                      have q796 := HeckeWeil.Money.payLeft _ _ _ (q98 + (q732 + HeckeWeil.Money.scale 68 q6)) _ q795
                      have q797 := HeckeWeil.Money.payZero 68 (HeckeWeil.Money.scale 2 q19 + HeckeWeil.Money.scale 68 q20 + (q98 + (q732 + HeckeWeil.Money.scale 68 q6)))
                      have q798 := HeckeWeil.Money.payLeft _ _ _ (q732 + HeckeWeil.Money.scale 68 q6) _ (HeckeWeil.Money.payLeaf 0 68 q9)
                      have q799 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 q19 + HeckeWeil.Money.scale 68 q20) _ q798
                      have q800 := HeckeWeil.Money.payRight _ _ _ q730 _ (HeckeWeil.Money.payLeaf 68 32 q20)
                      have q801 := HeckeWeil.Money.payScale 1 32 (q792 + q783) q784 q20 (HeckeWeil.Money.payLeft _ _ _ q783 _ q800)
                      have q807 := fun (q777 : q17 = q242) (q778 : q6 = q9) (q779 : q6 ≤ q20) (q780 : q17 ≤ q19) (q781 : 0 < q9) => have q786 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q785 (@HeckeWeil.Money.payRight 1 q783 _ q731 q17
                        (@HeckeWeil.Money.payRight 1 _ _ _ q17 (@HeckeWeil.Money.payLeft 1 q732 _ _ q17 (HeckeWeil.Money.payLeaf 1 1 q17)))) (HeckeWeil.Money.flipEq _ _ q777) :); have q789 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                        (@HeckeWeil.Money.payRight 68 _ _ q731 q9 (@HeckeWeil.Money.payLeft 68 q98 _ _ q9 (@HeckeWeil.Money.payLeaf 0 68 q9))) q788 (HeckeWeil.Money.flipEq _ _ q778) :); have q790 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q788
                        (@HeckeWeil.Money.payLeft 68 q731 _ _ q20 (@HeckeWeil.Money.payRight 68 q53 _ q730 q20 (@HeckeWeil.Money.payLeaf 0 68 q20))) q779 :); have q791 := (HeckeWeil.Money.stepLL _ _ _ q786
                        (HeckeWeil.Money.stepLL _ _ _ q789 q790) :); have q806 := (fun (q782 : q19 < HeckeWeil.Money.scale 32 q20) => have q802 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                        (@HeckeWeil.Money.payLeft 1 q792 _ q783 q19 q795) q801 q782 :); have q803 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q797 q799 q781) q802 :); have q804 := (HeckeWeil.Money.stepLT _ _ _
                        (HeckeWeil.Money.payLe _ _ _ _ _ _ q794 q796 q780) q803 :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q791 q804) :) :); (HeckeWeil.Money.refuteLt _ _ q806 :)
                      have q808 := HeckeWeil.Money.protectCut _ q807 (HeckeWeil.Money.DB.powLog q16 100) q102 q188 q194 (HeckeWeil.Money.DB.mulPP _ _ q169 q130)
                      have q809 := HeckeWeil.Money.Bridge.pay _ (HeckeWeil.Money.scale 32 q20) _ (@HeckeWeil.Money.Bridge.dyadic _ q20 _ (HeckeWeil.Money.Bridge.right q20) 5) _ _ _ (HeckeWeil.Money.Bridge.right q19)
                        (HeckeWeil.Money.protectCut _ q701 q723) q808
                      have q810 := HeckeWeil.Money.Bridge.tangent _ _ _ (HeckeWeil.Money.Bridge.right q19) 128 q809
                      have q811 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000004388961968546264301750605686654946391359488 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                      have q812 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q811
                      have q813 := HeckeWeil.Money.payLeft _ _ _ q37 _ (HeckeWeil.Money.payLeft _ _ _ q30 _ q812)
                      let q814 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000004388961968546264301750605686654946391359488 (Real.log
                        (HeckeWeil.Money.NormLemma.qp 1 0)) + q30 + q37 + q691
                      have q815 := HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 10000 q814
                        (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 17014118346046923173168730371588410572800000000000000000000000000000000000000000000000000000000000005239667885848610460409042205234366919999488 (Real.log
                        (HeckeWeil.Money.NormLemma.qp 1 0)) + q30 + q37 + q691) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q691 _ q813)
                      have q816 := HeckeWeil.Money.payLeaf 0 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1
                      have q817 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000004388961968546264301750605686654946391359488 (Real.log
                        (HeckeWeil.Money.NormLemma.qp 1 0))) _ q816
                      have q818 := HeckeWeil.Money.payLeft _ _ _ q37 _ (HeckeWeil.Money.payLeft _ _ _ q30 _ q817)
                      have q819 := HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 6932 q814 (q38 + q691) 1
                        (HeckeWeil.Money.payLeft _ _ _ q691 _ q818)
                      have q820 := HeckeWeil.Money.payLt _ _ _ _ _ _ q815 q819 HeckeWeil.Money.LogConst.upper
                      have q821 := HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q774 q776 q810) q820
                      have q825 := fun (q1 : (¬ParamV.P u ^ 95 ≤ q2 * Real.log 2 :)) => have q218 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q217 q1) :); have q219 := (HeckeWeil.Money.DB.logPosLt _ _
                        (HeckeWeil.Money.DB.mulPP _ _ q130 q145) q218 :); have q220 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q204 _ q210)
                        (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999928316456866802024225268968573031140342890496 q204 _ _ q24
                        (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999928316456866802024225268968573031140342890496 q43 _ q203 q24 q28)) q219 :);
                        have q221 := (HeckeWeil.Money.stepLT _ _ _ q202 (HeckeWeil.Money.stepTT _ _ _ q207 q220) :); have q664 := (HeckeWeil.Money.protectCut _ q651 (HeckeWeil.Money.DB.powLog (ParamV.P u) 95)
                        (HeckeWeil.Money.DB.powLog q16 100) (HeckeWeil.Money.DB.powLog (ParamV.P u) 100) Real.log_one q102 q146 HeckeWeil.Money.LogConst.lower q188 q194 q201 (HeckeWeil.Money.DB.mulPP _ _ q169 q130) q219 q663 :);
                        have q665 := (HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                        (HeckeWeil.Money.Bridge.dyadic _ _ _ q239 2) HeckeWeil.Money.DB.onePos q664 :); have q666 := (HeckeWeil.Money.protectCut _ q513 (HeckeWeil.Money.DB.powLog (ParamV.P u) 95) (HeckeWeil.Money.DB.powLog q16 100)
                        (HeckeWeil.Money.DB.powLog (ParamV.P u) 100) Real.log_one q102 q146 HeckeWeil.Money.LogConst.lower q188 q194 q201 (HeckeWeil.Money.DB.mulPP _ _ q169 q130) q219 q665 :);
                        have q667 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                        (HeckeWeil.Money.Bridge.dyadic _ _ _ q239 1) HeckeWeil.Money.DB.onePos q666 :); have q668 := (HeckeWeil.Money.protectCut _ q383 (HeckeWeil.Money.DB.powLog (ParamV.P u) 95) (HeckeWeil.Money.DB.powLog q16 100)
                        (HeckeWeil.Money.DB.powLog (ParamV.P u) 100) Real.log_one q102 q146 HeckeWeil.Money.LogConst.lower q188 q194 q201 (HeckeWeil.Money.DB.mulPP _ _ q169 q130) q219 q667 :);
                        have q669 := (HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                        (HeckeWeil.Money.Bridge.dyadic _ _ _ q239 1) HeckeWeil.Money.DB.onePos q668 :); have q687 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q228 q238 q669)
                        (HeckeWeil.Money.payLe _ _ _ _ _ _ q672 q674 q686) :); have q822 := (HeckeWeil.Money.stepTT _ _ _ q687 (HeckeWeil.Money.stepTT _ _ _ q762 q821) :); have q823 := (HeckeWeil.Money.stepTT _ _ _
                        (HeckeWeil.Money.stepLT _ _ _ q195 q221) q822 :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q182 q823) :)
                      exact Classical.byContradiction q825)
                   | (set_option backward.isDefEq.respectTransparency false in
                      let q2 : ℝ := Nat.cast (ParamV.d u)
                      have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                      let q4 := Real.log (ParamV.P u)
                      let q5 := Real.log (ParamV.P u ^ 105)
                      let q6 := HeckeWeil.Money.scale 20 (Real.log 1) + HeckeWeil.Money.scale 20 q5
                      let q7 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q2
                      let q8 := HeckeWeil.Money.scale 20 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 20 (Real.log q7)
                      let q9 := q8 + (HeckeWeil.Money.scale 21 (Real.log q2) + HeckeWeil.Money.scale 21 (Real.log (ParamV.P u ^ 100)))
                      let q10 := HeckeWeil.Money.scale 2100 q4
                      let q11 := q10 + q6
                      have q12 := HeckeWeil.Money.payScale 20 105 (HeckeWeil.Money.scale 0 q4 + q6 + q9) (q11 + q9) q4 (@HeckeWeil.Money.payLeft 2100 _ _ _ _ (@HeckeWeil.Money.payLeft 2100 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 2100 _)))
                      have q13 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 20 20 q5)
                      have q14 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q4) _ q13
                      have q15 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog (ParamV.P u) 105)
                      have q16 := HeckeWeil.Money.payLe _ _ _ _ _ _ q12 (HeckeWeil.Money.payLeft _ _ _ q9 _ q14) q15
                      let q17 := HeckeWeil.Money.scale 20 (Real.log 1) + HeckeWeil.Money.scale 40 q5
                      let q18 := HeckeWeil.Money.scale 0 q4 + q17
                      have q19 := HeckeWeil.Money.payLeaf 0 21 (Real.log (ParamV.P u ^ 100) :)
                      have q20 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 21 (Real.log q2)) _ q19
                      have q21 := HeckeWeil.Money.payRight _ _ _ q18 _ (HeckeWeil.Money.payRight _ _ _ q8 _ q20)
                      let q22 := q8 + (HeckeWeil.Money.scale 21 (Real.log q2) + HeckeWeil.Money.scale 0 (Real.log (ParamV.P u ^ 100)))
                      have q23 := HeckeWeil.Money.payScale 21 100 (q18 + q22) (q10 + q17 + q22) q4 (@HeckeWeil.Money.payLeft 2100 q18 _ _ q4 (@HeckeWeil.Money.payLeft 2100 _ q10 q17 q4 (@HeckeWeil.Money.payLeaf 0 2100 q4)))
                      have q24 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog (ParamV.P u) 100)
                      have q25 := HeckeWeil.Money.stepLL _ _ _ q16 (HeckeWeil.Money.payLe _ _ _ _ _ _ q21 q23 q24)
                      have q26 := HeckeWeil.Money.payLeft _ _ _ q22 _ (@HeckeWeil.Money.payRight 19 _ q17 q10 _ (@HeckeWeil.Money.payLeft 19 _ _ _ _ (@HeckeWeil.Money.payLeaf 1 19 _)))
                      have q27 := HeckeWeil.Money.payLe _ _ _ _ _ _ q26 (@HeckeWeil.Money.payZero 19 _) (HeckeWeil.Money.weakenEq _ _ Real.log_one)
                      let q28 := q10 + (HeckeWeil.Money.scale 1 (Real.log 1) + HeckeWeil.Money.scale 40 q5)
                      have q29 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeaf 0 20 (Real.log q7))
                      have q30 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 21 (Real.log q2) + HeckeWeil.Money.scale 0 (Real.log (ParamV.P u ^ 100)) :) _ q29
                      have q31 := HeckeWeil.Money.payLeaf 20 20 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                      have q32 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log q7)) _ q31
                      have q33 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 21 (Real.log q2) + HeckeWeil.Money.scale 0 (Real.log (ParamV.P u ^ 100)) :) _ q32
                      have q34 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (ParamV.P u ^ 100)) :) _ (HeckeWeil.Money.payLeaf 21 20 (Real.log q2))
                      have q35 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 0 (Real.log q7)) _ q34
                      have q36 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q28 _ q33) (HeckeWeil.Money.payRight _ _ _ q28 _ q35)
                      have q37 := HeckeWeil.Money.DB.evenNN (Nat.cast (Param.r u.base)) 50
                      have q38 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (α := ℝ) (β := ℝ) (Nat.cast (Param.r u.base)) (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100)
                        (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat _ 99))
                      have q39 := HeckeWeil.Money.Translate.r_le _ _ _ _ q38 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
                      have q40 := HeckeWeil.Money.Translate.yes _ _ q39 (@And.left _ _ (@ParamV.P_bounds u))
                      have q41 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.oddSame (ParamV.P u) 52) (HeckeWeil.Money.stepLL _ _ _ q37 q40)
                      have q42 := HeckeWeil.Money.NormLemma.co Real.log _ _ (HeckeWeil.Money.NormLemma.qp_nat 1)
                      have q43 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) q42
                      have q44 := HeckeWeil.Money.NormLemma.ticomm q2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                      have q45 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (ParamV.P u)) (HeckeWeil.Money.NormLemma.qp_nat 104)
                      have q46 := HeckeWeil.Money.NormLemma.tr _ _ _ q45 (HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 104)
                      have q47 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (ParamV.P u) 105) q46
                      have q48 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q43 q44) q47
                      have q53 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (ParamV.P u ^ 100)) :) _ (HeckeWeil.Money.payLeaf 20 21 (Real.log q2))
                      have q54 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 0 (Real.log q7)) _ q53
                      have q60 := fun (q55 : 0 < q7) (q56 : 0 ≤ Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) => have q59 := (fun (q57 : q2 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q56 q57) q55 :);
                        (HeckeWeil.Money.refuteLe _ _ q59 :)
                      have q66 := fun (q61 : 0 < q7) (q62 : 0 ≤ q2) => have q65 := (fun (q63 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q63 q62) q61 :);
                        (HeckeWeil.Money.refuteLe _ _ q65 :)
                      have q67 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q2)
                      have q70 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (ParamV.P u)) (HeckeWeil.Money.NormLemma.qp_nat 99)
                      have q71 := HeckeWeil.Money.NormLemma.tr _ _ _ q70 (HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 99)
                      have q72 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (ParamV.P u) 100) q71
                      have q73 := HeckeWeil.Money.Translate.r_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) q72
                      have q74 := HeckeWeil.Money.Translate.yes _ _ q73 (ParamV.d_real u)
                      have q82 := fun (q77 : (0 < ParamV.P u ^ 100 :)) (q78 : 0 ≤ ParamV.P u) => have q81 := (fun (q79 : ParamV.P u ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.powZero _ 99 q78 q79) q77 :);
                        (HeckeWeil.Money.refuteLe _ _ q81 :)
                      let q86 := HeckeWeil.Money.scale 20 (Real.log q2) + HeckeWeil.Money.scale 21 (Real.log (ParamV.P u ^ 100))
                      have q87 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 20 20 q5)
                      have q88 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 0 (Real.log q7) + q86) _ (HeckeWeil.Money.payRight _ _ _ q10 _ q87)
                      let q89 := q10 + (HeckeWeil.Money.scale 1 (Real.log 1) + HeckeWeil.Money.scale 20 q5)
                      have q90 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeaf 0 20 (Real.log q7))
                      have q91 := HeckeWeil.Money.payRight _ _ _ q89 _ (HeckeWeil.Money.payLeft _ _ _ q86 _ q90)
                      let q93 := q8 + q86
                      have q94 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20 q5) _ (HeckeWeil.Money.payLeaf 1 20 (Real.log 1))
                      have q95 := HeckeWeil.Money.payLeft _ _ _ q93 _ (HeckeWeil.Money.payRight _ _ _ q10 _ q94)
                      have q96 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                      have q105 := fun (q97 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q98 : HeckeWeil.Money.scale 10000 (Real.log
                        (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q100 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3068 6931 _ _ _ (@HeckeWeil.Money.payLeft 21264308 _ _ _ _
                        (@HeckeWeil.Money.payLeaf 10000 21264308 _))) (@HeckeWeil.Money.payScale 3068 10000 _ _ _ (@HeckeWeil.Money.payRight 30680000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30690000 30680000 _))) q97 :);
                        have q101 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3069 10000 _ _ _ (@HeckeWeil.Money.payRight 30690000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30680000 30690000 _)))
                        (@HeckeWeil.Money.payScale 3069 6932 _ _ _ (@HeckeWeil.Money.payLeft 21274308 _ _ _ _ (@HeckeWeil.Money.payLeaf 10000 21274308 _))) q98 :); have q104 := (fun (q99 : 1 < Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) =>
                        have q102 := (HeckeWeil.Money.stepTT _ _ _ q101 (@HeckeWeil.Money.payLt 9999 _ _ _ _ _ (@HeckeWeil.Money.payLeft 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 21274308 10000 _)) (@HeckeWeil.Money.payRight 10000 _ _ _ _
                        (@HeckeWeil.Money.payLeaf 30680000 10000 _)) q99) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q100 q102) :) :); (HeckeWeil.Money.refuteLt _ _ q104 :)
                      have q106 := HeckeWeil.Money.protectCut _ q105 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                      have q109 := HeckeWeil.Money.payLeft _ _ _ q93 _ (@HeckeWeil.Money.payRight 1 q6 _ q10 _ (@HeckeWeil.Money.payLeft 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 20 1 _)))
                      have q110 := HeckeWeil.Money.payRight _ _ _ q11 _ (@HeckeWeil.Money.payRight 1 q86 _ q8 _ (@HeckeWeil.Money.payLeft 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 20 1 _)))
                      have q111 := HeckeWeil.Money.Translate.nWhole _ _ (HeckeWeil.Money.NormLemma.rr q2)
                      have q116 := fun (q1 : (¬q2 * Real.log 2 ≤ ParamV.P u ^ 105 :)) => have q49 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q48 q1) :); have q50 := (HeckeWeil.Money.DB.mulLogP _ _
                        (HeckeWeil.Money.stepLT _ _ _ q41 q49) :); have q51 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q28 _ q30) q36 (HeckeWeil.Money.weakenEq _ _ q50) :);
                        have q52 := (HeckeWeil.Money.stepLL _ _ _ q25 (HeckeWeil.Money.stepLL _ _ _ q27 q51) :); have q68 := (HeckeWeil.Money.protectCut _ q66 (HeckeWeil.Money.stepLT _ _ _ q41 q49) q67 :);
                        have q69 := (HeckeWeil.Money.protectCut _ q60 (HeckeWeil.Money.stepLT _ _ _ q41 q49) (HeckeWeil.Money.relax _ _ q68) :); have q75 := (HeckeWeil.Money.DB.logPosLe _ _ q69 (HeckeWeil.Money.weakenEq _ _ q74) :);
                        have q76 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q28 _ q54) (@HeckeWeil.Money.payRight 21 _ _ q28 _ (@HeckeWeil.Money.payRight 21 _ _ _ _
                        (@HeckeWeil.Money.payRight 21 _ _ _ _ q19))) q75 :); have q83 := (HeckeWeil.Money.stepTL _ _ _ q69 (HeckeWeil.Money.weakenEq _ _ q74) :); have q84 := (HeckeWeil.Money.protectCut _ q82 q83
                        (HeckeWeil.Money.stepLL _ _ _ q37 q40) :); have q85 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.oddSame (ParamV.P u) 52) q84 :); have q92 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q88 q91
                        (HeckeWeil.Money.DB.logPosLt _ _ q85 q49) :); have q107 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ q96 _ _ _ (HeckeWeil.Money.Bridge.right 1) q68 q106 :); have q108 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                        (@HeckeWeil.Money.payRight 20 _ _ q89 _ (@HeckeWeil.Money.payLeft 20 q8 _ q86 _ (@HeckeWeil.Money.payLeft 20 _ _ _ _ q31))) q95 q107 :); have q112 := (HeckeWeil.Money.Bridge.cmpLe _ _ _
                        (HeckeWeil.Money.Bridge.right 1) _ _ _ (HeckeWeil.Money.Bridge.right q2) HeckeWeil.Money.DB.onePos (HeckeWeil.Money.Translate.unitP _ q111 q69) :); have q113 := (HeckeWeil.Money.stepLL _ _ _ q108
                        (HeckeWeil.Money.payLe _ _ _ _ _ _ q109 q110 q112) :); have q114 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepLT _ _ _ q76 q92) q113 :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q52 q114) :)
                      exact Classical.byContradiction q116))

lemma r_lt_W : u.r < u.W := by (set_option backward.isDefEq.respectTransparency false in
                                let q2 := Real.log (ParamV.P u)
                                let q3 : ℝ := Nat.cast (Param.r u.base)
                                let q4 := Real.log q3
                                let q5 : ℝ := Nat.cast u.base.t
                                let q6 := HeckeWeil.Money.scale 6000099 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q5)
                                let q7 := HeckeWeil.Money.scale 6000100 q4 + q6
                                let q8 := HeckeWeil.Money.scale 0 q2 + q7
                                let q9 := HeckeWeil.Money.scale 6000099 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q5))
                                let q10 := ParamV.P u ^ 60001
                                let q11 := Real.log q10
                                let q12 := HeckeWeil.Money.scale 60001 (Real.log (q3 ^ 100))
                                let q13 := q9 + (HeckeWeil.Money.scale 1 q11 + q12)
                                have q14 := HeckeWeil.Money.payScale 1 60001 (q8 + q13) (HeckeWeil.Money.scale 60001 q2 + q7 + q13) q2 (@HeckeWeil.Money.payLeft 60001 _ _ _ _ (@HeckeWeil.Money.payLeft 60001 _ _ _ _
                                  (@HeckeWeil.Money.payLeaf 0 60001 _)))
                                have q15 := HeckeWeil.Money.payRight _ _ _ q8 _ (@HeckeWeil.Money.payRight 1 _ _ q9 q11 (@HeckeWeil.Money.payLeft 1 _ _ q12 q11 (@HeckeWeil.Money.payLeaf 1 1 q11)))
                                have q16 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog (ParamV.P u) 60001)
                                let q17 := q9 + (HeckeWeil.Money.scale 2 q11 + q12)
                                have q18 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q2) _ (@HeckeWeil.Money.payLeft 6000100 _ _ q6 q4 (@HeckeWeil.Money.payLeaf 0 6000100 q4))
                                let q19 := HeckeWeil.Money.scale 0 q2 + (HeckeWeil.Money.scale 0 q4 + q6)
                                have q20 := HeckeWeil.Money.payScale 60001 100 (q19 + q17) (q8 + q17) q4 (HeckeWeil.Money.payLeft _ _ _ q17 _ q18)
                                have q21 := HeckeWeil.Money.payLeaf 60001 60001 (Real.log (q3 ^ 100) :)
                                have q22 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 q11) _ q21
                                have q23 := HeckeWeil.Money.payRight _ _ _ q19 _ (HeckeWeil.Money.payRight _ _ _ q9 _ q22)
                                have q24 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q3 100)
                                let q25 := q9 + (HeckeWeil.Money.scale 2 q11 + HeckeWeil.Money.scale 120002 (Real.log (q3 ^ 100)))
                                have q26 := HeckeWeil.Money.payLeaf 0 6000099 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q5)
                                have q27 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q4) _ q26
                                have q28 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q2) _ q27
                                have q29 := HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.rpLog _ q5 _ (@HeckeWeil.Money.NormLemma.ticomm q5 _) (@HeckeWeil.Money.relax _ _ (@HeckeWeil.Money.NormLemma.qp_pos 1 0)))
                                have q30 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q25 _ q28) (@HeckeWeil.Money.payRight 6000099 q25 _ _ _ (@HeckeWeil.Money.payLeft 6000099 q9 _ _ _
                                  (@HeckeWeil.Money.payLeaf 6000099 6000099 _))) q29
                                have q31 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q20 q23 q24) q30
                                have q32 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q14 q15 q16) q31
                                have q33 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q5)) _ (HeckeWeil.Money.payLeaf 0 6000099 q4)
                                have q34 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q2) _ q33
                                have q35 := HeckeWeil.Money.DB.rpPos _ q5 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                have q36 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _)
                                  (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q5 q5 (@HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr q5)))
                                have q37 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q3) q36
                                have q38 := HeckeWeil.Money.Translate.yes _ _ q37 (Param.r_eq u.base)
                                have q39 := HeckeWeil.Money.DB.logPosLe _ _ q35 (HeckeWeil.Money.flipEq _ _ q38)
                                have q40 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 6000099 q25 _ _ _ (@HeckeWeil.Money.payLeft 6000099 q9 _ _ _ (@HeckeWeil.Money.payLeaf 6000099 6000099 _)))
                                  (HeckeWeil.Money.payLeft _ _ _ q25 _ q34) q39
                                have q41 := HeckeWeil.Money.stepTL _ _ _ q35 (HeckeWeil.Money.flipEq _ _ q38)
                                have q42 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q3 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100) (@HeckeWeil.Money.NormLemma.tr _ _ _
                                  (@HeckeWeil.Money.NormLemma.co₂ _ q3 q3 _ _ (HeckeWeil.Money.NormLemma.rr q3) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat q3 99))
                                have q43 := HeckeWeil.Money.Translate.r_le _ _ _ _ q42 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
                                have q44 := HeckeWeil.Money.Translate.yes _ _ q43 (@And.left _ _ (@ParamV.P_bounds u))
                                have q45 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.DB.evenPos _ 100 q41) q44
                                have q46 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q2 + (HeckeWeil.Money.scale 6000099 q4 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q5))) _
                                  (HeckeWeil.Money.payRight _ _ _ q9 _ q22)
                                have q47 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6000099 q4 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q5)) _ (HeckeWeil.Money.payLeaf 0 60001 q2)
                                have q48 := HeckeWeil.Money.payLe _ _ _ _ _ _ q46 (HeckeWeil.Money.payLeft _ _ _ q17 _ q47) q45
                                have q57 := fun (q49 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q50 : HeckeWeil.Money.scale 10000 (Real.log
                                  (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q52 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                                  (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q49 :);
                                  have q53 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _)))
                                  (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) q50 :); have q56 := (fun (q51 : Real.log
                                  (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q54 := (HeckeWeil.Money.stepTL _ _ _ q53 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
                                  (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q51) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q52 q54) :) :); (HeckeWeil.Money.refuteLe _ _ q56 :)
                                have q58 := HeckeWeil.Money.protectCut _ q57 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                have q59 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                have q60 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
                                  (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                  (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                have q61 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q60
                                have q62 := HeckeWeil.Money.NormLemma.tr _ _ _ q61 (@HeckeWeil.Money.NormLemma.ti1' _)
                                have q63 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q62
                                have q64 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q63) (HeckeWeil.Money.NormLemma.rr q5)
                                have q65 := HeckeWeil.Money.Translate.yes _ _ q64 (Param.t_big u.base)
                                have q66 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q65
                                have q67 := HeckeWeil.Money.payZero 6000099 (HeckeWeil.Money.scale 60001 q2 + (HeckeWeil.Money.scale 6000099 q4 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q5)) + q17)
                                have q68 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6000099 q4) _ q26
                                have q69 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 60001 q2) _ q68
                                have q70 := HeckeWeil.Money.payLt _ _ _ _ _ _ q67 (HeckeWeil.Money.payLeft _ _ _ q17 _ q69) (HeckeWeil.Money.DB.mulPP _ _ q58 q66)
                                have q71 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 60001 q2 + (HeckeWeil.Money.scale 6000099 q4 + q6)) _ (@HeckeWeil.Money.payRight 1 _ _ q9 q11 (@HeckeWeil.Money.payLeft 1 _ _ q12 q11
                                  (@HeckeWeil.Money.payLeaf 1 1 q11)))
                                have q72 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 60001 q2) _ (@HeckeWeil.Money.payLeft 1 _ _ q6 q4 (@HeckeWeil.Money.payLeaf 6000099 1 q4))
                                have q73 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 100 q41) q44
                                have q74 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.oddSame (ParamV.P u) 30000) q73
                                have q78 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Nat.cast (ParamV.W u))) _ (HeckeWeil.Money.payLeaf 0 1 q10)
                                have q79 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q3) _ q78
                                have q80 := HeckeWeil.Money.payLeaf 1 1 (Nat.cast (ParamV.W u))
                                have q81 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q10) _ q80
                                have q82 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q3) _ q81
                                have q87 := fun (q75 : Nat.cast (ParamV.W u) = q10) (q76 : Nat.cast (ParamV.W u) ≤ q3) => have q83 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q79 q82 (HeckeWeil.Money.flipEq _ _ q75) :); have q86 := (fun
                                  (q77 : q3 < q10) => have q84 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 0 _ _ _ q3 q10 (@HeckeWeil.Money.payLeft 1 _ _ _ q3 (@HeckeWeil.Money.payLeaf 0 1 q3))
                                  (@HeckeWeil.Money.payRight 1 _ _ _ q10 (@HeckeWeil.Money.payRight 1 _ _ _ q10 (HeckeWeil.Money.payLeaf 0 1 q10))) q77) (@HeckeWeil.Money.payLe 1 _ _ _ _ q3 (@HeckeWeil.Money.payRight 1 _ _ _ _
                                  (@HeckeWeil.Money.payLeft 1 _ _ _ _ q80)) (@HeckeWeil.Money.payLeft 1 _ _ _ q3 (@HeckeWeil.Money.payLeaf 0 1 q3)) q76) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q83 q84) :) :);
                                  (HeckeWeil.Money.refuteLt _ _ q86 :)
                                have q88 := HeckeWeil.Money.NormLemma.rr (Nat.cast (ParamV.W u))
                                have q89 := HeckeWeil.Money.Translate.rpowN (ParamV.P u) 60001
                                have q90 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (ParamV.P u)) (HeckeWeil.Money.NormLemma.qp_nat 60000)
                                have q91 := HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 60000
                                have q92 := HeckeWeil.Money.NormLemma.tr _ _ _ q89 (HeckeWeil.Money.NormLemma.tr _ _ _ q90 q91)
                                have q93 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.r_eq _ _ _ _ q88 q92) (ParamV.W_real u)
                                have q94 := HeckeWeil.Money.Translate.n_lt _ _ _ _ (HeckeWeil.Money.NormLemma.rr q3) q88
                                have q100 := fun (q1 : ¬ParamV.r u < ParamV.W u) => have q95 := (HeckeWeil.Money.refuteLt _ _ (HeckeWeil.Money.Translate.no _ _ q94 q1) :); have q96 := (HeckeWeil.Money.Bridge.cmpLe _ _ _
                                  (HeckeWeil.Money.Bridge.right q10) _ _ _ (HeckeWeil.Money.Bridge.right q3) q74 (HeckeWeil.Money.protectCut _ q87 q93 q95) :); have q97 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q71
                                  (HeckeWeil.Money.payLeft _ _ _ q13 _ q72) q96 :); have q98 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q40 q48) (HeckeWeil.Money.stepTL _ _ _ q70 q97) :);
                                  (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q32 q98) :)
                                exact Classical.byContradiction q100)

lemma step_lt (i : Vertex u) (b : Fin u.r) (k : Fin u.d) : (b:ℕ) * (i k:ℕ) < u.r :=
  lt_of_le_of_lt (Nat.mul_le_mul_left _ (show (i k:ℕ) ≤ 1 by omega))
    (by rw [mul_one]; exact b.isLt)

def step (i : Vertex u) (b : Fin u.r) : u.Box :=
  fun k => ⟨_, (step_lt i b k).trans r_lt_W⟩

lemma tag_sub (q : Key u) (i : Vertex u) (e : Dir u) (x : u.Box) (z : u.Γ)
    (b : Fin u.r) (hx : ∀ k, u.r ≤ (x k:ℕ)) :
    tagV q e (x - step i b) z b = tagV q (e - dir i) x z b := by
  rw [tagV, tagV]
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

variable (p : PacketV u)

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
   let q2 : ℝ := Nat.cast (ParamV.W u)
   let q3 := Real.log (ParamV.P u)
   let q4 : ℝ := Nat.cast (Param.r u.base)
   let q5 := Real.log q4
   let q6 : ℝ := Nat.cast u.base.t
   let q7 := HeckeWeil.Money.scale 90099 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q6)
   let q8 := HeckeWeil.Money.scale 90100 q5 + q7
   let q9 := HeckeWeil.Money.scale 60001 q3 + q8
   let q10 := ParamV.P u ^ 59000
   let q11 := Real.log q10
   let q12 := Real.log q10⁻¹
   have q13 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q12) _ (HeckeWeil.Money.payLeaf 0 1 q11)
   let q14 := q2⁻¹
   let q15 := Real.log q14
   have q16 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q15 + HeckeWeil.Money.scale 1 (Real.log q2)) _ q13
   let q17 : ℝ := Nat.cast (ParamV.d u)
   let q18 := q4 * q17
   let q19 := HeckeWeil.Money.scale 1 (Real.log q18)
   let q20 := q14 * q18
   let q21 := Real.log q20
   let q22 := q19 + (HeckeWeil.Money.scale 1 (Real.log q17) + HeckeWeil.Money.scale 1 q21)
   let q23 := HeckeWeil.Money.scale 90099 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q6))
   let q24 := HeckeWeil.Money.scale 1 (Real.log (ParamV.P u ^ 100)) + q23
   let q25 := Real.log (ParamV.P u ^ 60001)
   let q26 := HeckeWeil.Money.scale 901 (Real.log (q4 ^ 100))
   let q27 := HeckeWeil.Money.scale 1 q25 + q26
   let q28 := q22 + (q24 + q27)
   have q29 := HeckeWeil.Money.payLeft _ _ _ q28 _ (HeckeWeil.Money.payRight _ _ _ q9 _ q16)
   have q30 := HeckeWeil.Money.payLeft _ _ _ q8 _ (HeckeWeil.Money.payLeaf 60001 59000 q3)
   let q31 := HeckeWeil.Money.scale 0 q11 + HeckeWeil.Money.scale 1 q12 + (HeckeWeil.Money.scale 1 q15 + HeckeWeil.Money.scale 1 (Real.log q2))
   have q32 := HeckeWeil.Money.payLeft _ _ _ q28 _ (HeckeWeil.Money.payLeft _ _ _ q31 _ q30)
   let q33 := HeckeWeil.Money.scale 119001 q3 + q8
   have q34 := HeckeWeil.Money.payScale 1 59000 (q9 + q31 + q28) (q33 + q31 + q28) q3 q32
   have q35 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog (ParamV.P u) 59000)
   have q36 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q11) _ (HeckeWeil.Money.payLeaf 1 1 q12)
   have q37 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q15 + HeckeWeil.Money.scale 1 (Real.log q2)) _ q36
   have q38 := HeckeWeil.Money.payLeft _ _ _ q28 _ (HeckeWeil.Money.payRight _ _ _ q33 _ q37)
   have q39 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payNeg 1 _ _ q11 (@HeckeWeil.Money.payLeft 1 _ _ q28 q11 (@HeckeWeil.Money.payRight 1 q31 _ q33 q11 q16))) q38 (HeckeWeil.Money.flipEq _ _ (Real.log_inv q10))
   have q40 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.log q2)) _ (HeckeWeil.Money.payLeaf 0 1 q15)
   let q41 := HeckeWeil.Money.scale 1 q11 + HeckeWeil.Money.scale 2 q12
   have q42 := HeckeWeil.Money.payRight _ _ _ q33 _ (HeckeWeil.Money.payRight _ _ _ q41 _ q40)
   have q43 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q15) _ (HeckeWeil.Money.payLeaf 0 1 (Real.log q2))
   have q44 := HeckeWeil.Money.payRight _ _ _ q33 _ (HeckeWeil.Money.payRight _ _ _ q41 _ q43)
   have q45 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q28 _ q44)
   have q46 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q28 _ q42) q45 (HeckeWeil.Money.weakenEq _ _ (Real.log_inv q2))
   have q47 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q29 q34 q35) (HeckeWeil.Money.stepLL _ _ _ q39 q46)
   have q48 := HeckeWeil.Money.payRight _ _ _ q22 _ (@HeckeWeil.Money.payLeft 1 _ q24 q27 _ (@HeckeWeil.Money.payLeft 1 _ _ q23 _ (@HeckeWeil.Money.payLeaf 0 1 _)))
   let q49 := q41 + (HeckeWeil.Money.scale 0 q15 + HeckeWeil.Money.scale 0 (Real.log q2))
   let q50 := q33 + q49
   let q51 := HeckeWeil.Money.scale 0 (Real.log (ParamV.P u ^ 100)) + q23
   let q52 := q22 + (q51 + q27)
   have q53 := HeckeWeil.Money.payLeft _ _ _ q52 _ (@HeckeWeil.Money.payLeft 100 q33 _ q49 q3 (@HeckeWeil.Money.payLeft 100 _ _ q8 q3 (@HeckeWeil.Money.payLeaf 119001 100 q3)))
   let q54 := HeckeWeil.Money.scale 119101 q3 + q8 + q49 + q52
   have q55 := HeckeWeil.Money.payScale 1 100 (q50 + q52) q54 q3 q53
   have q56 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog (ParamV.P u) 100)
   have q57 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q50 _ q48) q55 q56
   have q58 := HeckeWeil.Money.payLeft _ _ _ q52 _ (@HeckeWeil.Money.payLeft 60001 _ _ q49 q3 (@HeckeWeil.Money.payLeft 60001 _ _ q8 q3 (@HeckeWeil.Money.payLeaf 59100 60001 q3)))
   let q59 := HeckeWeil.Money.scale 59100 q3
   let q60 := q59 + q8 + q49
   have q61 := HeckeWeil.Money.payScale 1 60001 (q60 + q52) q54 q3 q58
   have q62 := HeckeWeil.Money.payRight _ _ _ q22 _ (@HeckeWeil.Money.payRight 1 q27 _ q51 q25 (@HeckeWeil.Money.payLeft 1 _ _ q26 q25 (@HeckeWeil.Money.payLeaf 1 1 q25)))
   have q63 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog (ParamV.P u) 60001)
   have q64 := HeckeWeil.Money.payLe _ _ _ _ _ _ q61 (HeckeWeil.Money.payRight _ _ _ q60 _ q62) q63
   have q65 := HeckeWeil.Money.payLeft _ _ _ q49 _ (@HeckeWeil.Money.payRight 90100 _ q8 q59 q5 (@HeckeWeil.Money.payLeft 90100 _ _ q7 q5 (@HeckeWeil.Money.payLeaf 0 90100 q5)))
   let q66 := HeckeWeil.Money.scale 2 q25 + q26
   let q67 := q51 + q66
   let q68 := q22 + q67
   let q69 := q59 + (HeckeWeil.Money.scale 0 q5 + q7) + q49
   have q70 := HeckeWeil.Money.payScale 901 100 (q69 + q68) (q60 + q68) q5 (HeckeWeil.Money.payLeft _ _ _ q68 _ q65)
   have q71 := HeckeWeil.Money.payRight _ _ _ q22 _ (@HeckeWeil.Money.payRight 901 q66 _ q51 _ (@HeckeWeil.Money.payRight 901 q26 _ _ _ (@HeckeWeil.Money.payLeaf 901 901 _)))
   have q72 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q4 100)
   have q73 := HeckeWeil.Money.payLe _ _ _ _ _ _ q70 (HeckeWeil.Money.payRight _ _ _ q69 _ q71) q72
   have q74 := HeckeWeil.Money.payLeaf 0 90099 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q6)
   have q75 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q5) _ q74
   have q76 := HeckeWeil.Money.payLeft _ _ _ q49 _ (HeckeWeil.Money.payRight _ _ _ q59 _ q75)
   let q77 := HeckeWeil.Money.scale 2 q25 + HeckeWeil.Money.scale 1802 (Real.log (q4 ^ 100))
   let q78 := q51 + q77
   have q79 := HeckeWeil.Money.payRight _ _ _ q22 _ (@HeckeWeil.Money.payLeft 90099 q51 _ q77 _ (@HeckeWeil.Money.payRight 90099 q23 _ _ _ (@HeckeWeil.Money.payLeaf 90099 90099 _)))
   let q80 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q6)
   let q81 := q59 + (HeckeWeil.Money.scale 0 q5 + q80)
   let q82 := q81 + q49
   have q83 := HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.rpLog _ q6 _ (@HeckeWeil.Money.NormLemma.ticomm q6 _) (@HeckeWeil.Money.relax _ _ (@HeckeWeil.Money.NormLemma.qp_pos 1 0)))
   have q84 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ (q22 + q78) _ q76) (HeckeWeil.Money.payRight _ _ _ q82 _ q79) q83
   have q85 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q57 q64) (HeckeWeil.Money.stepLL _ _ _ q73 q84)
   let q86 := HeckeWeil.Money.scale 0 (Real.log (ParamV.P u ^ 100)) + HeckeWeil.Money.scale 180198 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q6)) + q77
   have q87 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log q17)) _ (HeckeWeil.Money.payLeaf 0 1 q21)
   have q88 := HeckeWeil.Money.payLeft _ _ _ q86 _ (HeckeWeil.Money.payRight _ _ _ q19 _ q87)
   let q89 := HeckeWeil.Money.scale 0 q21
   let q90 := q19 + (HeckeWeil.Money.scale 1 (Real.log q17) + q89)
   let q91 := q90 + q86
   have q92 := HeckeWeil.Money.payLeft _ _ _ q91 _ (@HeckeWeil.Money.payRight 1 q49 _ q81 q15 (@HeckeWeil.Money.payRight 1 _ _ q41 q15 (@HeckeWeil.Money.payLeft 1 _ _ _ q15 (HeckeWeil.Money.payLeaf 0 1 q15))))
   let q93 := HeckeWeil.Money.scale 1 q15 + HeckeWeil.Money.scale 0 (Real.log q2)
   let q94 := q41 + q93
   have q95 := HeckeWeil.Money.payRight _ _ _ (q81 + q94) _ (@HeckeWeil.Money.payLeft 1 q90 _ q86 _ (@HeckeWeil.Money.payLeft 1 q19 _ _ _ (@HeckeWeil.Money.payLeaf 1 1 _)))
   have q96 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q10) (HeckeWeil.Money.DB.evenNN (ParamV.P u) 29500)
   have q97 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ q17 q17 _ _ (@HeckeWeil.Money.NormLemma.rr q17) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rdiv _ q2)
     (@HeckeWeil.Money.NormLemma.ticomm q4 q14))) (@HeckeWeil.Money.NormLemma.tr _ _ q20 (@HeckeWeil.Money.NormLemma.ticomm q17 _) (@HeckeWeil.Money.NormLemma.tiass q14 q4 q17))
   have q98 := HeckeWeil.Money.Translate.rdiv 1 (ParamV.P u ^ 59000 :)
   have q99 := HeckeWeil.Money.Translate.rpowN (ParamV.P u) 59000
   have q100 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (ParamV.P u)) (HeckeWeil.Money.NormLemma.qp_nat 58999)
   have q101 := HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 58999
   have q102 := HeckeWeil.Money.NormLemma.tr _ _ _ q99 (HeckeWeil.Money.NormLemma.tr _ _ _ q100 q101)
   have q103 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q102)
   have q104 := HeckeWeil.Money.NormLemma.tr _ _ _ q103 (HeckeWeil.Money.NormLemma.ti1' (q10⁻¹))
   have q105 := HeckeWeil.Money.Translate.r_le _ _ _ _ q97 (HeckeWeil.Money.NormLemma.tr _ _ _ q98 q104)
   have q109 := HeckeWeil.Money.payLeft _ _ _ q94 _ (@HeckeWeil.Money.payRight 1 _ _ q59 q5 (@HeckeWeil.Money.payLeft 1 _ _ q80 q5 (@HeckeWeil.Money.payLeaf 0 1 q5)))
   have q110 := HeckeWeil.Money.payLeft _ _ _ q89 _ (HeckeWeil.Money.payLeaf 1 1 (Real.log q17))
   have q111 := HeckeWeil.Money.payLeft _ _ _ q86 _ (HeckeWeil.Money.payRight _ _ _ q19 _ q110)
   let q112 := q59 + (HeckeWeil.Money.scale 1 q5 + q80) + q94
   have q113 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q91 _ q109) (HeckeWeil.Money.payRight _ _ _ q112 _ q111)
   have q119 := fun (q114 : 0 < q20) (q115 : 0 ≤ q14) => have q118 := (fun (q116 : q18 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q115 q116) q114 :); (HeckeWeil.Money.refuteLe _ _ q118 :)
   have q120 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q2)
   have q121 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q2) q120
   let q125 := q19 + (HeckeWeil.Money.scale 2 (Real.log q17) + q89)
   have q126 := HeckeWeil.Money.payRight _ _ _ q125 _ (@HeckeWeil.Money.payLeft 90099 q51 _ q77 _ (@HeckeWeil.Money.payRight 90099 q23 _ _ _ (@HeckeWeil.Money.payLeaf 90099 90099 _)))
   have q127 := HeckeWeil.Money.payLeft _ _ _ q94 _ (@HeckeWeil.Money.payRight 90099 _ _ q59 q5 (@HeckeWeil.Money.payLeft 90099 _ _ q80 q5 (@HeckeWeil.Money.payLeaf 1 90099 q5)))
   have q128 := HeckeWeil.Money.payLeft _ _ _ (q125 + q78) _ q127
   have q129 := HeckeWeil.Money.DB.rpPos _ q6 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q130 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q6 q6
     (@HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr q6)))
   have q131 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q4) q130
   have q132 := HeckeWeil.Money.Translate.yes _ _ q131 (Param.r_eq u.base)
   have q133 := HeckeWeil.Money.DB.logPosLe _ _ q129 (HeckeWeil.Money.flipEq _ _ q132)
   have q134 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q112 _ q126) q128 q133
   have q135 := HeckeWeil.Money.payLeaf 901 901 (Real.log (q4 ^ 100) :)
   have q136 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 q25) _ q135
   have q137 := HeckeWeil.Money.payRight _ _ _ q125 _ (HeckeWeil.Money.payRight _ _ _ q51 _ q136)
   let q138 := HeckeWeil.Money.scale 90100 q5 + q80
   have q139 := HeckeWeil.Money.payRight _ _ _ (q59 + q138 + q94) _ q137
   have q140 := HeckeWeil.Money.payLeft _ _ _ (q125 + q67) _ (@HeckeWeil.Money.payLeft 901 _ _ q94 q3 (@HeckeWeil.Money.payLeft 901 q59 _ q138 q3 (@HeckeWeil.Money.payLeaf 59100 901 q3)))
   have q141 := HeckeWeil.Money.stepTL _ _ _ q129 (HeckeWeil.Money.flipEq _ _ q132)
   have q142 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q4 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100) (@HeckeWeil.Money.NormLemma.tr _ _ _
     (@HeckeWeil.Money.NormLemma.co₂ _ q4 q4 _ _ (HeckeWeil.Money.NormLemma.rr q4) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat q4 99))
   have q143 := HeckeWeil.Money.Translate.r_le _ _ _ _ q142 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
   have q144 := HeckeWeil.Money.Translate.yes _ _ q143 (@And.left _ _ (@ParamV.P_bounds u))
   have q145 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.DB.evenPos _ 100 q141) q144
   have q146 := HeckeWeil.Money.stepLL _ _ _ q134 (HeckeWeil.Money.payLe _ _ _ _ _ _ q139 q140 q145)
   have q147 := HeckeWeil.Money.payLeaf 0 1 (Real.log (ParamV.P u ^ 100) :)
   have q148 := HeckeWeil.Money.payLeft _ _ _ q66 _ (HeckeWeil.Money.payLeft _ _ _ q23 _ q147)
   let q149 := HeckeWeil.Money.scale 60001 q3 + q138
   let q150 := q149 + q94
   have q151 := HeckeWeil.Money.payRight _ _ _ q150 _ (HeckeWeil.Money.payRight _ _ _ q90 _ q148)
   have q157 := fun (q152 : 0 < q18) (q153 : 0 ≤ q4) => have q156 := (fun (q154 : q17 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q153 q154) q152 :); (HeckeWeil.Money.refuteLe _ _ q156 :)
   have q158 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q4)
   have q159 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (ParamV.P u)) (HeckeWeil.Money.NormLemma.qp_nat 99)
   have q160 := HeckeWeil.Money.NormLemma.tr _ _ _ q159 (HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 99)
   have q161 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (ParamV.P u) 100) q160
   have q162 := HeckeWeil.Money.Translate.r_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q17) q161
   have q163 := HeckeWeil.Money.Translate.yes _ _ q162 (ParamV.d_real u)
   have q166 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 100 q141) q144
   have q167 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q10) (HeckeWeil.Money.DB.evenPos _ 59000 q166)
   let q168 := q24 + q66
   have q169 := HeckeWeil.Money.payLeft _ _ _ (q90 + q168) _ (@HeckeWeil.Money.payRight 1 _ q94 q149 q12 (@HeckeWeil.Money.payLeft 1 _ q41 q93 q12 q36))
   have q170 := HeckeWeil.Money.payLeft _ _ _ q168 _ (HeckeWeil.Money.payRight _ _ _ q19 _ q87)
   let q171 := HeckeWeil.Money.scale 1 q11 + HeckeWeil.Money.scale 1 q12 + q93
   have q172 := HeckeWeil.Money.payRight _ _ _ (q149 + q171) _ q170
   have q174 := HeckeWeil.Money.payLeft _ _ _ (q22 + q168) _ (@HeckeWeil.Money.payLeft 90099 q149 q9 q171 _ (@HeckeWeil.Money.payRight 90099 q138 q8 _ _ (@HeckeWeil.Money.payRight 90099 q80 q7 _ _ q74)))
   have q183 := fun (q175 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q176 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q178 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q175 :); have q179 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 48045692 _))) q176 :); have q182 := (fun (q177 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q180 := (HeckeWeil.Money.stepTL _ _ _ q179 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _
     (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q177) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q178 q180) :) :);
     (HeckeWeil.Money.refuteLe _ _ q182 :)
   have q184 := HeckeWeil.Money.protectCut _ q183 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have q185 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q186 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
     (HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
     (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
   have q187 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q186
   have q188 := HeckeWeil.Money.NormLemma.tr _ _ _ q187 (@HeckeWeil.Money.NormLemma.ti1' _)
   have q189 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q188
   have q190 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q189) (HeckeWeil.Money.NormLemma.rr q6)
   have q191 := HeckeWeil.Money.Translate.yes _ _ q190 (Param.t_big u.base)
   have q192 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q191
   have q193 := HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payZero 90099 _) q174 (HeckeWeil.Money.DB.mulPP _ _ q184 q192)
   have q194 := HeckeWeil.Money.payLeft _ _ _ q26 _ (HeckeWeil.Money.payLeaf 1 1 q25)
   have q195 := HeckeWeil.Money.payRight _ _ _ q22 _ (HeckeWeil.Money.payRight _ _ _ q24 _ q194)
   have q196 := HeckeWeil.Money.payRight _ _ _ (q9 + q171) _ q195
   have q197 := HeckeWeil.Money.payLeft _ _ _ q28 _ (@HeckeWeil.Money.payRight 1 q171 _ q9 _ (@HeckeWeil.Money.payRight 1 q93 _ _ _ (@HeckeWeil.Money.payRight 1 _ _ _ _ (HeckeWeil.Money.payLeaf 0 1 (Real.log q2)))))
   have q202 := fun (q198 : 0 < q14) => have q201 := (fun (q199 : q2 ≤ 0) => have q200 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.invSame q2) q199 :); (HeckeWeil.Money.absurdLe _ _ q200 q198 :) :);
     (HeckeWeil.Money.refuteLe _ _ q201 :)
   have q208 := fun (q203 : 0 < q20) (q204 : 0 ≤ q18) => have q207 := (fun (q205 : q14 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q205 q204) q203 :); (HeckeWeil.Money.refuteLe _ _ q207 :)
   have q209 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q17)
   have q211 := HeckeWeil.Money.Translate.rpowN (ParamV.P u) 60001
   have q212 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (ParamV.P u)) (HeckeWeil.Money.NormLemma.qp_nat 60000)
   have q213 := HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 60000
   have q214 := HeckeWeil.Money.NormLemma.tr _ _ _ q211 (HeckeWeil.Money.NormLemma.tr _ _ _ q212 q213)
   have q215 := HeckeWeil.Money.Translate.r_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) q214
   have q216 := HeckeWeil.Money.Translate.yes _ _ q215 (ParamV.W_real u)
   have q223 := fun (q1 : (¬Nat.cast (ParamV.d u) * (Nat.cast (ParamV.r u) / q2) ≤ 1 / ParamV.P u ^ 59000 :)) => have q106 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q105 q1) :);
     have q107 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.stepLT _ _ _ q96 q106) :); have q108 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q82 _ q88) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q92 q95)
     (HeckeWeil.Money.weakenEq _ _ q107) :); have q122 := (HeckeWeil.Money.protectCut _ q119 (HeckeWeil.Money.stepLT _ _ _ q96 q106) q121 :); have q123 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q122) :);
     have q124 := (HeckeWeil.Money.stepLL _ _ _ q108 (HeckeWeil.Money.payLe _ _ _ _ _ _ q95 q113 q123) :); have q164 := (HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.protectCut _ q157 q122 q158) (HeckeWeil.Money.weakenEq _ _ q163) :);
     have q165 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ _ _ (@HeckeWeil.Money.payLeft 1 q90 q125 q67 _ (HeckeWeil.Money.payRight _ _ _ q19 _ q110))) q151 q164 :);
     have q173 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q169 q172 (HeckeWeil.Money.DB.logPosLt _ _ q167 q106) :); have q210 := (HeckeWeil.Money.protectCut _ q208 (HeckeWeil.Money.stepLT _ _ _ q96 q106)
     (HeckeWeil.Money.DB.mulNN _ _ q158 q209) :); have q217 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.protectCut _ q202 q210) (HeckeWeil.Money.weakenEq _ _ q216) :); have q218 := (HeckeWeil.Money.DB.logPosLe _ _ q217
     (HeckeWeil.Money.flipEq _ _ q216) :); have q219 := (HeckeWeil.Money.stepTL _ _ _ q193 (HeckeWeil.Money.payLe _ _ _ _ _ _ q196 q197 q218) :); have q220 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q165 q173) q219 :);
     have q221 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q124 q146) q220 :); have q222 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q47 q85) q221 :); (HeckeWeil.Money.crash _ q222 :)
   exact Classical.byContradiction q223)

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
  rw [PacketV.tag, hm, hb, PacketV.tag] at h
  exact h (tag_sub _ _ _ _ _ _ hx)

end OAI.NumberTheory.ShaFiniteness.EdgeV
