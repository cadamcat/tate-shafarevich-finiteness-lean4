-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Pages
public import OAI.NumberTheory.RankCircuits.Rectangle.Eval
public import OAI.NumberTheory.EllipticRank.QBar.Flat

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096

namespace Plates

variable {plain : Bool} (z : Plates plain) {o : Obs z.G}

theorem mem_MM {s x y A} {a : z.C.Pin o (Knobs.prod z.w z.w)} :
    a ∈ₕ z.MM s x y A ↔
      ∃ hx hy, z.br s A (z.ev s x ((z.V x).view a.fst hx)) =
               z.ev s y ((z.V y).view a.snd hy) := by
  unfold MM
  constructor
  · intro h
    have k := (((z.ev s x).prod (z.ev s y)).preimage (z.br s A).graph).hi h
    rw [← Obj.Sub.view_mem (h := k), Hom.mem_preimage, Hom.prod_apply,
      Hom.pair_mem_graph, Obj.El.view_fst, Obj.El.view_snd] at h
    exact ⟨_,_,h⟩
  · rintro ⟨hx,hy,e⟩
    rw [← Obj.Sub.view_mem (h := Zone.mem_prod.mpr ⟨hx,hy⟩), Hom.mem_preimage, Hom.prod_apply,
      Hom.pair_mem_graph, Obj.El.view_fst, Obj.El.view_snd]
    exact e

theorem mem_ev_ker {s x} {a : z.C.Pin o z.w} :
    a ∈ₕ (z.ev s x).ker.zone ↔ ∃ h, z.ev s x ((z.V x).view a h) = 0 := by
  constructor
  · exact fun h => ⟨(z.ev s x).ker.hi h, Hom.mem_ker.mp (Obj.Sub.view_mem.mpr h)⟩
  · rintro ⟨h,e⟩
    exact Obj.Sub.view_mem.mp (Hom.mem_ker.mpr e)

variable [Pages z]

theorem MM_zero {s} (hs : z.Live s) (x y) :
    z.MM s x y 0 = (z.v x).prod (z.ev s y).ker.zone := by
  ext
  rw [z.mem_MM, z.br_zero hs, Zone.mem_prod,z.mem_ev_ker]
  constructor
  · rintro ⟨hx,hy,h⟩
    rw [Hom.zero_apply] at h
    exact ⟨hx,hy,h.symm⟩
  · rintro ⟨hx,hy,h⟩
    exact ⟨hx,hy, (Hom.zero_apply _).trans h.symm⟩

theorem ht_MM_zero {s} (hs : z.Live s) (x y) :
    z.height (z.MM s x y 0) = z.height (z.ev s y).ker.zone := by
  rw [z.MM_zero hs, Chassis.height,z.Q.ht_prod]
  change z.height (z.v x) + _ = _
  rw [z.ht_v, zero_add]

theorem ev_view {s x y} (hs : z.Live s)
    (hx : z.Width x) (hy : z.Width y) {a : z.C.Pin o z.w} (u : a ∈ₕ z.v x) (v : a ∈ₕ z.v y) :
    z.ev s x ((z.V x).view a u) = z.ev s y ((z.V y).view a v) := by
  wlog h : x ≤ y generalizing x y
  · exact (this hy hx v u (le_of_not_ge h)).symm
  have p := hx.pass hy (by (set_option backward.isDefEq.respectTransparency false in
                            let q2 := z.toSettings
                            let q3 := Scale.v q2.sharp
                            have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                            let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                            let q7 := Tropic.Step.two q6
                            let q8 := x - y
                            let q9 := max q8 0
                            let q10 := Tropic.Op.sub q6 q9 q8
                            let q11 : (Tropic.Basis q6) := { base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q10) fun h => q8) (Tropic.fork q6 2 (fun h => q9) (Tropic.fork q6 3 (fun h => Tropic.Op.sub q6 q9
                              (Tropic.Step.zero q6)) fun h => Tropic.Step.zero q6)) }
                            have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q11 0 q10 11 rfl rfl) _ _ (Tropic.spot_intro q6 q11 1 q8 11 rfl rfl) _ _ (Tropic.spot_intro q6 q11 2 q9 11 rfl rfl) (Tropic.Op.subRow q6 q9 q8)
                            have q13 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q6 q11 _ _ (@Tropic.spot_intro q6 q11 3 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q6 q11 4 _ 11 rfl rfl) q9 _ (Tropic.spot_intro q6 q11 2 q9 11 rfl rfl)
                              (@Tropic.Op.subRow q6 q9 _))
                            have q14 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q12 _ q13)
                            have q15 := Tropic.spot_intro q6 q11 4 (Tropic.Step.zero q6) 11 rfl rfl
                            have q16 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q6)
                            have q17 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ q15 (Tropic.Step.of_zero _ _ false q16)
                            have q18 := Tropic.Lin.plus _ _ _ _ _ q14 (Tropic.Pack.spot (Nat.pow 11 4)) q17
                            have q20 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro q6 q11 3 _ 11 rfl rfl) (Tropic.Op.maxY q6 q8 (Tropic.Step.zero q6))
                            let q27 := Tropic.Step.one q6
                            let q29 := q2.bar
                            have q30 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) q29 q27) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                            have q31 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q29 q27 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q30)
                            have q54 := fun (q1 : ¬AlmostLE q3 x y) => have q28 := (fun (q26 : ¬Tropic.Cmp q6 q3 q27 q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q26) :); have q32 := (Tropic.Step.cmp_link _ _ _ _
                              (Classical.byContradiction q28) q31 :); have q39 := (fun (q33 : ¬Tropic.Good q6 false false q10) => have q34 := (Tropic.Op.maxComp q6 q8 (Tropic.Step.zero q6) q33 :);
                              have q35 := (Tropic.Lin.ofGood _ _ false q9 true _ _ (@Tropic.spot_intro q6 q11 3 _ 11 rfl rfl) q34 :); have q36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))
                              (Tropic.Lin.ofGood _ _ false q9 true _ _ q15 rfl) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q35 :); have q37 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q11 _ q9 _
                              (@Tropic.Lin.radd q6 q11 _ _ (@Tropic.spot_intro q6 q11 3 _ 11 rfl rfl) _ _ q15 q9 _ (Tropic.spot_intro q6 q11 2 q9 11 rfl rfl) (@Tropic.Op.subRow q6 q9 _))) _ q36 :); (Tropic.Lin.finish q6 q11 false q9 true
                              (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q6 q11 2 q9 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4)))
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) q37 0
                              (@Tropic.checked q6 q11 _ 11 rfl rfl) q32 :) :); have q41 := (fun (q25 : Tropic.Cmp q6 q7 q9 q10) => Tropic.Step.cmp_link _ _ _ _ q25 q32 (Classical.byContradiction q39) :);
                              have q42 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q11 0 q10 11 rfl rfl) q41 :); have q46 := (fun (q23 : ¬Tropic.Cmp q6 q7 q9 q8) => have q24 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                              (Tropic.spot_intro q6 q11 1 q8 11 rfl rfl) q23 :); have q43 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) q24 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q42 :);
                              have q44 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q11 _ q9 _ q12) _ q43 :); (Tropic.Lin.finish _ _ _ _ true _ (Tropic.spot_intro q6 q11 2 q9 11 rfl rfl) _ q44 0
                              (@Tropic.checked q6 q11 _ 11 rfl rfl) q32 :) :); have q49 := (fun (q22 : Tropic.Good q6 true false q8) => have q47 := (Tropic.Step.sign_zero _ _ q22 (@Iff.mp _ _ (@Tropic.Op.leSub q6 x y) h) :);
                              (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q46) q32 q47 :) :); have q51 := (fun (q4 : ¬Tropic.Cmp q6 q7 q8 q10) => have q19 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                              (Tropic.spot_intro q6 q11 0 q10 11 rfl rfl) q4 :); have q21 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q19 (Tropic.Pack.spot (Nat.pow 11 3)) q20 :);
                              (Tropic.Lin.finish q6 q11 true q8 false (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q6 _ 1 q8 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                              (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3))
                              (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))
                              (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q21) 0 (@Tropic.checked q6 q11 _ 11 rfl rfl) q49 :) :); have q52 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q46) q32 :);
                              (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q51) q52 (Classical.byContradiction q39) :)
                            exact Classical.byContradiction q54))
  have k : z.vx x y 1 ((z.V x).view a u) = (z.V y).view a v := by
    rw [z.vx_view p,Obj.view_eq,z.track_one,act_id,sub_self]
    exact Zone.zero_mem _
  rw [← k, ← Hom.comp_apply,z.ev_vx hs p,z.ver_one hs,Hom.id_comp]

theorem MM_width_le {s x x' y y'} (hs : z.Live s)
    (hx : z.Width x) (hx' : z.Width x') (hy : z.Width y) (hy' : z.Width y')
    (h : x ≤ₐ[z.G.v] x') (k : y ≤ₐ[z.G.v] y') (A) :
    z.MM s x y A ≤ z.MM s x' y' A := by
  intro _ _ ha
  obtain ⟨u,v,e⟩ := z.mem_MM.mp ha
  refine z.mem_MM.mpr ⟨z.v_mono hx hx' h u, z.v_mono hy hy' k v, ?_⟩
  rwa [z.ev_view hs hx' hx _ u, z.ev_view hs hy' hy _ v]

theorem MM_width {s x x' y y'} (hs : z.Live s)
    (hx : z.Width x) (hx' : z.Width x') (hy : z.Width y) (hy' : z.Width y')
    (h : x =ₐ[z.G.v] x') (k : y =ₐ[z.G.v] y') (A) :
    z.MM s x y A = z.MM s x' y' A :=
  le_antisymm (z.MM_width_le hs hx hx' hy hy' (by (set_option backward.isDefEq.respectTransparency false in
                                                   let q2 := z.toSettings
                                                   let q3 := Scale.v q2.G
                                                   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                   let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                   let q7 := Tropic.Step.two q6
                                                   let q8 := max (x - x') 0
                                                   let q11 := Tropic.Step.one q6
                                                   let q13 := q2.bar
                                                   have q14 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) q13 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                   have q15 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q13 q11 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q14)
                                                   have q17 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => Tropic.Op.sub q6 q8 (Tropic.Step.zero q6)) (Tropic.fork q6 1 (fun h =>
                                                                                         Tropic.Step.zero q6) fun h => q8)) (Tropic.fork q6 3 (fun h => Tropic.Op.sub q6 q8 (x - x')) (Tropic.fork q6 4 (fun h => x - x') fun h => q11)) }) 4
                                                     (x - x') 7 rfl rfl
                                                   have q18 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => Tropic.Op.sub q6 q8 (Tropic.Step.zero q6)) (Tropic.fork q6 1 (fun h =>
                                                                                         Tropic.Step.zero q6) fun h => q8)) (Tropic.fork q6 3 (fun h => Tropic.Op.sub q6 q8 (x - x')) (Tropic.fork q6 4 (fun h => x - x') fun h =>
                                                     q11)) }) 5 q11 7 rfl rfl
                                                   have q19 := @Iff.mp _ (¬Tropic.Cmp q6 q3 q11 (x - x')) (@Iff.refl _) h
                                                   have q21 := Tropic.checked q6 ({ base := 7, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => Tropic.Op.sub q6 q8 (Tropic.Step.zero q6)) (Tropic.fork q6 1 (fun h => Tropic.Step.zero q6)
                                                                                      fun h => q8)) (Tropic.fork q6 3 (fun h => Tropic.Op.sub q6 q8 (x - x')) (Tropic.fork q6 4 (fun h => x - x') fun h => q11)) }) (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2))
                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
                                                   have q24 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => Tropic.Op.sub q6 q8 (Tropic.Step.zero q6)) (Tropic.fork q6 1 (fun h =>
                                                                                         Tropic.Step.zero q6) fun h => q8)) (Tropic.fork q6 3 (fun h => Tropic.Op.sub q6 q8 (x - x')) (Tropic.fork q6 4 (fun h => x - x') fun h => q11)) }) 3
                                                     (Tropic.Op.sub q6 q8 (x - x')) 7 rfl rfl
                                                   have q31 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => Tropic.Op.sub q6 q8 (Tropic.Step.zero q6)) (Tropic.fork q6 1 (fun h =>
                                                                                         Tropic.Step.zero q6) fun h => q8)) (Tropic.fork q6 3 (fun h => Tropic.Op.sub q6 q8 (x - x')) (Tropic.fork q6 4 (fun h => x - x') fun h => q11)) }) 0
                                                     (Tropic.Op.sub q6 q8 (Tropic.Step.zero q6)) 7 rfl rfl
                                                   have q32 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => Tropic.Op.sub q6 q8 (Tropic.Step.zero q6)) (Tropic.fork q6 1 (fun h =>
                                                                                         Tropic.Step.zero q6) fun h => q8)) (Tropic.fork q6 3 (fun h => Tropic.Op.sub q6 q8 (x - x')) (Tropic.fork q6 4 (fun h => x - x') fun h => q11)) }) 1
                                                     (Tropic.Step.zero q6) 7 rfl rfl
                                                   have q33 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q6)
                                                   have q35 := Tropic.Lin.ofZero _ _ false q8 _ (@Tropic.Lin.radd q6 _ _ _ q31 _ _ q32 q8 _ (@Tropic.spot_intro q6 _ 2 q8 7 rfl rfl) (@Tropic.Op.subRow q6 q8 _))
                                                   have q37 := fun (q1 : ¬AlmostLE q3 x x') => have q12 := (fun (q10 : ¬Tropic.Cmp q6 q3 q11 q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q10) :); have q16 := (Tropic.Step.cmp_link _ _ _ _
                                                     (Classical.byContradiction q12) q15 :); have q23 := (fun (q9 : Tropic.Cmp q6 q7 q8 (x - x')) => have q20 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 _ q3 q3 q11 _ q18 q8 _
                                                     (@Tropic.spot_intro q6 _ 2 q8 7 rfl rfl) (Classical.byContradiction q12) q15 (@Tropic.Mag.rootMark q6 q3)) _ (@Tropic.Mag.weak q6 _ q3 q7 q8 _
                                                     (@Tropic.spot_intro q6 _ 2 q8 7 rfl rfl) _ _ q17 q9 q16 (@Tropic.Mag.twoMark q6 q3)) :); have q22 := (Tropic.Mag.forceOut _ _ _ _ _ _ q17 _ _ q18 q19
                                                     (Tropic.Step.cmp_link _ _ _ _ q9 q16) _ q20 q21 :); (Tropic.Mag.finish _ _ q22 :) :); have q28 := (fun (q4 : ¬Tropic.Cmp q6 q7 q8 (Tropic.Op.sub q6 q8 (x - x'))) =>
                                                     have q25 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 4))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q17 q23) (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 7 3))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q24 q4) :); have q26 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 _ _ q8 _ (@Tropic.Lin.radd q6 _ _ _
                                                     (@Tropic.spot_intro q6 _ 3 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 4 _ 7 rfl rfl) q8 _ (@Tropic.spot_intro q6 _ 2 q8 7 rfl rfl) (@Tropic.Op.subRow q6 q8 _))) _ q25 :);
                                                     (Tropic.Lin.finish q6 ({ base := 7, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => Tropic.Op.sub q6 q8 (Tropic.Step.zero q6)) (Tropic.fork q6 1 (fun h => Tropic.Step.zero q6)
                                                                                fun h => q8)) (Tropic.fork q6 3 (fun h => Tropic.Op.sub q6 q8 (x - x')) (Tropic.fork q6 4 (fun h => x - x') fun h => q11)) }) false q8 true (Tropic.Pack.spot
                                                     (Nat.pow 7 2)) (@Tropic.spot_intro q6 _ 2 q8 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 4)))
                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q26 0
                                                     (@Tropic.checked q6 _ _ 7 rfl rfl) q16 :) :); have q29 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q28) q16 :); have q30 := (Tropic.Op.maxComp q6 (x - x')
                                                     (Tropic.Step.zero q6) q29 :); have q34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Lin.ofGood _ _ false q8 true _ _ q32 q33) (Tropic.Pack.swap
                                                     (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Lin.ofGood _ _ false q8 true _ _ q31 q30) :);
                                                     (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q35 _ q34) 0 (@Tropic.checked q6 _ _ 7 rfl rfl) q16 :)
                                                   exact Classical.byContradiction q37)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                              let q2 := z.toSettings
                                                                                              let q3 := Scale.v q2.G
                                                                                              have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                              let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                                              let q7 := Tropic.Step.two q6
                                                                                              let q8 := max (y - y') 0
                                                                                              let q11 := Tropic.Step.one q6
                                                                                              let q13 := q2.bar
                                                                                              have q14 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) q13 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                                                              have q15 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q13 q11 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q14)
                                                                                              have q17 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => Tropic.Op.sub q6 q8 (Tropic.Step.zero q6))
                                                                                                                                    (Tropic.fork q6 1 (fun h => Tropic.Step.zero q6) fun h => q8)) (Tropic.fork q6 3 (fun h =>
                                                                                                Tropic.Op.sub q6 q8 (y - y')) (Tropic.fork q6 4 (fun h => y - y') fun h => q11)) }) 4 (y - y') 7 rfl rfl
                                                                                              have q18 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => Tropic.Op.sub q6 q8 (Tropic.Step.zero q6))
                                                                                                                                    (Tropic.fork q6 1 (fun h => Tropic.Step.zero q6) fun h => q8)) (Tropic.fork q6 3 (fun h =>
                                                                                                Tropic.Op.sub q6 q8 (y - y')) (Tropic.fork q6 4 (fun h => y - y') fun h => q11)) }) 5 q11 7 rfl rfl
                                                                                              have q19 := @Iff.mp _ (¬Tropic.Cmp q6 q3 q11 (y - y')) (@Iff.refl _) k
                                                                                              have q21 := Tropic.checked q6 ({ base := 7, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => Tropic.Op.sub q6 q8 (Tropic.Step.zero q6))
                                                                                                                                 (Tropic.fork q6 1 (fun h => Tropic.Step.zero q6) fun h => q8)) (Tropic.fork q6 3 (fun h => Tropic.Op.sub q6 q8
                                                                                                (y - y')) (Tropic.fork q6 4 (fun h => y - y') fun h => q11)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 5))
                                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap
                                                                                                (Tropic.Pack.spot (Nat.pow 7 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                (Nat.pow 7 2)))))) 7 rfl rfl
                                                                                              have q24 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => Tropic.Op.sub q6 q8 (Tropic.Step.zero q6))
                                                                                                                                    (Tropic.fork q6 1 (fun h => Tropic.Step.zero q6) fun h => q8)) (Tropic.fork q6 3 (fun h =>
                                                                                                Tropic.Op.sub q6 q8 (y - y')) (Tropic.fork q6 4 (fun h => y - y') fun h => q11)) }) 3 (Tropic.Op.sub q6 q8 (y - y')) 7 rfl rfl
                                                                                              have q31 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => Tropic.Op.sub q6 q8 (Tropic.Step.zero q6))
                                                                                                                                    (Tropic.fork q6 1 (fun h => Tropic.Step.zero q6) fun h => q8)) (Tropic.fork q6 3 (fun h =>
                                                                                                Tropic.Op.sub q6 q8 (y - y')) (Tropic.fork q6 4 (fun h => y - y') fun h => q11)) }) 0 (Tropic.Op.sub q6 q8 (Tropic.Step.zero q6)) 7 rfl rfl
                                                                                              have q32 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => Tropic.Op.sub q6 q8 (Tropic.Step.zero q6))
                                                                                                                                    (Tropic.fork q6 1 (fun h => Tropic.Step.zero q6) fun h => q8)) (Tropic.fork q6 3 (fun h =>
                                                                                                Tropic.Op.sub q6 q8 (y - y')) (Tropic.fork q6 4 (fun h => y - y') fun h => q11)) }) 1 (Tropic.Step.zero q6) 7 rfl rfl
                                                                                              have q33 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q6)
                                                                                              have q35 := Tropic.Lin.ofZero _ _ false q8 _ (@Tropic.Lin.radd q6 _ _ _ q31 _ _ q32 q8 _ (@Tropic.spot_intro q6 _ 2 q8 7 rfl rfl)
                                                                                                (@Tropic.Op.subRow q6 q8 _))
                                                                                              have q37 := fun (q1 : ¬AlmostLE q3 y y') => have q12 := (fun (q10 : ¬Tropic.Cmp q6 q3 q11 q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q10) :);
                                                                                                have q16 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q12) q15 :); have q23 := (fun (q9 : Tropic.Cmp q6 q7 q8 (y - y')) =>
                                                                                                have q20 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 _ q3 q3 q11 _ q18 q8 _ (@Tropic.spot_intro q6 _ 2 q8 7 rfl rfl)
                                                                                                (Classical.byContradiction q12) q15 (@Tropic.Mag.rootMark q6 q3)) _ (@Tropic.Mag.weak q6 _ q3 q7 q8 _
                                                                                                (@Tropic.spot_intro q6 _ 2 q8 7 rfl rfl) _ _ q17 q9 q16 (@Tropic.Mag.twoMark q6 q3)) :);
                                                                                                have q22 := (Tropic.Mag.forceOut _ _ _ _ _ _ q17 _ _ q18 q19 (Tropic.Step.cmp_link _ _ _ _ q9 q16) _ q20 q21 :);
                                                                                                (Tropic.Mag.finish _ _ q22 :) :); have q28 := (fun (q4 : ¬Tropic.Cmp q6 q7 q8 (Tropic.Op.sub q6 q8 (y - y'))) =>
                                                                                                have q25 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 4))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q17 q23)
                                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q24 q4) :); have q26 := (Tropic.Lin.plus _ _ _ _ _
                                                                                                (@Tropic.Lin.ofZero q6 _ _ q8 _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 3 _ 7 rfl rfl) _ _
                                                                                                (@Tropic.spot_intro q6 _ 4 _ 7 rfl rfl) q8 _ (@Tropic.spot_intro q6 _ 2 q8 7 rfl rfl) (@Tropic.Op.subRow q6 q8 _))) _ q25 :);
                                                                                                (Tropic.Lin.finish q6 ({ base := 7, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => Tropic.Op.sub q6 q8 (Tropic.Step.zero q6))
                                                                                                                           (Tropic.fork q6 1 (fun h => Tropic.Step.zero q6) fun h => q8)) (Tropic.fork q6 3 (fun h => Tropic.Op.sub q6 q8
                                                                                                (y - y')) (Tropic.fork q6 4 (fun h => y - y') fun h => q11)) }) false q8 true (Tropic.Pack.spot (Nat.pow 7 2))
                                                                                                (@Tropic.spot_intro q6 _ 2 q8 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3))
                                                                                                (Tropic.Pack.spot (Nat.pow 7 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                (Nat.pow 7 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q26 0 (@Tropic.checked q6 _ _ 7 rfl rfl) q16 :) :);
                                                                                                have q29 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q28) q16 :); have q30 := (Tropic.Op.maxComp q6 (y - y')
                                                                                                (Tropic.Step.zero q6) q29 :); have q34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))
                                                                                                (Tropic.Lin.ofGood _ _ false q8 true _ _ q32 q33) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))
                                                                                                (Tropic.Lin.ofGood _ _ false q8 true _ _ q31 q30) :);
                                                                                                (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q35 _ q34) 0
                                                                                                   (@Tropic.checked q6 _ _ 7 rfl rfl) q16 :)
                                                                                              exact Classical.byContradiction q37)) A)
    (z.MM_width_le hs hx' hx hy' hy (by (set_option backward.isDefEq.respectTransparency false in
                                         let q2 := z.toSettings
                                         let q3 := Scale.v q2.G
                                         have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                         let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                         let q7 := Tropic.Step.two q6
                                         let q8 := max (x' - x) 0
                                         let q9 := Tropic.Step.one q6
                                         let q10 := Tropic.Op.sub q6 q8 (x' - x)
                                         let q11 : (Tropic.Basis q6) := { base := 13, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => x - x') fun h => q9) (Tropic.fork q6 2 (fun h => q8) fun h => x' - x))
                                                                            (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => x) fun h => x') (Tropic.fork q6 6 (fun h => q10) (Tropic.fork q6 7 (fun h => Tropic.Op.sub q6 q8
                                           (Tropic.Step.zero q6)) fun h => Tropic.Step.zero q6))) }
                                         have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q11 6 q10 13 rfl rfl) _ _ (Tropic.spot_intro q6 q11 3 (x' - x) 13 rfl rfl) _ _ (Tropic.spot_intro q6 q11 2 q8 13 rfl rfl)
                                           (Tropic.Op.subRow q6 q8 (x' - x))
                                         have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q11 0 (x - x') 13 rfl rfl) _ _ (Tropic.spot_intro q6 q11 5 x' 13 rfl rfl) _ _ (Tropic.spot_intro q6 q11 4 x 13 rfl rfl)
                                           (Tropic.Op.subRow q6 x x')
                                         have q14 := Tropic.Lin.rzPlus _ _ _ q12 _ (Tropic.Lin.rzNeg _ _ _ q13)
                                         have q15 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 _ _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 3 _ 13 rfl rfl) x _ (@Tropic.spot_intro q6 _ 4 x 13 rfl rfl) x' _
                                           (@Tropic.spot_intro q6 _ 5 x' 13 rfl rfl) (@Tropic.Op.subRow q6 x' x))) _ q14
                                         let q19 := q2.bar
                                         have q20 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) q19 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                         have q21 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q19 q9 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q20)
                                         have q24 := Tropic.spot_intro q6 q11 8 (Tropic.Step.zero q6) 13 rfl rfl
                                         have q40 := @Iff.mp _ (¬Tropic.Cmp q6 q3 q9 (x - x')) (@Iff.refl _) h
                                         have q43 := Tropic.checked q6 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 13 2)))))) 13 rfl rfl
                                         have q45 := fun (q1 : ¬AlmostLE q3 x' x) => have q18 := (fun (q17 : ¬Tropic.Cmp q6 q3 q9 q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q17) :); have q22 := (Tropic.Step.cmp_link _ _ _ _
                                           (Classical.byContradiction q18) q21 :); have q30 := (fun (q23 : ¬Tropic.Good q6 false false q10) => have q25 := (Tropic.Op.maxComp q6 (x' - x) (Tropic.Step.zero q6) q23 :);
                                           have q26 := (Tropic.Lin.ofGood _ _ false q8 true _ _ (@Tropic.spot_intro q6 q11 7 _ 13 rfl rfl) q25 :); have q27 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8)))
                                           (Tropic.Lin.ofGood _ _ false q8 true _ _ q24 rfl) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))) q26 :); have q28 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q11 _ q8 _
                                           (@Tropic.Lin.radd q6 q11 _ _ (@Tropic.spot_intro q6 q11 7 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q6 q11 8 _ 13 rfl rfl) q8 _ (Tropic.spot_intro q6 q11 2 q8 13 rfl rfl)
                                           (@Tropic.Op.subRow q6 q8 _))) _ q27 :); (Tropic.Lin.finish q6 q11 false q8 true (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q6 q11 2 q8 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.Pack.spot (Nat.pow 13 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 13 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))))) q28 0 (@Tropic.checked q6 q11 _ 13 rfl rfl) q22 :) :); have q32 := (fun (q16 : Tropic.Cmp q6 q7 q8 q10) =>
                                           Tropic.Step.cmp_link _ _ _ _ q16 q22 (Classical.byContradiction q30) :); have q33 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q11 6 q10 13 rfl rfl) q32 :); have q38 := (fun
                                           (q4 : ¬Tropic.Cmp q6 q7 q8 (x - x')) => have q34 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q11 0 (x - x') 13 rfl rfl) q4 :); have q35 := (Tropic.Lin.plus _ _ _ _
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) q33 (Tropic.Pack.spot (Nat.pow 13 0)) q34 :); have q36 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q8 _ q15) _ q35 :);
                                           (Tropic.Lin.finish q6 q11 false q8 true (Tropic.Pack.spot (Nat.pow 13 2)) (@Tropic.spot_intro q6 _ 2 q8 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                           (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.spot
                                           (Nat.pow 13 0)))) q36 0 (@Tropic.checked q6 q11 _ 13 rfl rfl) q22 :) :); have q39 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) q22 :); have q41 := (Tropic.Mag.weak _ _ _ _ _ _
                                           (Tropic.spot_intro q6 q11 1 q9 13 rfl rfl) _ _ (Tropic.spot_intro q6 q11 2 q8 13 rfl rfl) (Classical.byContradiction q18) q21 (Tropic.Mag.rootMark q6 q3) :);
                                           have q42 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q11 2 q8 13 rfl rfl) _ _ (Tropic.spot_intro q6 q11 0 (x - x') 13 rfl rfl) (Classical.byContradiction q38) q22
                                           (Tropic.Mag.twoMark q6 q3) :); have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q11 0 (x - x') 13 rfl rfl) _ _ (Tropic.spot_intro q6 q11 1 q9 13 rfl rfl) q40 q39 _
                                           (Tropic.Mag.plus _ _ _ _ q41 _ q42) q43 :); (Tropic.Mag.finish _ _ q44 :)
                                         exact Classical.byContradiction q45)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                    let q2 := z.toSettings
                                                                                    let q3 := Scale.v q2.G
                                                                                    have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                    let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                                    let q7 := Tropic.Step.two q6
                                                                                    let q8 := max (y' - y) 0
                                                                                    let q9 := Tropic.Step.one q6
                                                                                    let q10 := Tropic.Op.sub q6 q8 (y' - y)
                                                                                    let q11 : (Tropic.Basis q6) := { base := 13, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => y - y') fun h => q9) (Tropic.fork q6 2
                                                                                                                       (fun h => q8) fun h => y' - y)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => y) fun h => y') (Tropic.fork q6 6 (fun h =>
                                                                                      q10) (Tropic.fork q6 7 (fun h => Tropic.Op.sub q6 q8 (Tropic.Step.zero q6)) fun h => Tropic.Step.zero q6))) }
                                                                                    have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q11 6 q10 13 rfl rfl) _ _ (Tropic.spot_intro q6 q11 3 (y' - y) 13 rfl rfl) _ _
                                                                                      (Tropic.spot_intro q6 q11 2 q8 13 rfl rfl) (Tropic.Op.subRow q6 q8 (y' - y))
                                                                                    have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q11 0 (y - y') 13 rfl rfl) _ _ (Tropic.spot_intro q6 q11 5 y' 13 rfl rfl) _ _
                                                                                      (Tropic.spot_intro q6 q11 4 y 13 rfl rfl) (Tropic.Op.subRow q6 y y')
                                                                                    have q14 := Tropic.Lin.rzPlus _ _ _ q12 _ (Tropic.Lin.rzNeg _ _ _ q13)
                                                                                    have q15 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 _ _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 3 _ 13 rfl rfl) y _
                                                                                      (@Tropic.spot_intro q6 _ 4 y 13 rfl rfl) y' _ (@Tropic.spot_intro q6 _ 5 y' 13 rfl rfl) (@Tropic.Op.subRow q6 y' y))) _ q14
                                                                                    let q19 := q2.bar
                                                                                    have q20 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) q19 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                                                    have q21 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q19 q9 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q20)
                                                                                    have q24 := Tropic.spot_intro q6 q11 8 (Tropic.Step.zero q6) 13 rfl rfl
                                                                                    have q40 := @Iff.mp _ (¬Tropic.Cmp q6 q3 q9 (y - y')) (@Iff.refl _) k
                                                                                    have q43 := Tropic.checked q6 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                      (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))
                                                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))) 13 rfl rfl
                                                                                    have q45 := fun (q1 : ¬AlmostLE q3 y' y) => have q18 := (fun (q17 : ¬Tropic.Cmp q6 q3 q9 q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q17) :);
                                                                                      have q22 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q18) q21 :); have q30 := (fun (q23 : ¬Tropic.Good q6 false false q10) =>
                                                                                      have q25 := (Tropic.Op.maxComp q6 (y' - y) (Tropic.Step.zero q6) q23 :); have q26 := (Tropic.Lin.ofGood _ _ false q8 true _ _
                                                                                      (@Tropic.spot_intro q6 q11 7 _ 13 rfl rfl) q25 :); have q27 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8)))
                                                                                      (Tropic.Lin.ofGood _ _ false q8 true _ _ q24 rfl) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))) q26 :); have q28 := (Tropic.Lin.plus _ _ _ _ _
                                                                                      (@Tropic.Lin.ofZero q6 q11 _ q8 _ (@Tropic.Lin.radd q6 q11 _ _ (@Tropic.spot_intro q6 q11 7 _ 13 rfl rfl) _ _
                                                                                      (@Tropic.spot_intro q6 q11 8 _ 13 rfl rfl) q8 _ (Tropic.spot_intro q6 q11 2 q8 13 rfl rfl) (@Tropic.Op.subRow q6 q8 _))) _ q27 :);
                                                                                      (Tropic.Lin.finish q6 q11 false q8 true (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q6 q11 2 q8 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.Pack.spot (Nat.pow 13 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))
                                                                                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))))) q28 0
                                                                                      (@Tropic.checked q6 q11 _ 13 rfl rfl) q22 :) :); have q32 := (fun (q16 : Tropic.Cmp q6 q7 q8 q10) => Tropic.Step.cmp_link _ _ _ _ q16 q22
                                                                                      (Classical.byContradiction q30) :); have q33 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q11 6 q10 13 rfl rfl) q32 :);
                                                                                      have q38 := (fun (q4 : ¬Tropic.Cmp q6 q7 q8 (y - y')) => have q34 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q11 0
                                                                                      (y - y') 13 rfl rfl) q4 :); have q35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) q33 (Tropic.Pack.spot
                                                                                      (Nat.pow 13 0)) q34 :); have q36 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q8 _ q15) _ q35 :); (Tropic.Lin.finish q6 q11 false q8 true
                                                                                      (Tropic.Pack.spot (Nat.pow 13 2)) (@Tropic.spot_intro q6 _ 2 q8 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))))
                                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap
                                                                                      (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot
                                                                                      (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6)))
                                                                                      (Tropic.Pack.spot (Nat.pow 13 0)))) q36 0 (@Tropic.checked q6 q11 _ 13 rfl rfl) q22 :) :); have q39 := (Tropic.Step.cmp_link _ _ _ _
                                                                                      (Classical.byContradiction q38) q22 :); have q41 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q11 1 q9 13 rfl rfl) _ _
                                                                                      (Tropic.spot_intro q6 q11 2 q8 13 rfl rfl) (Classical.byContradiction q18) q21 (Tropic.Mag.rootMark q6 q3) :); have q42 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                      (Tropic.spot_intro q6 q11 2 q8 13 rfl rfl) _ _ (Tropic.spot_intro q6 q11 0 (y - y') 13 rfl rfl) (Classical.byContradiction q38) q22
                                                                                      (Tropic.Mag.twoMark q6 q3) :); have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q11 0 (y - y') 13 rfl rfl) _ _
                                                                                      (Tropic.spot_intro q6 q11 1 q9 13 rfl rfl) q40 q39 _ (Tropic.Mag.plus _ _ _ _ q41 _ q42) q43 :); (Tropic.Mag.finish _ _ q44 :)
                                                                                    exact Classical.byContradiction q45)) A)

theorem MM_slot {s t x y A} (hs : z.Live s) (ht : t ≤ s)
    (hx : z.Width x) (hy : z.Width y)
    (h : s.mu =ₐ[z.G.v] t.mu) (c : z.CheapB A) :
    z.MM s x y A = z.MM t x y A := by
  have lt := hs.mono ht
  have i : (z.res s t).Injective := by
    refine ((z.res_surj hs ht).bijective ?_).1
    rw [z.dim_X_mass hs,z.dim_X_mass lt, show z.G.res s.mu = z.G.res t.mu by (set_option backward.isDefEq.respectTransparency false in
                                                                              let q2 := z.toParams
                                                                              let q3 := q2.toSettings
                                                                              let q4 := q3.G
                                                                              let q5 := Scale.res q4 (Slot.mu s)
                                                                              let q6 := Scale.res q4 (Slot.mu t)
                                                                              have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                              let q9 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                                                                              let q10 := Scale.v q4
                                                                              let q11 := Tropic.Step.one q9
                                                                              let q12 := Scale.v q3.u
                                                                              let q13 := q3.bar
                                                                              have q14 := @Iff.mp _ (¬Tropic.Cmp q9 q12 q13 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                                              let q15 := Scale.v q3.r
                                                                              have q16 := Tropic.Step.cmp_link q9 q15 q13 q11 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q14)
                                                                              let q18 := Tropic.Step.zero q9
                                                                              have q20 := fun (q17 : Tropic.Good q9 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q9 true true (Slot.t s)) (Tropic.Op.ltNot q9 q18 (Slot.t s))
                                                                                (Slot.t_pos s) (Tropic.Step.of_zero q9 (Slot.t s) true q17)
                                                                              let q22 := HB.ell (Slot.I s)
                                                                              have q24 := fun (q21 : Tropic.Good q9 false false q22) => @Iff.mp (0 < q22) (¬Tropic.Good q9 true true q22) (Tropic.Op.ltNot q9 q18 q22) (HB.ell_pos (Slot.I s))
                                                                                (Tropic.Step.of_zero q9 q22 true q21)
                                                                              have q25 := Tropic.Step.prod_nz q9 (Slot.t s) q22 (Slot.t s * Slot.ell s) rfl q20 q24
                                                                              let q26 := Scale.R.val q5
                                                                              let q27 := Slot.mu s - q26
                                                                              let q28 := Slot.t t * Slot.ell t
                                                                              let q29 := Params.slotCap q2
                                                                              let q30 := Params.floorWide q2
                                                                              let q31 := Scale.v (Params.d q2)
                                                                              let q32 := Scale.v q3.h
                                                                              have q33 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                              let q34 := Scale.R.val q6
                                                                              let q35 := Slot.mu t - q34
                                                                              let q36 := Tropic.Op.sub q9 q26 q34
                                                                              let q37 : (Tropic.Basis q9) := { base := 23, env := Tropic.fork q9 13 (Tropic.fork q9 6 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q27) (Tropic.fork q9 1
                                                                                                                 (fun h => q11) fun h => q28)) (Tropic.fork q9 4 (Tropic.fork q9 3 (fun h => Tropic.Op.sub q9 (Slot.t s) q29) fun h => q29)
                                                                                                                 (Tropic.fork q9 5 (fun h => Slot.t s) fun h => Slot.t s * Slot.ell s))) (Tropic.fork q9 9 (Tropic.fork q9 7 (fun h => q22)
                                                                                                                 (Tropic.fork q9 8 (fun h => Tropic.Step.cost q9 q29) fun h => Scale.v (Scale.of 2 Scale.instBot._proof_1))) (Tropic.fork q9 11
                                                                                                                 (Tropic.fork q9 10 (fun h => q30) fun h => Tropic.Step.cost q9 q30) (Tropic.fork q9 12 (fun h => q31) fun h =>
                                                                                                                 Tropic.Step.cost q9 q31)))) (Tropic.fork q9 20 (Tropic.fork q9 16 (Tropic.fork q9 14 (fun h => q13) (Tropic.fork q9 15
                                                                                (fun h => q32) fun h => Tropic.Step.cost q9 q32)) (Tropic.fork q9 18 (Tropic.fork q9 17 (fun h => q10) fun h => Tropic.Step.cost q9 q10) (Tropic.fork q9 19
                                                                                (fun h => 2) fun h => Tropic.Op.sub q9 q11 q22))) (Tropic.fork q9 24 (Tropic.fork q9 22 (Tropic.fork q9 21 (fun h => Tropic.Op.sub q9 (Scale.v ⊥) 2) fun h =>
                                                                                Scale.v ⊥) (Tropic.fork q9 23 (fun h => Tropic.Op.sub q9 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))) fun h => Slot.mu s - Slot.mu t))
                                                                                (Tropic.fork q9 26 (Tropic.fork q9 25 (fun h => q26) fun h => q35) (Tropic.fork q9 27 (fun h => q36) fun h => q34)))) }
                                                                              have q38 := Tropic.spot_intro q9 q37 6 (Slot.t s * Slot.ell s) 23 rfl rfl
                                                                              have q39 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q9 q37 5 (Slot.t s) 23 rfl rfl) _ _ (Tropic.spot_intro q9 q37 7 q22 23 rfl rfl) _ _ q38 (@Eq.refl (Hy ℝ)
                                                                                (Slot.t s * Slot.ell s)) q25
                                                                              have q40 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9
                                                                                (Tropic.Mag.join q9 q10 q29) q30) q31) q15) q32) _ q39
                                                                              have q41 := Tropic.Mag.rootMark q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9
                                                                                (Tropic.Mag.join q9 q10 q29) q30) q31) q15) q32)
                                                                              have q42 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q41)
                                                                              have q43 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q42)
                                                                              have q44 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q37 8 _ 23 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q43)
                                                                              have q45 := @Iff.mp _ (¬Tropic.Cmp q9 q12 q29 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                                              let q46 := Tropic.Step.two q9
                                                                              have q47 := Tropic.spot_intro q9 q37 8 (Tropic.Step.cost q9 q29) 23 rfl rfl
                                                                              have q48 := Tropic.Mag.twoMark q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 q10 q29) q30) q31) q15) q32)
                                                                              have q49 := Tropic.Mag.weak _ _ _ q46 _ _ (Tropic.spot_intro q9 q37 4 q29 23 rfl rfl) _ _ q47 (Tropic.Step.cost_lb q9 q29) (Tropic.Step.cmp_z _ _ _ _ q45) q48
                                                                              have q50 := Tropic.Mag.plus _ _ _ _ q40 _ (Tropic.Mag.plus _ _ _ _ q44 _ q49)
                                                                              have q51 := Tropic.spot_intro q9 q37 9 (Scale.v (Scale.of 2 Scale.instBot._proof_1)) 23 rfl rfl
                                                                              have q53 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q9 q37 19 2 23 rfl rfl) _ _ (Tropic.spot_intro q9 q37 1 q11 23 rfl rfl) _ _ (Tropic.Op.castRow q9 2)
                                                                              have q54 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q9 q37 _ (@Tropic.Lin.radd q9 q37 _ _ (@Tropic.spot_intro q9 q37 20 _ 23 rfl rfl) q22 _
                                                                                (Tropic.spot_intro q9 q37 7 q22 23 rfl rfl) q11 _ (Tropic.spot_intro q9 q37 1 q11 23 rfl rfl) (@Tropic.Op.subRow q9 q11 q22))) 2
                                                                              have q55 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q37 _ (@Tropic.Lin.radd q9 q37 _ _ (@Tropic.spot_intro q9 q37 21 _ 23 rfl rfl) _ _
                                                                                (Tropic.spot_intro q9 q37 19 2 23 rfl rfl) _ _ (@Tropic.spot_intro q9 q37 22 _ 23 rfl rfl) (@Tropic.Op.subRow q9 _ _))) _ (@Tropic.Lin.radd q9 q37 _ _
                                                                                (@Tropic.spot_intro q9 q37 23 _ 23 rfl rfl) _ _ q51 _ _ (@Tropic.spot_intro q9 q37 22 _ 23 rfl rfl) (@Tropic.Op.subRow q9 _ _))
                                                                              have q56 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q53 _ q54) _ q55
                                                                              have q59 := fun (q57 : ¬Tropic.Good q9 true false (Tropic.Op.sub q9 q11 q22)) => @Iff.mp (q22 < 1) _ (Tropic.Op.ltNot q9 q22 q11) (Slot.ell_lt s) (@Iff.mpr _ _
                                                                                (@Tropic.Op.leSub q9 q11 q22) (@Tropic.Step.sign_cover q9 _ q57))
                                                                              have q60 := Tropic.Lin.ofGood _ _ _ q22 _ _ _ (@Tropic.spot_intro q9 q37 20 _ 23 rfl rfl) (Classical.byContradiction q59)
                                                                              have q61 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 20)) q60 2
                                                                              have q62 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q22 _ q56) _ q61
                                                                              have q63 := Tropic.spot_intro q9 q37 21 (Tropic.Op.sub q9 (Scale.v ⊥) 2) 23 rfl rfl
                                                                              have q64 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q9 _ _) Scale.v_bot)
                                                                              have q65 := Tropic.spot_intro q9 q37 23 (Tropic.Op.sub q9 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))) 23 rfl rfl
                                                                              have q66 := Tropic.Op.eqSub q9 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))
                                                                              have q67 := @Iff.mp _ (Tropic.Good q9 false false (Tropic.Op.sub q9 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1)))) q66 rfl
                                                                              have q68 := Tropic.Lin.ofGood _ _ _ q22 _ _ _ q65 (Tropic.Step.of_zero _ _ true q67)
                                                                              have q72 := fun (q52 : ¬Tropic.Promo q9 true q22 (Scale.v (Scale.of 2 Scale.instBot._proof_1))) => have q69 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                                (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q51 q52) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 23))) q68 :);
                                                                                have q70 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 21)) (Tropic.Lin.ofGood _ _ _ q22 _ _ _ q63 q64) _ q69 :);
                                                                                (Tropic.Lin.finish q9 q37 true q22 true (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.spot_intro q9 q37 7 q22 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 19)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                   (Tropic.Pack.spot (Nat.pow 23 1)) 2))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 20))
                                                                                   (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 21)) (Tropic.Pack.spot (Nat.pow 23 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 22)))))
                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 23)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                   (Nat.pow 23 22)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 20)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 21)) (Tropic.Pack.plus
                                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 23)))))) (Tropic.Lin.plus _ _ _ _ _ q62 _ q70) 1
                                                                                   (@Tropic.checked q9 q37 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q9 q18 q22) (HB.ell_pos (Slot.I s))) :)
                                                                              have q73 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q72)
                                                                              have q74 := Tropic.Mag.weak _ _ _ q46 _ _ q51 _ _ (Tropic.spot_intro q9 q37 1 q11 23 rfl rfl) (@And.left _ _ (@Scale.v_of _ Scale.instBot._proof_1))
                                                                                (Tropic.Step.cmp_link _ q46 _ _ q73 q24) q48
                                                                              have q77 := Tropic.spot_intro q9 q37 3 (Tropic.Op.sub q9 (Slot.t s) q29) 23 rfl rfl
                                                                              have q78 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 (Slot.t s) q29)) (Tropic.Op.leSub q9 (Slot.t s) q29) (@And.right _ _ (@And.right _ _ hs))
                                                                              have q82 := fun (q75 : ¬Tropic.Cmp q9 q46 (Slot.t s) q29) => have q76 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                                (Tropic.spot_intro q9 q37 4 q29 23 rfl rfl) q75 :); have q79 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) q76
                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ q77 q78) :); have q80 := (Tropic.Lin.plus _ _ _ _ _
                                                                                (@Tropic.Lin.ofZero q9 q37 _ _ _ (@Tropic.Lin.radd q9 q37 _ _ (@Tropic.spot_intro q9 q37 3 _ 23 rfl rfl) q29 _ (Tropic.spot_intro q9 q37 4 q29 23 rfl rfl) _ _
                                                                                (Tropic.spot_intro q9 q37 5 (Slot.t s) 23 rfl rfl) (@Tropic.Op.subRow q9 _ q29))) _ q79 :);
                                                                                (Tropic.Lin.finish q9 q37 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.spot_intro q9 q37 5 (Slot.t s) 23 rfl rfl) (Tropic.Pack.plus
                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                   (Nat.pow 23 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))))) q80 0
                                                                                   (@Tropic.checked q9 q37 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q9 q18 (Slot.t s)) (Slot.t_pos s)) :)
                                                                              have q83 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q37 5 (Slot.t s) 23 rfl rfl) _ _ (Tropic.spot_intro q9 q37 4 q29 23 rfl rfl)
                                                                                (Classical.byContradiction q82) q20 q48
                                                                              have q84 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q9 q37 _ q46 q22 _ (Tropic.spot_intro q9 q37 7 q22 23 rfl rfl) _ _ q51 q73 q24 q48) _ q83
                                                                              have q85 := Tropic.Mag.plus _ _ _ _ q50 _ (Tropic.Mag.plus _ _ _ _ q74 _ q84)
                                                                              have q87 := @Iff.mp _ (¬Tropic.Cmp q9 q29 q30 q11) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                                              have q88 := @Iff.mp _ (¬Tropic.Cmp q9 q12 q30 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                                              have q89 := Tropic.Mag.weak _ _ _ q46 _ _ (Tropic.spot_intro q9 q37 10 q30 23 rfl rfl) _ _ (@Tropic.spot_intro q9 q37 11 _ 23 rfl rfl)
                                                                                (Tropic.Step.cost_lb q9 q30) (Tropic.Step.cmp_z _ _ _ _ q88) q48
                                                                              have q90 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q9 q37 _ q30 _ (@Tropic.spot_intro q9 q37 11 _ 23 rfl rfl) (@Tropic.Mag.rightMark q9 _ _ q30
                                                                                (Tropic.Mag.leftMark _ _ _ _ q42))) _ q89
                                                                              have q91 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q37 _ _ (@Tropic.Mag.ofOne q9 q37 _ (Tropic.spot_intro q9 q37 1 q11 23 rfl rfl))) _ q90
                                                                              have q92 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q37 1 q11 23 rfl rfl) _ _ (Tropic.spot_intro q9 q37 10 q30 23 rfl rfl) q87 q16 _ q91
                                                                                (@Tropic.checked q9 q37 _ 23 rfl rfl)
                                                                              have q93 := @Iff.mp _ (¬Tropic.Cmp q9 q30 q31 q11) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                                              have q94 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q37 _ _ (@Tropic.Mag.ofOne q9 q37 _ (Tropic.spot_intro q9 q37 1 q11 23 rfl rfl))) _
                                                                                (@Tropic.Mag.plus q9 q37 _ _ (@Tropic.Mag.marked q9 q37 _ q31 _ (@Tropic.spot_intro q9 q37 13 _ 23 rfl rfl) (@Tropic.Mag.rightMark q9 _ _ q31 q42)) _
                                                                                (@Tropic.Mag.weak q9 q37 _ q46 q31 _ (Tropic.spot_intro q9 q37 12 q31 23 rfl rfl) _ _ (@Tropic.spot_intro q9 q37 13 _ 23 rfl rfl) (@Tropic.Step.cost_lb q9 q31)
                                                                                (@Tropic.Step.cmp_z q9 q30 q31 q11 q93) q48))
                                                                              have q95 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q37 1 q11 23 rfl rfl) _ _ (Tropic.spot_intro q9 q37 12 q31 23 rfl rfl) q93 q16 _ q94
                                                                                (@Tropic.checked q9 q37 _ 23 rfl rfl)
                                                                              have q97 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q37 1 q11 23 rfl rfl) _ _ (Tropic.spot_intro q9 q37 14 q13 23 rfl rfl) (@Iff.mp _ _
                                                                                (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))) q16 _ (@Tropic.Mag.weak q9 q37 _ q15 q13 _ (Tropic.spot_intro q9 q37 14 q13 23 rfl rfl) q11 _
                                                                                (Tropic.spot_intro q9 q37 1 q11 23 rfl rfl) (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q14) (@Tropic.Mag.rightMark q9 _ _ q15
                                                                                (Tropic.Mag.leftMark _ _ _ _ q41))) (@Tropic.checked q9 q37 _ 23 rfl rfl)
                                                                              have q98 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                                              have q99 := @Iff.mp _ (¬Tropic.Cmp q9 q15 q32 q11) (@Iff.refl _) (And.left (And.right q98))
                                                                              have q100 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q37 _ _ (@Tropic.Mag.ofOne q9 q37 _ (Tropic.spot_intro q9 q37 1 q11 23 rfl rfl))) _
                                                                                (@Tropic.Mag.plus q9 q37 _ _ (@Tropic.Mag.marked q9 q37 _ q32 _ (@Tropic.spot_intro q9 q37 16 _ 23 rfl rfl) (@Tropic.Mag.rightMark q9 _ _ q32 q41)) _
                                                                                (@Tropic.Mag.weak q9 q37 _ q46 q32 _ (Tropic.spot_intro q9 q37 15 q32 23 rfl rfl) _ _ (@Tropic.spot_intro q9 q37 16 _ 23 rfl rfl) (@Tropic.Step.cost_lb q9 q32)
                                                                                (@Tropic.Step.cmp_z q9 q15 q32 q11 q99) q48))
                                                                              have q101 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q37 1 q11 23 rfl rfl) _ _ (Tropic.spot_intro q9 q37 15 q32 23 rfl rfl) q99 q16 _ q100
                                                                                (@Tropic.checked q9 q37 _ 23 rfl rfl)
                                                                              have q103 := @Iff.mp _ (¬Tropic.Cmp q9 q32 q10 q11) (@Iff.refl _) (@And.right _ _ (And.right q98))
                                                                              have q104 := Tropic.Mag.weak _ _ _ q46 _ _ (Tropic.spot_intro q9 q37 17 q10 23 rfl rfl) _ _ (@Tropic.spot_intro q9 q37 18 _ 23 rfl rfl)
                                                                                (Tropic.Step.cost_lb q9 q10) (Tropic.Step.cmp_z _ _ _ _ q103) q48
                                                                              have q105 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q9 q37 _ q10 _ (@Tropic.spot_intro q9 q37 18 _ 23 rfl rfl)
                                                                                (@Tropic.Mag.leftMark q9 _ q10 q29 q43)) _ q104
                                                                              have q106 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q37 _ _ (@Tropic.Mag.ofOne q9 q37 _ (Tropic.spot_intro q9 q37 1 q11 23 rfl rfl))) _ q105
                                                                              have q107 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q37 1 q11 23 rfl rfl) _ _ (Tropic.spot_intro q9 q37 17 q10 23 rfl rfl) (@Iff.mp _ _
                                                                                (@Iff.refl _) (@And.right _ _ (And.right q98))) q16 _ q106 (@Tropic.checked q9 q37 _ 23 rfl rfl)
                                                                              have q109 := fun (q7 : ¬Tropic.Cmp q9 q10 (Slot.t s * Slot.ell s) q11) => have q86 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                (@Tropic.spot_intro q9 _ 1 q11 23 rfl rfl) _ _ (@Tropic.spot_intro q9 _ 6 _ 23 rfl rfl) q7 q16 _ q85 (@Tropic.checked q9 q37 _ 23 rfl rfl) :);
                                                                                have q96 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q86 q92) q95 :); have q102 := (Tropic.Mag.joinOut _ _ _ _
                                                                                (Tropic.Mag.joinOut _ _ _ _ q96 q97) q101 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q102 q107) :)
                                                                              have q110 := Tropic.Op.impApp _ _ (@Scale.res_approx q4 (Slot.mu s)) (Classical.byContradiction q109)
                                                                              have q111 := @Iff.mp _ (¬Tropic.Cmp q9 q10 q11 q27) (@Iff.refl _) q110
                                                                              have q113 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q37 0 q27 23 rfl rfl) _ _ (Tropic.spot_intro q9 q37 25 q26 23 rfl rfl) _ _ q38 (Tropic.Op.subRow q9
                                                                                (Slot.t s * Slot.ell s) q26)
                                                                              have q114 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q37 _ (@Tropic.Lin.radd q9 q37 _ _ (@Tropic.spot_intro q9 q37 24 _ 23 rfl rfl) q28 _
                                                                                (Tropic.spot_intro q9 q37 2 q28 23 rfl rfl) _ _ q38 (@Tropic.Op.subRow q9 _ q28))) _ q113
                                                                              have q119 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q37 27 q36 23 rfl rfl) _ _ (Tropic.spot_intro q9 q37 28 q34 23 rfl rfl) _ _
                                                                                (Tropic.spot_intro q9 q37 25 q26 23 rfl rfl) (Tropic.Op.subRow q9 q26 q34)
                                                                              have q120 := Tropic.Lin.rzPlus _ _ _ q119 _ (@Tropic.Lin.rzNeg q9 q37 _ (@Tropic.Lin.radd q9 q37 _ _ (@Tropic.spot_intro q9 q37 24 _ 23 rfl rfl) q28 _
                                                                                (Tropic.spot_intro q9 q37 2 q28 23 rfl rfl) _ _ q38 (@Tropic.Op.subRow q9 _ q28)))
                                                                              have q121 := Tropic.Lin.rzPlus _ _ _ q113 _ (@Tropic.Lin.rzNeg q9 q37 _ (@Tropic.Lin.radd q9 q37 q35 _ (Tropic.spot_intro q9 q37 26 q35 23 rfl rfl) q34 _
                                                                                (Tropic.spot_intro q9 q37 28 q34 23 rfl rfl) q28 _ (Tropic.spot_intro q9 q37 2 q28 23 rfl rfl) (@Tropic.Op.subRow q9 q28 q34)))
                                                                              have q122 := Tropic.Lin.ofZero _ _ false q36 _ (Tropic.Lin.rzPlus _ _ _ q120 _ q121)
                                                                              have q123 := Tropic.spot_intro q9 q37 24 (Slot.mu s - Slot.mu t) 23 rfl rfl
                                                                              have q155 := fun (q153 : Tropic.Good q9 false false (Slot.t t)) => @Iff.mp (0 < Slot.t t) (¬Tropic.Good q9 true true (Slot.t t)) (Tropic.Op.ltNot q9 q18
                                                                                (Slot.t t)) (Slot.t_pos t) (Tropic.Step.of_zero q9 (Slot.t t) true q153)
                                                                              let q157 := HB.ell (Slot.I t)
                                                                              have q159 := fun (q156 : Tropic.Good q9 false false q157) => @Iff.mp (0 < q157) (¬Tropic.Good q9 true true q157) (Tropic.Op.ltNot q9 q18 q157) (HB.ell_pos
                                                                                (Slot.I t)) (Tropic.Step.of_zero q9 q157 true q156)
                                                                              have q160 := Tropic.Step.prod_nz q9 (Slot.t t) q157 q28 rfl q155 q159
                                                                              have q177 := fun (q175 : ¬Tropic.Good q9 true false (Slot.t t)) => @Iff.mp (0 < Slot.t t) (¬Tropic.Good q9 true true (Slot.t t)) (Tropic.Op.ltNot q9 q18
                                                                                (Slot.t t)) (Slot.t_pos t) (Tropic.Step.sign_cover _ _ q175)
                                                                              have q180 := fun (q178 : ¬Tropic.Good q9 true false q157) => @Iff.mp (0 < q157) (¬Tropic.Good q9 true true q157) (Tropic.Op.ltNot q9 q18 q157) (HB.ell_pos
                                                                                (Slot.I t)) (Tropic.Step.sign_cover _ _ q178)
                                                                              have q181 := Tropic.Step.prod_sign q9 (Slot.t t) q157 q28 rfl false false (Classical.byContradiction q177) (Classical.byContradiction q180)
                                                                              have q183 := fun (q174 : Tropic.Good q9 true true q28) => Tropic.Step.prod_nz q9 (Slot.t t) q157 q28 rfl q155 q159 (Tropic.Step.sign_zero _ _ q181 q174)
                                                                              have q189 := Tropic.checked q9 q37 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))
                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))) 23 rfl rfl
                                                                              have q191 := fun (q1 : ¬q5 = q6) => have q127 := (fun (q125 : Tropic.Good q9 false false q36) => q1 (@Iff.mpr _ _ (@RTrop.eq q4 q5 q6) (@Iff.mpr _ _
                                                                                (@Tropic.Op.eqSub q9 q26 q34) q125)) :); have q130 := (fun (q129 : q26 = q34) => q1 (@Iff.mpr _ _ (@RTrop.eq q4 q5 q6) q129) :);
                                                                                have q131 := (Tropic.Op.impApp _ _ (@Scale.R.gap q4 q5 q6) (Iff.mpr (@Iff.refl _) q130) :); have q133 := (fun (q128 : ¬Tropic.Cmp q9 q10 q11 q36) => @Iff.mp _
                                                                                (¬¬Grow q10 1 (q26 - q34)) (@Iff.refl _) q131 (@Iff.mpr _ _ (@Iff.refl _) q128) :); have q134 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                (Tropic.spot_intro q9 q37 1 q11 23 rfl rfl) _ _ (Tropic.spot_intro q9 q37 27 q36 23 rfl rfl) (Classical.byContradiction q133) q16
                                                                                (Tropic.Mag.rootMark q9 q10) :); have q137 := (fun (q124 : Tropic.Cmp q9 q46 q36 (Slot.mu s - Slot.mu t)) => have q135 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                (Tropic.spot_intro q9 q37 27 q36 23 rfl rfl) _ _ q123 q124 q127 (Tropic.Mag.twoMark q9 q10) :); have q136 := (Tropic.Mag.forceOut _ _ _ _ _ _ q123 _ _
                                                                                (Tropic.spot_intro q9 q37 1 q11 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) h) (Tropic.Step.cmp_link _ _ _ _ q124 q127) _ (Tropic.Mag.plus _ _ _ _ q134 _ q135)
                                                                                (@Tropic.checked q9 q37 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q136 :) :); have q138 := (Tropic.Lin.ofSmall _ _ false _ false _ _ q123 q137 :);
                                                                                have q139 := (Tropic.Lin.plus _ _ _ _ _ q122 (Tropic.Pack.spot (Nat.pow 23 24)) q138 :); have q142 := (fun (q140 : Tropic.Cmp q9 q46 q36 q27) =>
                                                                                Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q9 q37 q10 q10 q27 _ (Tropic.spot_intro q9 q37 0 q27 23 rfl rfl) q11 _
                                                                                (Tropic.spot_intro q9 q37 1 q11 23 rfl rfl) q111 (@Tropic.Step.cmp_link q9 q46 q36 q27 q140 q127) _ (@Tropic.Mag.plus q9 q37 q10 _ q134 _
                                                                                (@Tropic.Mag.weak q9 q37 q10 q46 q36 _ (Tropic.spot_intro q9 q37 27 q36 23 rfl rfl) q27 _ (Tropic.spot_intro q9 q37 0 q27 23 rfl rfl) q140 q127
                                                                                (Tropic.Mag.twoMark q9 q10))) (@Tropic.checked q9 q37 _ 23 rfl rfl)) :); have q143 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                                                (Tropic.spot_intro q9 q37 0 q27 23 rfl rfl) q142 :); have q147 := (fun (q118 : ¬Tropic.Cmp q9 q46 q36 q35) =>
                                                                                have q144 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q37 26 q35 23 rfl rfl) q118 :); have q145 := (Tropic.Lin.plus _ _ _ _
                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) q143 (Tropic.Pack.spot (Nat.pow 23 26)) q144 :); (Tropic.Lin.finish q9 q37 false q36 false
                                                                                (Tropic.Pack.spot (Nat.pow 23 27)) (Tropic.spot_intro q9 q37 27 q36 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 27)) (Tropic.Pack.spot (Nat.pow 23 28))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                (Nat.pow 23 25)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 24)) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap
                                                                                (Tropic.Pack.spot (Nat.pow 23 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot
                                                                                (Nat.pow 23 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 26))
                                                                                (Tropic.Pack.spot (Nat.pow 23 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))))) (Tropic.Pack.spot (Nat.pow 23 24))) (Tropic.Pack.plus
                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.spot (Nat.pow 23 26)))) (Tropic.Lin.plus _ _ _ _ _ q139 _ q145) 0
                                                                                (@Tropic.checked q9 q37 _ 23 rfl rfl) q127 :) :); have q148 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q147) q127 :); have q150 := (fun
                                                                                (q117 : ¬Tropic.Cmp q9 q10 q11 q35) => have q149 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q37 26 q35 23 rfl rfl) _ _
                                                                                (Tropic.spot_intro q9 q37 1 q11 23 rfl rfl) q117 q148 _ (@Tropic.Mag.plus q9 q37 q10 _ q134 _ (@Tropic.Mag.weak q9 q37 q10 q46 q36 _
                                                                                (Tropic.spot_intro q9 q37 27 q36 23 rfl rfl) q35 _ (Tropic.spot_intro q9 q37 26 q35 23 rfl rfl) (Classical.byContradiction q147) q127
                                                                                (Tropic.Mag.twoMark q9 q10))) (@Tropic.checked q9 q37 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q149 :) :); have q152 := (fun
                                                                                (q116 : Tropic.Cmp q9 q10 q28 q11) => @Iff.mp _ (¬Tropic.Cmp q9 q10 q11 q35) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx q4 _) q116)
                                                                                (Classical.byContradiction q150) :); have q165 := (fun (q115 : Tropic.Promo q9 true q28 q26) => have q161 := (Tropic.Step.cmp_link _ q46 _ _
                                                                                (Tropic.Step.promo_cmp _ _ _ _ q115) q160 :); have q162 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q37 25 q26 23 rfl rfl) _ _
                                                                                (Tropic.spot_intro q9 q37 1 q11 23 rfl rfl) (@Scale.R.mod q4 q5) q161 (Tropic.Mag.rootMark q9 q10) :); have q163 := (Tropic.Mag.weak _ _ _ q46 _ _
                                                                                (Tropic.spot_intro q9 q37 2 q28 23 rfl rfl) _ _ (Tropic.spot_intro q9 q37 25 q26 23 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q115) q160
                                                                                (Tropic.Mag.twoMark q9 q10) :); have q164 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q37 1 q11 23 rfl rfl) _ _
                                                                                (Tropic.spot_intro q9 q37 2 q28 23 rfl rfl) q152 q16 _ (Tropic.Mag.plus _ _ _ _ q162 _ q163) (@Tropic.checked q9 q37 _ 23 rfl rfl) :);
                                                                                (Tropic.Mag.finish _ _ q164 :) :); have q166 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q37 25 q26 23 rfl rfl) q165 :);
                                                                                have q167 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q28 _ q114) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 25))) q166 :); have q171 := (fun
                                                                                (q168 : Tropic.Promo q9 false q28 (Slot.mu s - Slot.mu t)) => have q169 := (Tropic.Step.cmp_link _ q46 _ _ (Tropic.Step.promo_cmp _ _ _ _ q168) q160 :);
                                                                                have q170 := (Tropic.Mag.forceOut _ _ _ _ _ _ q123 _ _ (Tropic.spot_intro q9 q37 1 q11 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) h) q169 _
                                                                                (@Tropic.Mag.plus q9 q37 q10 _ (@Tropic.Mag.strong q9 q37 q10 q10 q11 _ (Tropic.spot_intro q9 q37 1 q11 23 rfl rfl) q28 _
                                                                                (Tropic.spot_intro q9 q37 2 q28 23 rfl rfl) q152 q16) _ (@Tropic.Mag.weak q9 q37 q10 q46 q28 _ (Tropic.spot_intro q9 q37 2 q28 23 rfl rfl) _ _ q123
                                                                                (Tropic.Step.promo_cmp _ _ _ _ q168) q160 (Tropic.Mag.twoMark q9 q10))) (@Tropic.checked q9 q37 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q170 :) :);
                                                                                have q185 := (fun (q112 : ¬Tropic.Promo q9 true q28 q27) => have q172 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q37 0 q27 23 rfl rfl) q112 :);
                                                                                have q173 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 24)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q123 q171) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                (Nat.pow 23 0))) q172 :); (Tropic.Lin.finish q9 q37 true q28 true (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q9 q37 2 q28 23 rfl rfl)
                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 24)) (Tropic.Pack.spot
                                                                                (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot
                                                                                (Nat.pow 23 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 25)))) (Tropic.Pack.plus
                                                                                (Tropic.Pack.spot (Nat.pow 23 24)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))) (Tropic.Lin.plus _ _ _ _ _ q167 _ q173) 0
                                                                                (@Tropic.checked q9 q37 _ 23 rfl rfl) q183 :) :); have q186 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q185) :);
                                                                                have q187 := (Tropic.Mag.strong _ _ q10 _ _ _ (Tropic.spot_intro q9 q37 1 q11 23 rfl rfl) _ _ (Tropic.spot_intro q9 q37 2 q28 23 rfl rfl) q152 q16 :);
                                                                                have q188 := (Tropic.Mag.weak _ _ _ q46 _ _ (Tropic.spot_intro q9 q37 2 q28 23 rfl rfl) _ _ (Tropic.spot_intro q9 q37 0 q27 23 rfl rfl) q186 q160
                                                                                (Tropic.Mag.twoMark q9 q10) :); have q190 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q37 0 q27 23 rfl rfl) _ _
                                                                                (Tropic.spot_intro q9 q37 1 q11 23 rfl rfl) q111 (Tropic.Step.cmp_link _ q46 _ _ q186 q160) _ (Tropic.Mag.plus _ _ _ _ q187 _ q188) q189 :);
                                                                                (Tropic.Mag.finish _ _ q190 :)
                                                                              exact Classical.byContradiction q191)]
  ext a
  rw [z.mem_MM,z.mem_MM]
  apply exists_congr; intro u; apply exists_congr; intro v
  have g (u v : (z.X s).El ⊤) : u = v ↔ z.res s t u = z.res s t v :=
    ⟨by rintro rfl; rfl, fun e => i e⟩
  rw [g, ← Hom.comp_apply, z.res_br hs ht c,Hom.comp_apply,
    ← Hom.comp_apply (z.res s t), z.res_ev hs ht hx,
    ← Hom.comp_apply (z.res s t), z.res_ev hs ht hy]

end Plates

end OAI.NumberTheory.RankCircuits.Square
