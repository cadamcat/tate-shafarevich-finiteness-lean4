-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.DAG.Tight
public import OAI.NumberTheory.EllipticRank.XTR.BaseSpec

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096
variable {G H D : Scale} {κ : HX.Sig G} {C : HX G κ} {κ₂ : HX.Sig H} {E : HX H κ₂}
variable {V : E.Obj} {O : C.Obj} (v : Vertical D V O)

theorem width_mod {a b : V.Sector} (ha : v.south ≤ a) (hb : b ≤ v.north) :
    D.Mod ((b.lo.leak a.hi) / v.unit).val := by
  have le := (Sub.leak_mono_left hb.1 a.hi).trans (Sub.leak_anti_right _ ha.2)
  have l := div_le_div_of_nonneg_right le v.unit_pos.le
  have p := div_nonneg (Sub.leak_nonneg b.lo a.hi) v.unit_pos.le
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Sub.leak b.lo a.hi
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Scale.R.val q2
   let q7 := q6 / Scale.R.val v.unit
   let q8 := Tropic.Step.one q5
   have q13 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8) fun h => q7) (Tropic.fork q5 2 (fun h => Scale.R.val (Sub.leak v.north.lo v.south.hi) / Scale.R.val v.unit) fun h =>
     Tropic.Op.sub q5 q7 (Scale.R.val (Sub.leak v.north.lo v.south.hi) / Scale.R.val v.unit)) }) 3 (Tropic.Op.sub q5 q7 (Scale.R.val (Sub.leak v.north.lo v.south.hi) / Scale.R.val v.unit)) 7 rfl rfl
   have q14 := @Iff.mp (Scale.R.val (q2 / v.unit) ≤ Scale.R.val (Sub.leak v.north.lo v.south.hi / v.unit)) (Tropic.Good q5 true true (Tropic.Op.sub q5 q7 (Scale.R.val (Sub.leak v.north.lo v.south.hi) / Scale.R.val v.unit)))
     (@Tropic.Op.leSub q5 q7 _) (@Iff.mp _ _ (@RTrop.le H _ _) l)
   have q15 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8) fun h => q7) (Tropic.fork q5 2 (fun h => Scale.R.val (Sub.leak v.north.lo v.south.hi) / Scale.R.val v.unit) fun h =>
     Tropic.Op.sub q5 q7 (Scale.R.val (Sub.leak v.north.lo v.south.hi) / Scale.R.val v.unit)) }) 2 (Scale.R.val (Sub.leak v.north.lo v.south.hi) / Scale.R.val v.unit) 7 rfl rfl
   have q19 := @Iff.mp _ (Tropic.Good q5 true false q7) (@RTrop.le H _ _) p
   have q26 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8) fun h => q7) (Tropic.fork q5 2 (fun h => Scale.R.val (Sub.leak v.north.lo v.south.hi) / Scale.R.val v.unit) fun h =>
     Tropic.Op.sub q5 q7 (Scale.R.val (Sub.leak v.north.lo v.south.hi) / Scale.R.val v.unit)) }) 0 q8 7 rfl rfl
   have q29 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8) fun h => q7) (Tropic.fork q5 2 (fun h => Scale.R.val (Sub.leak v.north.lo v.south.hi) / Scale.R.val v.unit) fun h =>
     Tropic.Op.sub q5 q7 (Scale.R.val (Sub.leak v.north.lo v.south.hi) / Scale.R.val v.unit)) }) 1 q7 7 rfl rfl
   have q30 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8) fun h => q7) (Tropic.fork q5 2 (fun h => Scale.R.val (Sub.leak v.north.lo v.south.hi) / Scale.R.val v.unit) fun h => Tropic.Op.sub q5 q7
     (Scale.R.val (Sub.leak v.north.lo v.south.hi) / Scale.R.val v.unit)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
   have q32 := fun (q1 : ¬Scale.Mod D (Scale.R.val (q2 / v.unit))) => have q10 := (fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.cmp_z q5 (Scale.v D) q7 q8 q1 (@Tropic.Step.prod_left q5 q6 _ _ (@Tropic.Op.divRow q5 q6 _) q3) :);
     have q11 := (Tropic.Step.cmp_link q5 (Scale.v H) q6 q8 (@Scale.R.mod H q2) q10 :); have q21 := (fun (q18 : Tropic.Good q5 true true q7) => Tropic.Step.cmp_z q5 (Scale.v D) q7 q8 q1 (Tropic.Step.sign_zero _ _ q19 q18) :);
     have q23 := (fun (q12 : ¬Tropic.Promo q5 true q7 (Scale.R.val (Sub.leak v.north.lo v.south.hi) / Scale.R.val v.unit)) => have q16 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))
     (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q15 q12) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q13 q14) :); have q17 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q7 _
     (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) q7 _ (@Tropic.spot_intro q5 _ 1 q7 7 rfl rfl) (@Tropic.Op.subRow q5 q7 _))) _ q16 :); (Tropic.Lin.finish q5
     ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8) fun h => q7) (Tropic.fork q5 2 (fun h => Scale.R.val (Sub.leak v.north.lo v.south.hi) / Scale.R.val v.unit) fun h => Tropic.Op.sub q5 q7 (Scale.R.val
     (Sub.leak v.north.lo v.south.hi) / Scale.R.val v.unit)) }) true q7 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 q7 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3))
     (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q17 0
     (@Tropic.checked q5 _ _ 7 rfl rfl) q21 :) :); have q24 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q23) :); have q25 := (Tropic.Step.cmp_link _ (Tropic.Step.two q5) _ _ q24 (Tropic.Step.cmp_z q5
     (Scale.v D) q7 q8 q1) :); have q27 := (Tropic.Mag.weak _ _ _ _ _ _ q15 _ _ q26 (@bound G H κ C κ₂ E D V O v) q25 (Tropic.Mag.rootMark q5 (Scale.v D)) :); have q28 := (Tropic.Mag.plus _ _ _ _ q27 _ (@Tropic.Mag.weak q5 _ _ _ q7 _
     (@Tropic.spot_intro q5 _ 1 q7 7 rfl rfl) _ _ q15 q24 (Tropic.Step.cmp_z q5 (Scale.v D) q7 q8 q1) (@Tropic.Mag.twoMark q5 _)) :); have q31 := (Tropic.Mag.forceOut _ _ _ _ _ _ q26 _ _ q29 q1 q11 _ q28 q30 :);
     (Tropic.Mag.finish _ _ q31 :)
   exact Classical.byContradiction q32)

variable {W : C.Obj} (P : Recipient E)

theorem focus (s : O.Sector) (e : s.obj ≃ₕ W)
    (hp : ∀ w : v.Window, P w.obj w.Live) :
    ∃ v' : Vertical D V W, ∀ w : v'.Window, P w.obj w.Live := by
  obtain ⟨l,tl,el⟩ := v.lift_one s.lo
  obtain ⟨u,tu,eu,ord⟩ : ∃ u, v.Tight u ∧ v.pass u = s.hi ∧ l ≤ u := by
    obtain ⟨u,tu,eu⟩ := v.lift_one s.hi
    exact ⟨_,v.tight_sup tl tu,by rw [v.pass_sup tl tu,el,eu,sup_eq_right.mpr s.le],le_sup_left⟩
  let b : Band G V := { v.toBand with
    south := l, north := u, ord := ord, sl_south := tl.2.2, sl_north := tu.2.2 }
  have out {x} (h : b.Tight x) : v.Tight x :=
    ⟨tl.1.trans h.1,h.2.1.trans tu.2.1,h.2.2⟩
  have up {x} (h : b.Tight x) : s.up (s.down (v.pass x)) = v.pass x :=
    s.up_down_of_between (el.symm.trans_le (v.pass_mono tl (out h) h.1))
      ((v.pass_mono (out h) tu h.2.1).trans_eq eu)
  let pass x := e.image (s.down (v.pass x))
  have de {x y} (h : b.Tight x) (k : b.Tight y) :
      (pass y).dim - (pass x).dim = (v.pass y).dim - (v.pass x).dim := by
    conv_rhs => rw [←up h, ←up k]
    simp [pass,s.dim_up]
  let v' : Vertical D V W := {
    toBand := b
    coarse := v.coarse
    fine := v.fine
    pass := pass
    unit := v.unit
    unit_pos := v.unit_pos
    bound := v.width_mod tl.1 tu.2.1
    width := by
      intro x y h k g
      rw [de h k]
      exact v.width (out h) (out k) g
    pass_legal := by
      intro I inst x lx h
      change Legal (fun i => e.image (s.down (v.send _ (out (h i)))))
      exact fun I_1 =>
              plot_fun fun J r x_1 a =>
                Plot.app
                  (Plot.app
                    (Plot.app (Plot.app (Hom.legal_image J) (legal_auto (Sector.obj s) J)) (legal_auto W J))
                    (legal_auto e.hom J))
                  (Plot.app (Plot.app (Plot.app (Sector.legal_down J) (legal_auto O J)) (legal_auto s J))
                    (Plot.app (Plot.app (legal_send v J) (Plot.app (lx J) ‹Plot x_1›))
                      (plot_proof fun i => out (h (x_1 i)))))
    pass_inf := by
      intro x y h k
      unfold pass
      rw [v.pass_inf (out h) (out k),← e.image_inf]
      congr 1
      conv_lhs => rw [← up h,← up k,← s.up_inf,s.down_up]
    pass_sup := by
      intro x y h k
      unfold pass
      rw [v.pass_sup (out h) (out k),← Hom.image_sup]
      congr 1
      conv_lhs => rw [← up h,← up k,← s.up_sup,s.down_up]
    onto := by
      intro I inst y ly
      obtain ⟨x,lx,t,p⟩ := v.onto (y := fun i => s.up (e.symm.image (y i))) (by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Sector.legal_up J) (legal_auto O J)) (legal_auto s J)) (Plot.app (Plot.app (Plot.app
        (Plot.app (Hom.legal_image J) (legal_auto W J)) (legal_auto (Sector.obj s) J)) (legal_auto (Iso.symm e).hom J)) (Plot.app (ly J) ‹Plot x›)))
      refine ⟨fun i => x i ⊓ u ⊔ l,by exact fun I_1 => plot_fun fun J r x_1 a => Plot.app (Plot.app (Plot.app (Sector.legal_sup J) (legal_auto V J)) (Plot.app (Plot.app (Plot.app (Sector.legal_inf J) (legal_auto V J)) (Plot.app
                                        (lx J) ‹Plot x_1›)) (legal_auto u J))) (legal_auto l J),fun i =>
        ⟨le_sup_right,sup_le inf_le_right ord,
          (v.tight_sup (v.tight_inf (t i) tu) tl).2.2⟩, fun i => ?_⟩
      unfold pass
      rw [v.pass_sup (v.tight_inf (t i) tu) tl, v.pass_inf (t i) tu,
        el,eu,p,inf_eq_left.mpr (s.le_hi _),sup_eq_left.mpr (s.lo_le _),
        s.down_up,e.image_symm_image] }
  refine ⟨v',fun w => ?_⟩
  let z : v.Window :=
    ⟨w.L,w.H,out w.tight_L,out w.tight_H,w.ord,by
      rw [←de w.tight_L w.tight_H]
      exact w.large⟩
  have eq : w.Live = z.Live := by
    funext x
    apply propext
    constructor
    · rintro ⟨a,t,k⟩
      exact ⟨a,out t,k⟩
    · rintro ⟨a,t,g,h,k⟩
      exact ⟨a,⟨w.tight_L.1.trans g,h.trans w.tight_H.2.1,t.2.2⟩,g,h,k⟩
  rw [eq]
  exact hp z

end OAI.NumberTheory.RankCircuits.XTR.Vertical

namespace OAI.NumberTheory.RankCircuits.XTR

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096
variable {G H D : Scale} {κ : HX.Sig G} {C : HX G κ} {κ₂ : HX.Sig H} {E : HX H κ₂}
variable {V : E.Obj} {O : C.Obj} (v : Vertical D V O)

theorem Equipped.focus {P : Recipient E} (h : Equipped O P)
    {W : C.Obj} (hw : Stack O W) :
    ∃ (V : E.Obj) (v : Vertical ledgerD V W),
      V.IDC iterCap ∧ ∀ w : v.Window, P w.obj w.Live := by
  obtain ⟨I,_,_,s,⟨e⟩⟩ := hw
  obtain ⟨V,v,idc,hp⟩ := h.issues I
  obtain ⟨u,k⟩ := v.focus P s e hp
  exact ⟨V,u,idc,k⟩

end OAI.NumberTheory.RankCircuits.XTR
