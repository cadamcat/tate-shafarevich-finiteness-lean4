-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.PlateBuild.Separate

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.PlateBuild
open OAI.NumberTheory.RankCircuits NSA Growth Engine HX Little
set_option synthInstance.maxSize 4096

open Scale
attribute [local implicit_reducible] Knobs.prod Knobs.pi font
variable {D G : Scale} {kx : Sig G} {C : HX G kx} {h : D ≤ G} {X : C.Obj}
variable {p : Plate h X}
variable {A B R T : Wire D}

open scoped Classical

/-- Price on budgeted guards, extended by zero. -/
def charge (p : Plate h X) (g : Guard letters) :=
  if h : (budget p).Ok g then price ⟨g,h⟩ else 0

lemma checkout (g : File p) : charge p g.val = price g := dif_pos g.prop

lemma checkout_le {g k : File p} (i : price g ≤ price k) :
    charge p g.val ≤ charge p k.val := by rwa [checkout,checkout]

lemma checkout_eq {g k : File p} (i : price g = price k) :
    charge p g.val = charge p k.val := by rwa [checkout,checkout]

def check {r : Sensor (port A)} {d}
    (hr : Valid p r) (md : D.Mod d) (x : Sigil p A) : Safe p :=
  ⟨see r d x.val,((budget p).safe_see ..).mpr ⟨hr,md,x.prop⟩⟩

/-- Adding an implied test is free. -/
lemma free (g : File p) {r : Sensor (port A)} {d}
    (hr : Valid p r) (md : D.Mod d) (x : Sigil p A)
    (e : ∀ {R : Wire D} (l : Line R) (a : (on h X R).El ⊤),
      a ∈ₕ sol l g → scan l x a ∈ₕ body p A r) :
    charge p (g.val ⊔ {see r d x.val}) ≤ charge p g.val :=
  checkout_le (g := merge g (unit (check hr md x))) (price_le (fun l => by
    rw [sol_merge,sol_unit,test_eq _ _ x rfl]
    exact le_inf le_rfl (Obj.Sub.le_iff.mpr fun _ s => Hom.mem_preimage.mpr (e l _ s))))

lemma port_exists {a : Target letters} {r : Sensor a} (s : (budget p).sense r) :
    ∃ A : Wire D, port A = a := by
  obtain ⟨I,rfl⟩ := tgt_surj a
  exact ⟨@Little.Wire.mk D I (valid_small p s),rfl⟩

lemma close {r : Sensor (port A)} {d} (s : Valid p r) (md : D.Mod d)
    (x : Sigil p A) :
    charge p {see r 0 x.val} ≤ charge p {see r d x.val} :=
  checkout_le (g := unit (check s (d := 0) (by (set_option backward.isDefEq.respectTransparency false in
                                                have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                have q4 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q3)
                                                have q6 := fun (q1 : ¬Scale.Mod D 0) => Tropic.Step.cmp_z q3 (v D) (Tropic.Step.zero q3) (Tropic.Step.one q3) q1 q4
                                                exact Classical.byContradiction q6)) x)) (k := unit (check s md x))
    (price_le (fun l => by
      rw [sol_unit,sol_unit,test_eq _ _ x rfl,test_eq _ _ x rfl]))

lemma tri (g k : File p) {U} (i : g.val.On Uᶜ) :
    charge p g.val + charge p (load (stable_cut U) k).val ≤ charge p (merge g k).val := by
  rw [checkout,checkout,checkout]; exact price_tri i k

lemma sep (g k : File p) {U} (i : g.val.On U) (j : k.val.On Uᶜ) :
    charge p (merge g k).val = charge p g.val + charge p k.val := by
  rw [checkout,checkout,checkout]; exact price_separate i j

lemma move (g : File p) (f) {d} (md : D.Mod d) :
    charge p (g.val.move f d) = charge p g.val :=
  checkout_eq ((price_shift md _).trans (price_post f md g))

variable (p)

/-- Build a motor with these prices. -/
def motor : Motor (budget p) (Little.sig D) where
  toLayout := pipes p
  cost := charge p
  legalCost := by
    have e : (fun g (_ : (budget p).Ok g) => charge p g) =
        (fun g hg => price (p := p) ⟨g,hg⟩) :=
      funext fun _ => funext fun hg => checkout ⟨_,hg⟩
    rw [e]; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (legal_price J_1) (plot_subtype_mk (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))
  cost_empty := (checkout (nullFile p)).trans price_null
  mono hk i := checkout_le (g := ⟨_,hk.down i⟩) (k := ⟨_,hk⟩) (price_mono i)
  null hg _ _ s _ md := by
    obtain ⟨A,rfl⟩ := port_exists s
    exact free ⟨_,hg⟩ s md (empty p A) (by simp [scan_empty])
  diff hg _ _ _ x y i j := by
    obtain ⟨s,md,hx⟩ := ((budget p).safe_see ..).mp (hg.2 _ i)
    have hy := (((budget p).safe_see ..).mp (hg.2 _ j)).2.2
    obtain ⟨A,rfl⟩ := port_exists s
    let X' : Sigil p A := ⟨x,hx⟩
    let Y : Sigil p A := ⟨y,hy⟩
    refine free ⟨_,hg⟩ s md (less X' Y) ?_
    intro _ l _ ha
    rw [scan_less,Hom.sub_apply]
    exact Obj.Sub.sub_mem _ (seen l X' i ha) (seen l Y j ha)

  earlier := by
    intro g hg _ _ _ _ x i me _
    obtain ⟨s,_,hx⟩ := ((budget p).safe_see ..).mp (hg.2 _ i)
    obtain ⟨A,rfl⟩ := port_exists s
    let w : Sigil p A := ⟨x,hx⟩
    exact free ⟨_,hg⟩ s me w (fun l _ ha => seen l w i ha)
  close := by
    intro _ _ s _ td _ hx
    obtain ⟨_,rfl⟩ := port_exists s
    exact close s (by (set_option backward.isDefEq.respectTransparency false in
                       rename_i qi1 _ _ _
                       have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                       have q3 := @Iff.mp _ (¬Tropic.Cmp { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 } (v D)
                         (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }) qi1) (Iff.refl (¬Grow (v D) 1 qi1)) td
                       have q4 := Tropic.spot_intro ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 })
                         ({ base := 5, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 } 0 (fun h =>
                              Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }) fun h => qi1 }) 0
                         (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }) 5 rfl rfl
                       have q5 := Tropic.spot_intro ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 })
                         ({ base := 5, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 } 0 (fun h =>
                              Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }) fun h => qi1 }) 1 qi1 5 rfl rfl
                       have q8 := Tropic.checked ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 })
                         ({ base := 5, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 } 0 (fun h =>
                              Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }) fun h => qi1 }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 1))
                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 1))))) 5 rfl rfl
                       have q10 := fun (q1 : ¬Scale.Mod D qi1) => have q6 := (Tropic.Step.cmp_z ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }) (v D) qi1
                         (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }) q1 :); have q7 := (Tropic.Mag.strong _ _ (v D) _ _ _ q5 _ _ q4 q3 q6 :);
                         have q9 := (Tropic.Mag.forceOut _ _ _ _ _ _ q4 _ _ q5 q1 (Tropic.Step.cmp_z _ _ _ _ q3) _ q7 q8 :); (Tropic.Mag.finish _ _ q9 :)
                       exact Classical.byContradiction q10)) ⟨_,hx⟩
  triangle := by intro _ _ hg hk _ i; exact tri ⟨_,hg⟩ ⟨_,hk⟩ i
  separate := by intro _ _ hg hk _ i j; exact sep ⟨_,hg⟩ ⟨_,hk⟩ i j
  move := by intro _ hg f _ md; exact move ⟨_,hg⟩ f md
  shear := by
    intro _ hg f i _ _ md _
    have e := spread_peel (p := p) f i md
    exact ⟨checkout_le ((Spread.one.add e).price_le ⟨_,hg⟩),
      checkout_le ((Spread.one.sub e).price_le ⟨_,hg⟩)⟩
  wire := by
    intro A B f g hg x i
    let w : Sigil p A := ⟨x,(((budget p).safe_see ..).mp (hg.2 _ i)).2.2⟩
    refine free ⟨_,hg⟩ (valid_eye p B) (d := 0) (by (set_option backward.isDefEq.respectTransparency false in
                                                     have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                     let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                     have q4 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q3)
                                                     have q6 := fun (q1 : ¬Scale.Mod D 0) => Tropic.Step.cmp_z q3 (v D) (Tropic.Step.zero q3) (Tropic.Step.one q3) q1 q4
                                                     exact Classical.byContradiction q6)) (via f w) ?_
    intro _ l a ha
    have e : scan l w a ∈ₕ body p A (eye A) := seen l w i ha
    simp [body_eye] at e
    simp [body_eye,scan_via,e]

end OAI.NumberTheory.EllipticRank.PlateBuild
