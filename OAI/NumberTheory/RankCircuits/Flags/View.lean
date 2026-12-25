-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.Flags.Receipt
public import OAI.NumberTheory.RankCircuits.Flags.Planes
public import OAI.NumberTheory.RankCircuits.Rich.Chart

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX
open NSA Growth
set_option synthInstance.maxSize 4096
variable {G g : Scale} {κ : HX.Sig G} {C : HX G κ}

open Obj

def views (C : HX G κ) (g : Scale) : Arena g where
  Obj := C.Chart g
  Pt := Chart.Point
  objSpace := Chart.space C
  ptSpace := (Flag.space C).witness
  weight := Chart.weight
  «constant» := Chart.constant
  pairing := fun {_} => Chart.pairing _
  legal_weight := Chart.legalPoint_weight
  legal_constant := Chart.legalPoint_const
  legal_pairing := Chart.legalPoint_pairing
  legal_sup := Chart.legalPoint_sup
  legal_inf := Chart.legalPoint_inf
  legal_add := Chart.legalPoint_add
  legal_smul := Chart.legalPoint_smul
  joint_nonempty := Chart.jointPoint _
  add_mono := Chart.addPoint_mono _
  superadd := Chart.pairing_superadd _
  sort_mono := Chart.pairing_sort _
  bounded := Chart.boundedPoint
  rSpace := Chart.rspace C g
  petit_ambient := Chart.petit_ambient
  rich_petit := Chart.rich_petit
  rich_add := Chart.rich_add
  rich_inf := Chart.rich_inf
  rich_sup := Chart.rich_sup
  rich_smul := Chart.rich_smul
  twoway_pairing := Chart.twoway_pairing

/-- Flag arena object. -/
abbrev View (C : HX G κ) (g : Scale) := (C.views g).Obj

end OAI.NumberTheory.RankCircuits.HX

namespace OAI.NumberTheory.RankCircuits.Arena.Obj
open NSA Growth HX HX.Obj HX.Chart
set_option synthInstance.maxSize 4096
variable {G g : Scale} {κ : HX.Sig G} {C : HX G κ} (V : (C.views g).Obj)

/-- Project a flag to a point. -/
def project (X : V.carrier.Flag) (hx : X.Fits g) : V.Pt := V.showFlag X hx

theorem legal_project : Legal (@project G g κ C) := legal_showFlag

theorem exists_project (p : V.Pt) : ∃ X hx, V.project X hx = p := V.show_surj p

theorem projects {I : NSA.Obj} [Testable I] {v : I → C.View g} {p : ∀ i, (v i).Pt}
    (h : Legal p) :
    ∃ x : ∀ i, (v i).carrier.Flag, Legal x ∧ ∃ hx : ∀ i, (x i).Fits g,
      p = fun i => (v i).project (x i) (hx i) :=
  exists_showFlag h

section
variable {I : NSA.Obj.{3}} {v : I → C.View g} {p : ∀ i, (v i).Pt}

theorem rich_project [C.Wealth] {x : ∀ i, (v i).carrier.Flag}
    {m : ∀ i, (x i).Fits g} (hv : Petit v) (hx : Richly x) :
    Richly (fun i => (v i).project (x i) (m i)) :=
  Chart.rich_showFlag hv hx

theorem rich_projects [C.Wealth] (hp : Richly p) :
    ∃ x : ∀ i, (v i).carrier.Flag, Richly x ∧ ∃ m : ∀ i, (x i).Fits g,
      p = fun i => (v i).project (x i) (m i) :=
  Chart.rich_reps hp

theorem petit_of_not (hp : Richly p) : ¬ C.Wealth → Petit p :=
  Chart.petit_of_not hp

end

theorem mass_eq : V.mass = V.read V.carrier.dim := V.weight_eq

variable {X Y : V.carrier.Flag} {hx : X.Fits g} {hy : Y.Fits g}

theorem project_le : V.project X hx ≤ V.project Y hy ↔ V.Tiny (X.over Y) := V.show_le

theorem project_eq : V.project X hx = V.project Y hy ↔ V.Tiny (X.d₁ Y) := V.show_eq

theorem project_mono (h : X ≤ Y) : V.project X hx ≤ V.project Y hy := V.show_mono h

theorem pair_project : (V.project X hx).pair (V.project Y hy) = V.read (X.pair Y) :=
  V.pairing_show

variable {a b : ℝˢ} {ma : G.Mod a} {mb : G.Mod b}

theorem project_const (m : g.Mod a) :
    V.project (V.carrier.const a ma) (Flag.fits_const m) = V.const (g.res a) :=
  V.show_const m

@[simp] theorem project_zero : V.project 0 Flag.fits_zero = 0 := by
  simpa using V.project_const g.mod_zero (ma := G.mod_zero)

theorem tr_project : (V.project X hx).tr = V.read X.tr := by
  have e := V.project_const g.mod_one (ma := G.mod_one); rw [Scale.res_one] at e
  rw [Pt.tr,← e,V.pair_project,Flag.pair_const,Scale.res_one,one_mul]

variable (hx hy)

theorem project_inf :
    V.project (X ⊓ Y) (hx.inf hy) = V.project X hx ⊓ V.project Y hy := V.show_inf hx hy

theorem project_sup :
    V.project (X ⊔ Y) (hx.sup hy) = V.project X hx ⊔ V.project Y hy := V.show_sup hx hy

theorem project_add :
    V.project (X + Y) (hx.add hy) = V.project X hx + V.project Y hy := V.show_add hx hy

theorem project_scale (m : g.Mod a) :
    V.project (X.scale a ma) (hx.scale m) = g.res a • V.project X hx :=
  V.show_scale hx m

theorem project_shift (m : g.Mod a) :
    V.project (X.shift a ma) (hx.shift m) = (V.project X hx).shift (g.res a) := by
  rw [Pt.shift, ← V.project_const m (ma := ma), ← project_add]; simp

theorem project_seg {t} (m : g.Mod t) :
    V.project (X.seg Y t) (hx.seg hy t) = (V.project X hx).seg (V.project Y hy) (g.res t) := by
  have u := (m.max g.mod_zero).min g.mod_one
  simp only [Flag.seg]
  rw [V.project_add (hx.scale (g.mod_one.sub u)) (hy.scale u),
    V.project_scale hx (g.mod_one.sub u),V.project_scale hy u,
    Scale.res_sub g.mod_one u,Scale.res_min (m.max g.mod_zero) g.mod_one,
    Scale.res_max m g.mod_zero,Scale.res_one,Scale.res_zero]
  rfl

theorem project_clip (m : g.Mod b) (n : 0 ≤ b) :
    V.project (X.clip b mb) (Flag.fits_clip m n) = (V.project X hx).clip (g.res b) := by
  simp only [Flag.clip,Flag.clamp]
  rw [V.project_inf (hx.sup (Flag.fits_const m.neg)) (Flag.fits_const m),
    V.project_sup hx (Flag.fits_const m.neg),V.project_const m.neg,V.project_const m,Scale.res_neg]
  rfl

variable {hx hy}

theorem box_project (m : g.Mod b) (h : X.box b) : (V.project X hx).box (g.res b) := V.show_box h m

theorem owe_zero_project : (V.project X hx).owe (V.project Y hy) 0 = V.read (X.over Y) := by
  rw [Pt.owe,Pt.shift_zero,← V.project_sup,tr_project,tr_project,Flag.over_eq,
    V.read_sub (V.small_tr (hx.sup hy)) (V.small_tr hy)]

theorem d₁_project : (V.project X hx).d₁ (V.project Y hy) = V.read (X.d₁ Y) := by
  rw [Pt.d₁,owe_zero_project,owe_zero_project,Flag.d₁,
    V.read_add (V.small_over hx hy) (V.small_over hy hx)]

theorem exists_project_box (m : g.Mod b) (n : 0 ≤ b) {p : V.Pt} (hp : p.box (g.res b)) :
    ∃ X hx, X.box b ∧ V.project X hx = p := by
  obtain ⟨x,hx,rfl⟩ := V.exists_project p
  exact ⟨_,_,Flag.clip_box n,(V.project_clip hx m n (mb := V.up m)).trans hp.clip⟩

theorem projects_box {I : NSA.Obj} [Testable I] {v : I → C.View g} {p : ∀ i, (v i).Pt}
    {r : I → ℝˢ} (m : ∀ i, g.Mod (r i)) (n : ∀ i, 0 ≤ r i)
    (hp : ∀ i, (p i).box (g.res (r i))) (l : Legal p)
    (lv : Legal v) (lr : Legal r) :
    ∃ x : ∀ i, (v i).carrier.Flag, Legal x ∧ (∀ i, (x i).box (r i)) ∧
      ∃ hx : ∀ i, (x i).Fits g, p = fun i => (v i).project (x i) (hx i) := by
  obtain ⟨x,lx,hx,rfl⟩ := projects l
  exact ⟨fun i => (x i).clip _ ((v i).up (m i)),by exact fun I_1 => plot_fun fun J r_1 x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Flag.legal_clip J) (Plot.app (legal_carrier J) (Plot.app (lv J) a))) (Plot.app (lx J) a)) (Plot.app
                                                     (lr J) a)) (plot_proof fun i => up (v (x_1 i)) (m (x_1 i))),fun i => Flag.clip_box (n i),
    fun i => Flag.fits_clip (m i) (n i),funext fun i =>
      (((v i).project_clip (hx i) (m i) (n i)).trans (hp i).clip).symm⟩

end OAI.NumberTheory.RankCircuits.Arena.Obj

namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth
set_option synthInstance.maxSize 4096

variable {G g : Scale} {κ : HX.Sig G} {C : HX G κ} (V : C.Obj)

/-- Fine, original unit. -/
abbrev fine : C.View G := ⟨V,1,zero_lt_one,by (set_option backward.isDefEq.respectTransparency false in
                                               have q2 := fun (q1 : ¬Scale.Mod G (Scale.R.val (dim V / 1))) => q1 (@Scale.R.mod G (dim V / 1))
                                               exact Classical.byContradiction q2),le_rfl⟩

theorem legal_fine : Legal (@fine G κ C) := by unfold fine; exact fun I => plot_fun fun J r x a => (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Chart.legal_mk J) a :) (legal_auto 1 J) :) (plot_proof fun i => fine._proof_2) :)
                                                                                                      (plot_proof fun i => fine._proof_1 (x i)) :) (plot_proof fun i => fine._proof_3) :)

@[simp] theorem carrier_fine : V.fine.carrier = V := rfl
@[simp] theorem unit_fine : V.fine.unit = 1 := rfl
@[simp] theorem read_fine (a) : V.fine.read a = a := by simp [Chart.read,Chart.rel]
@[simp] theorem mass_fine : V.fine.mass = V.dim := by rw [Arena.Obj.mass_eq,read_fine]

/-- Probability view on nonzero object. -/
abbrev prob (g : Scale) (le : g ≤ G) (d : 0 < V.dim) : C.View g :=
  ⟨V,V.dim,d,by rw [div_self d.ne']; (set_option backward.isDefEq.respectTransparency false in
                                      have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                      let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                      let q4 := Tropic.Step.one q3
                                      let q5 : (Tropic.Basis q3) := { base := 3, env := fun h => q4 }
                                      let q7 := Scale.R.val (dim V)
                                      have q9 := fun (q6 : Tropic.Good q3 false false q7) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q7) (¬Tropic.Good q3 true true q7) (Tropic.Op.ltNot q3 (Tropic.Step.zero q3) q7)
                                        (Iff.mp (@RTrop.lt G 0 (dim V)) d) (Tropic.Step.of_zero q3 q7 true q6)
                                      have q10 := Tropic.Step.cmp_link q3 (Scale.v G) q7 q4 (@Scale.R.mod G (dim V)) q9
                                      have q12 := fun (q1 : @Not (@Scale.Mod g (@Scale.R.val G 1))) => have q11 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) _ _
                                        (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) q1 q10 _ (Tropic.Mag.zero q3 q5 (Scale.v g)) (@Tropic.checked q3 q5 _ 3 rfl rfl) :); (Tropic.Mag.finish _ _ q11 :)
                                      exact Classical.byContradiction q12),le⟩

theorem legal_prob :
    Legal (fun V : C.Obj => V.prob g) := by unfold prob; exact fun (I : Probe) => plot_fun fun (J : Probe) (r : NSA.Obj.El (Arr ↑J ↑I)) (x : NSA.Obj.El ↑J → HX.Obj C) (a : Plot x) => plot_fun fun (J_1 : Probe) (r : NSA.Obj.El (Arr ↑J_1 ↑J))
                                              (x_1 : ∀ (j : NSA.Obj.El ↑J_1), g ≤ G) (a_1 : Plot x_1) => plot_fun fun (J_2 : Probe) (r_1 : NSA.Obj.El (Arr ↑J_2 ↑J_1)) (x_2 : ∀ (j : NSA.Obj.El ↑J_2), 0 < dim (x (ieval r (ieval r_1 j))))
                                              (a_2 : Plot x_2) => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Chart.legal_mk J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2)
      (plot_id J_2))))) (Plot.app (legal_dim J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))) (plot_proof fun (i : NSA.Obj.El ↑J_2) => x_2 i)) (plot_proof fun
      (i : NSA.Obj.El ↑J_2) => (fun {G : Scale} {κ : Sig G} {C : HX G κ} (V : HX.Obj C) (g : Scale) (d : 0 < dim V) => Eq.mpr (id (congrArg (fun (_a : Scale.R G) => Scale.Mod g ↑_a) (div_self (LT.lt.ne' d)))) (Classical.byContradiction fun
      (h : ¬Scale.Mod g ↑1) => (fun (h : ¬Tropic.Cmp { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v g)
      (Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })
      (Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }))
      (h_1 : ¬Tropic.Good { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } false false
      (Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })) =>
      Tropic.Mag.finish { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v g)
      (Tropic.Mag.forceOut { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 3, env := fun (h : ℕ) =>
                                                                                                                                    Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } } (Scale.v g)
      (Scale.v g) (Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.Pack.spot (Nat.pow 3 0))
      (Tropic.spot_intro { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 3, env := fun (h : ℕ) =>
                                                                                                                                  Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } } 0
      (Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) 3 (Eq.refl
      (Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })) (Eq.refl 3))
      (Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })
                                              (Tropic.Pack.spot (Nat.pow 3 0))
                                                (Tropic.spot_intro { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 3, env := fun (h : ℕ) => Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } } 0
                                                (Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) 3 (Eq.refl
                                                (Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })) (Eq.refl 3)) h h_1 Tropic.Pack.zero
                                                (Tropic.Mag.zero { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 3, env := fun (h : ℕ) => Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } } (Scale.v g))
                                                (Tropic.checked { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 3, env := fun (h : ℕ) => Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } } (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 3 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 3 0)))) Tropic.Pack.zero) 3 (Eq.refl 3)
                                                (Eq.refl true)))) h (Tropic.Step.cmp_link { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v G) (↑(dim V)) (Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Scale.R.mod (dim V)) ((fun (h : ¬Tropic.Good { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } true true ↑(dim V)) (h_1 : Tropic.Good { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } false false ↑(dim V)) => h (Tropic.Step.of_zero { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (↑(dim V)) true h_1)) ((Tropic.Op.ltNot { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Tropic.Step.zero { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) ↑(dim V)).mp ((RTrop.lt 0 (dim V)).mp d)))))) (x (ieval r (ieval r_1 i))) g (x_2 i))) (plot_proof fun (i : NSA.Obj.El ↑J_2) => x_1 (ieval r_1 i))

@[simp] theorem carrier_prob (le d) : (V.prob g le d).carrier = V := rfl
@[simp] theorem unit_prob (le d) : (V.prob g le d).unit = V.dim := rfl

@[simp] theorem mass_prob (le d) : (V.prob g le d).mass = 1 := by
  rw [Arena.Obj.mass_eq,carrier_prob]
  simp [Chart.read,Chart.rel,d.ne']

end OAI.NumberTheory.RankCircuits.HX.Obj
