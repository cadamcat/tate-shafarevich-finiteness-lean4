-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Parse
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Cost
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Tray

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Lab
open NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {E : Lab C}

variable {p : G.R} {F : Bay E p} {R R' X X' Y Y' : E.Ray} {i j : ℤˢ}

def width (R : E.Ray) (i j : ℤˢ) := (R.cut i).dim - (R.cut j).dim

structure Slice (F : Bay E p) (R R' : E.Ray) (i j : ℤˢ) : Prop where
  wave : F.Wave R R'
  le : i ≤ j
  positive : 0 < width R i j
  wide : (width R i j)⁻¹ ≼ₐ[p] 1

namespace Slice
variable (s : Slice F R R' i j)

def sector (w) : (E.V w).Sector :=
  ⟨R.cut j w,R.cut i w,(R w).antitone (by exact_mod_cast s.le)⟩

theorem legal_sector : Legal s.sector := by unfold sector; exact fun I => plot_fun fun J r x a => (Plot.app (Plot.app (Plot.app (Plot.app (Sector.legal_mk J) (Plot.app (E.legal_V J) a :) :) (Plot.app (Plot.app (Cut.legal_val J) (legal_auto
                                                                                                     (Ray.cut R ↑j) J) :) a :) :) (Plot.app (Plot.app (Cut.legal_val J) (legal_auto (Ray.cut R ↑i) J) :) a :) :) (plot_proof fun i_1 =>
  sector._proof_2 s (x i_1)) :)

def tray : Tray E where
  box := s.sector
  legal := by exact fun I => legal_sector s I
  pos := by
    have e : width R i j = E.stat (fun w => (s.sector w).obj.dim) (by exact fun I => plot_fun fun J r x a => Plot.app (legal_dim J) (Plot.app (Plot.app (Sector.legal_obj J) (Plot.app (E.legal_V J) ‹Plot x›)) (Plot.app
      (legal_sector s J) ‹Plot x›))) := by
      unfold width; (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), Sub.dim ((R.val w).cut (hintCast i)) - Sub.dim ((R.val w).cut (hintCast j)) = dim (Sector.obj (sector s w)) from (by
                        set_option backward.isDefEq.respectTransparency false in
                        have q1 := Stat.sub (@Cut.stat_dim G κ C E (Ray.cut R (hintCast i))) (@Cut.stat_dim G κ C E (Ray.cut R (hintCast j)))
                        have q11 := fun (q2 : Probe) => have q9 := (fun (q3 : Probe) (q4 : NSA.Obj.El (Arr q3.obj q2.obj)) (q5 : NSA.Obj.El q3.obj → NSA.Obj.El E.Ω) (q6 : Plot q5) => have q7 := (Plot.app (@Sector.legal_obj G κ C q3)
                          (Plot.app (@legal_V G κ C E q3) q6) :); (Plot.app (@legal_dim G κ C q3) (Plot.app q7 (Plot.app (legal_sector s q3) q6)) :) :);
                          (@plot_fun q2 (fun i => NSA.Obj.El E.Ω) (fun i x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (fun i => instLawElInternalSpaceDyn E.Ω) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G)
                             (fun i_1 w => dim (Sector.obj (sector s w))) q9 :)
                        have q12 := @id (∀ (w : NSA.Obj.El E.Ω), Sub.dim ((Ray.cut R (hintCast i)).val w) - Sub.dim ((Ray.cut R (hintCast j)).val w) = dim (Sector.obj (sector s w))) q0
                        exact Stat.same q1 (eval_stat q11) q12)); intro w; exact (s.sector w).dim_obj.symm
    unfold stat mean at e; (set_option backward.isDefEq.respectTransparency false in
                            have q2 := @fin G κ C E
                            have q3 := @ne G κ C E
                            let q4 := ravg fun w => dim (Sector.obj (sector s w))
                            have q5 := @Scale.instIsStrictOrderedRingR G
                            let q6 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q5 }
                            let q10 := Tropic.Op.inv q6 (mass E)
                            have q11 := Tropic.Op.ltNot q6 (Tropic.Step.zero q6) (mass E)
                            have q13 := fun (q9 : ¬Tropic.Good q6 true false q10) => @Iff.mp (0 < mass E) (¬Tropic.Good q6 true true (mass E)) q11 (@mass_pos G κ C E) (@Iff.mp _ _ (@Tropic.Step.inv_good q6 _ q10 rfl _ _)
                              (@Tropic.Step.sign_cover q6 q10 q9))
                            have q15 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => Tropic.Op.sub q6 (width R i j) (q4 / mass E)) (Tropic.fork q6 1 (fun h => q4 / mass E) fun h => width R i j) }) 1
                              (q4 / mass E) 7 rfl rfl
                            have q17 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => Tropic.Op.sub q6 (width R i j) (q4 / mass E)) (Tropic.fork q6 1 (fun h => q4 / mass E) fun h => width R i j) }) 0 (Tropic.Op.sub q6
                              (width R i j) (q4 / mass E)) 7 rfl rfl
                            have q18 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ _) e)
                            have q19 := Tropic.Lin.ofGood _ _ _ (width R i j) _ _ _ q17 q18
                            have q21 := Tropic.Lin.ofZero _ _ true (width R i j) _ (@Tropic.Lin.radd q6 _ _ _ q17 _ _ q15 _ _ (@Tropic.spot_intro q6 _ 2 _ 7 rfl rfl) (@Tropic.Op.subRow q6 _ _))
                            have q23 := fun (q1 : ¬0 < q4) => have q8 := (fun (q7 : ¬Tropic.Good q6 true true q4) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q6 _ q4) q7) :); have q14 := (Tropic.Step.prod_sign q6 q4 q10 (q4 / mass E)
                              (Tropic.Op.divRow q6 q4 (mass E)) true false (Classical.byContradiction q8) (Classical.byContradiction q13) :); have q16 := (Tropic.Lin.ofGood _ _ _ (width R i j) true _ _ q15 q14 :);
                              have q20 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) q16 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) q19 :);
                              (Tropic.Lin.finish q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => Tropic.Op.sub q6 (width R i j) (q4 / mass E)) (Tropic.fork q6 1 (fun h => q4 / mass E) fun h => width R i j) }) true (width R i j) true
                                 (Tropic.Pack.spot (Nat.pow 7 2)) (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1)))
                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))))
                                 (Tropic.Lin.plus _ _ _ _ _ q21 _ q20) 0 (@Tropic.checked q6 _ _ 7 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q6 _ _) (@positive G κ C E p F R R' i j s)) :)
                            exact Classical.byContradiction q23)

theorem share : s.tray.share = width R i j := s.tray.share_eq
theorem thick : s.tray.Wide p := by unfold Tray.Wide; rw [share]; exact s.wide

def Exposes (_ : Slice F R R' i j) (a : E.Cut) :=
  ∀ k, Ports (wall p a) (R.high p k) (R'.high p (1-k))

def link (a : E.Cut) (u : s.tray.lab.Cut) :=
  s.Exposes a ∧ wall p (s.tray.down a) = wall p u

theorem inf {a b} (x : s.Exposes a) (y : s.Exposes b) :
    wall p (s.tray.down (a ⊓ b)) = wall p (s.tray.down a ⊓ s.tray.down b) := by
  apply s.thick.up_eq.mp
  simp only [Tray.up_inf,Tray.up_down',wall_inf,wall_sup]
  rw [show wall p s.tray.lo = R.high p j by rfl]
  rw [Ports.inf_sup (s.wave.compl j) (x j) (y j)]
  rw [inf_inf_inf_comm _ (wall p s.tray.hi), inf_idem]

theorem sup {a b} (x : s.Exposes a) (y : s.Exposes b) :
    wall p (s.tray.down (a ⊔ b)) = wall p (s.tray.down a ⊔ s.tray.down b) := by
  apply s.thick.up_eq.mp
  simp only [Tray.up_sup,Tray.up_down,wall_inf,wall_sup]
  rw [show wall p s.tray.hi = R.high p i by rfl]
  rw [Ports.sup_inf (s.wave.compl i) (x i) (y i)]
  rw [sup_sup_sup_comm _ (wall p s.tray.lo), sup_idem]

theorem parse : Parse p p s.link where
  top := ⟨fun k => by simp [Ports,(s.wave.compl k).sup_eq_top], by simp⟩
  bot := ⟨fun _ => by simp [Ports],by simp⟩
  inf x y := ⟨fun k => Ports.inf (s.wave.compl k) (x.1 k) (y.1 k), by
    rw [s.inf x.1 y.1,wall_inf,wall_inf,x.2,y.2]⟩
  sup x y := ⟨fun k => Ports.sup (x.1 k) (y.1 k), by
    rw [s.sup x.1 y.1,wall_sup,wall_sup,x.2,y.2]⟩
  mono x y e := by
    rw [← x.2, ← y.2, ← s.thick.up_wall]
    simp only [Tray.up_down,wall_sup,wall_inf]
    exact sup_le_sup (inf_le_inf e le_rfl) le_rfl

def cable : Cable E p s.tray.lab p s.tray.share⁻¹.val where
  aligned := by (set_option backward.isDefEq.respectTransparency false in
                 have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                 let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                 let q5 := Tropic.Step.one q4
                 have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => Scale.R.val p) fun h => Tropic.Step.cost q4 (Scale.R.val p)) }) 0 q5 7 rfl rfl
                 have q10 := Tropic.Mag.ofUnit _ _ (Scale.R.val p) _ (Tropic.Mag.ofOne _ _ _ q9)
                 have q11 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => Scale.R.val p) fun h => Tropic.Step.cost q4 (Scale.R.val p)) }) 2 (Tropic.Step.cost q4
                   (Scale.R.val p)) 7 rfl rfl
                 have q12 := Tropic.Mag.marked _ _ _ _ _ q11 (Tropic.Mag.rootMark q4 (Scale.R.val p))
                 have q16 := fun (q1 : ¬(Grow (Scale.R.val p) (Scale.R.val p) 1 ∧ Grow (Scale.R.val p) (Scale.R.val p) 1)) => have q7 := (fun (q2 : Tropic.Cmp q4 (Scale.R.val p) (Scale.R.val p) q5) => have q6 := (@And.intro (Grow
                   (Scale.R.val p) (Scale.R.val p) 1) (Grow (Scale.R.val p) (Scale.R.val p) 1) q2 q2 :); (q1 q6 :) :); have q8 := (Tropic.Step.cmp_link q4 (Scale.v G) (Scale.R.val p) q5 (@Scale.R.mod G p) (Tropic.Step.cmp_z _ _ _ _ q7) :);
                   have q13 := (Tropic.Mag.weak _ _ _ (Tropic.Step.two q4) _ _ (@Tropic.spot_intro q4 _ 1 _ 7 rfl rfl) _ _ q11 (Tropic.Step.cost_lb q4 (Scale.R.val p)) (Tropic.Step.cmp_z _ _ _ _ q7) (Tropic.Mag.twoMark q4
                   (Scale.R.val p)) :); have q14 := (Tropic.Mag.plus _ _ _ _ q10 _ (Tropic.Mag.plus _ _ _ _ q12 _ q13) :); have q15 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _
                   (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) q7 q8 _ q14 (@Tropic.checked q4 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q15 :)
                 exact Classical.byContradiction q16)
  link := s.link
  top := s.parse.top
  bot := s.parse.bot
  go := s.parse.go
  budget := by (set_option backward.isDefEq.respectTransparency false in
                let q2 := Scale.R.val (Tray.share (tray s))⁻¹
                have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                let q6 := Scale.R.val (Tray.share (tray s))
                have q7 := Iff.mp (@RTrop.lt G 0 (Tray.share (tray s))) (@Tray.share_pos G κ C E (tray s))
                have q9 := fun (q3 : ¬Tropic.Good q5 true false q6⁻¹) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) q7 (@Iff.mp _ _
                  (@Tropic.Step.inv_good q5 q6 _ rfl _ _) (@Tropic.Step.sign_cover q5 _ q3))
                have q10 := @Iff.mp _ (Tropic.Cmp q5 (Scale.R.val p) q6⁻¹ (Tropic.Step.one q5)) (@RTrop.grow G p ((Tray.share (tray s))⁻¹) 1) (thick s)
                have q11 := @And.intro (0 ≤ q2) (Grow (Scale.R.val p) q2 1) (Classical.byContradiction q9) q10
                have q12 := fun (q1 : ¬(0 ≤ q2 ∧ Grow (Scale.R.val p) q2 1)) => q1 q11
                exact Classical.byContradiction q12)
  len := by
    intro a _ x
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 := Scale.R.val (Cut.dim qi1)
     let q3 := Tray.share (tray s)
     let q4 := Scale.R.val (Cut.dim a)
     let q5 := Scale.R.val q3⁻¹ * q4
     have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
     let q9 := Tropic.Step.one q8
     let q10 := Scale.R.val (Cut.dim (Tray.down (tray s) a))
     let q11 := q10 - q2
     have q13 := fun (q6 : Tropic.Cmp q8 (Scale.R.val p) q9 q11) => Iff.mp (@Iff.refl _) (wall_dim (@And.right _ _ x)) (@Iff.mpr _ _ (@RTrop.grow G p _ _) q6)
     let q16 := Scale.R.val q3
     let q17 := q2 - q5
     let q18 := max q17 0
     let q19 := Tropic.Op.mul q8 q16 q18
     let q20 := Tropic.Op.mul q8 q16 q11
     let q22 := Tropic.Step.zero q8
     have q23 := Iff.mp (@RTrop.lt G 0 q3) (@Tray.share_pos G κ C E (tray s))
     let q24 := q16⁻¹
     have q28 := fun (q21 : Tropic.Good q8 false false q16) => have q25 := (Iff.mpr (Tropic.Step.inv_good q8 q16 q24 rfl false false) q21 :); have q26 := (Iff.mp (Tropic.Step.inv_good q8 q16 q24 rfl true true)
       (Tropic.Step.of_zero q8 q24 true q25) :); (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q16) (¬Tropic.Good q8 true true q16) (Tropic.Op.ltNot q8 q22 q16) q23 q26 :)
     have q31 := Tropic.Step.cmp_link q8 (Scale.v G) q16 q9 (Tropic.X.G.upper _ _ _ (XRTrop.val G q3) rfl) q28
     have q35 := fun (q33 : ¬Tropic.Good q8 true false q24) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q16) (¬Tropic.Good q8 true true q16) (Tropic.Op.ltNot q8 q22 q16) q23 (@Iff.mp _ _
       (Tropic.Step.inv_good q8 q16 q24 rfl true true) (@Tropic.Step.sign_cover q8 q24 q33))
     have q36 := Iff.mp (Tropic.Step.inv_good q8 q16 q24 rfl true false) (Classical.byContradiction q35)
     let q39 := Tropic.Step.two q8
     let q40 := Tropic.Op.sub q8 q18 q22
     let q41 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q18 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
     let q42 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q41
     have q43 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) q42
     have q44 := Tropic.X.NF.sub _ _ _ _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) _ (Tropic.Op.subRow q8 q18 q22) (Tropic.X.NF.atom q8 q18) (@Eq.refl (Hy ℝ) q22) q43
     have q48 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q41 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q50 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q41 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q56 := q16 * q10
     let q57 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
     have q58 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) q57
     have q59 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) q16 _ _ _ 1 q58
     have q60 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q59 (@Eq.refl Bool true)
     let q61 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
     let q62 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q61
     let q63 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q57
     let q64 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q16 (nat_lit 1) q57
     let q65 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q64
     have q66 := Tropic.X.NF.mul q8 q16 q10 q56 q62 q63 q65 (@Eq.refl (Hy ℝ) q56) (Tropic.X.NF.atom q8 q16) (Tropic.X.NF.atom q8 q10) q60
     let q67 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q4 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
     have q68 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q67 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q69 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) q65
     have q70 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q68 q69
     have q71 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q56 q4) q66 (Tropic.X.NF.atom q8 q4) q70
     have q72 := @Iff.mp (Scale.R.val (q3 * Cut.dim (Tray.down (tray s) a)) ≤ q4) (Tropic.Good q8 true true (Tropic.Op.sub q8 q56 q4)) (Tropic.Op.leSub q8 q56 q4) (@Iff.mp _ _ (@RTrop.le G _ _) (@Tray.dim_down G κ C E _ a))
     have q73 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q64 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q74 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8))
     let q75 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q67
     let q76 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q64
     let q77 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q67
     have q78 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q8) q65 q75 q76 q77 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q73 q68 q74
     have q79 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q19 _ _ _ q71 q72) q78
     have q80 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) q67
     have q81 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) q24 _ _ _ 1 q80
     have q82 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q81 rfl
     let q83 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
     let q84 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q83
     let q85 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q24 (nat_lit 1) q67
     let q86 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q85
     have q87 := Tropic.X.NF.mul q8 q24 q4 q5 q84 q77 q86 (@Eq.refl (Hy ℝ) q5) (Tropic.X.NF.atom q8 q24) (Tropic.X.NF.atom q8 q4) q82
     have q88 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q85 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q89 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
     have q90 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q89)
     have q91 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q88 q90
     have q92 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q2 q5) (Tropic.X.NF.atom q8 q2) q87 q91
     have q93 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q89 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q94 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q85 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q95 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) q42
     have q96 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q8) q86 q42 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q85) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q42 q94 q95
     have q97 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q96 q93 q43
     have q98 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q18 q17) (Tropic.X.NF.atom q8 q18) q92 q97
     have q99 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) q85
     have q100 := @Cash.Proof.preL (Hy ℝ) (Tropic.X.NF.setup q8) q16 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)) q85 q85 1 q99
     have q101 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q100 (@Eq.refl Bool true)
     have q102 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) q41
     have q103 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) q16 _ _ _ 1 q102
     have q104 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q103 rfl
     let q105 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q16 (nat_lit 1) q85
     let q106 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q105
     let q107 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q16 (nat_lit 1) q41
     let q108 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q107
     have q109 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q106 q108
     have q110 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q101 q104 q109
     have q111 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q8) q61
     have q112 := @Cash.Proof.preR _ (Tropic.X.NF.setup q8) q2 _ _ _ 1 q111
     have q113 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q112 rfl
     let q114 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q2 (nat_lit 1) q61
     let q115 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q114
     have q116 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q106 q108) q115
     have q117 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q110 q113 q116
     let q118 := Tropic.Op.sub q8 q18 q17
     let q119 := Tropic.Op.mul q8 q16 q118
     have q120 := Tropic.X.NF.mul _ q16 _ q119 _ _ _ rfl (Tropic.X.NF.atom q8 q16) q98 q117
     have q126 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q114 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q127 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q105 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q128 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q107 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q129 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q105
     let q130 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q107
     have q131 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q8) q106 q108 q129 q130 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q127 q128 q74
     have q132 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q131 q126 q74
     let q133 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q129 q130
     have q134 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q76 q133
     let q135 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q76 q133
     let q136 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q114
     have q137 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q135 q136
     have q138 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q134 q137
     have q139 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q135 q136) q77
     have q140 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q138 q139
     have q142 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) q63
     have q143 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q93 q142
     have q144 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q10 q2) (Tropic.X.NF.atom q8 q10) (Tropic.X.NF.atom q8 q2) q143
     have q145 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q65 q115
     let q146 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q65 q115
     have q147 := @Cash.Proof.mulR (Hy ℝ) (Tropic.X.NF.setup q8) q63 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q89) q62 q65 q115 q146 q60 q113 q145
     have q148 := Tropic.X.NF.mul q8 q16 q11 q20 q62 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q63 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q89)) q146 (@Eq.refl (Hy ℝ) q20) (Tropic.X.NF.atom q8 q16) q144 q147
     let q149 := Tropic.Op.mul q8 q16 q24
     have q150 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) q83
     have q151 := @Cash.Proof.preL (Hy ℝ) (Tropic.X.NF.setup q8) q16 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)) q83 q83 1 q150
     have q152 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q151 (@Eq.refl Bool true)
     let q153 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q16 (nat_lit 1) q83)
     have q154 := Tropic.X.NF.mul q8 q16 q24 q149 q62 q84 q153 (@Eq.refl (Hy ℝ) q149) (Tropic.X.NF.atom q8 q16) (Tropic.X.NF.atom q8 q24) q152
     have q155 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q156 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) q153
     have q157 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) q153 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩)
       (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q153 q155 q156
     have q158 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q149 q9) q154 (Tropic.X.NF.one q8) q157
     let q159 := Tropic.Op.mul q8 (Tropic.Op.sub q8 q149 q9) q77
     have q160 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q80 rfl
     have q161 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q8) q75 q106
     have q162 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) q16 _ _ _ 1 q81
     have q163 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q162 (@Eq.refl Bool true)
     have q164 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q160 q163 q161
     have q165 := Tropic.X.NF.mul _ _ _ _ _ _ _ (@Eq.refl (Hy ℝ) q159) q158 (@Eq.refl (Hy ℝ) q77) q164
     have q166 := Tropic.Step.of_zero _ q159 false (Tropic.X.clearEq q8 q16 q24 q77 rfl q28)
     have q167 := Tropic.X.D.good q8 true q19 false q159 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q106 q75) q165 q166
     have q168 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q65 q106
     let q169 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q65 q106
     have q170 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q169 q115
     have q171 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q168 q170
     have q172 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q169 q115) q75
     have q173 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q171 q172
     have q175 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q64 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q176 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q105 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q177 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) q130
     have q178 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q8) q129 q130 q106 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q130 q176 q177
     have q179 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q8) q76 q133 q65 q106 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q130 q130 q175 q178 q177
     have q180 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q114 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q181 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) q130
     have q182 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q8) q135 q136 q169 q115 q130 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q130 q179 q180 q181
     have q183 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q67 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q184 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q182 q183 q181
     have q185 := Tropic.X.NF.mul _ q16 q18 q19 _ _ _ rfl (Tropic.X.NF.atom q8 q16) (Tropic.X.NF.atom q8 q18) q104
     have q186 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q107 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q193 : (Tropic.Basis q8) := { base := 13, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q11) (Tropic.fork q8 1 (fun h => q9) fun h => q18)) (Tropic.fork q8 3 (fun h => q16) (Tropic.fork q8 4 (fun h => q20) fun h => q19)) }
     have q201 := Tropic.checked q8 q193 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))))) 13 rfl rfl
     have q203 := fun (q1 : ¬AlmostLE (Scale.R.val p) q2 q5) => have q30 := (fun (q29 : ¬Tropic.Cmp q8 (Scale.R.val p) q9 q18) => q1 (@Iff.mpr _ _ (@Iff.refl _) q29) :); have q32 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q30) q31 :); have q47 := (fun (q38 : ¬Tropic.Cmp q8 q39 q18 q40) => have q45 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q44 q38) (Tropic.X.NF.atom q8 q18) :);
       (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30) q31 q45 :) :); have q54 := (fun (q37 : ¬Tropic.Good q8 true false q18) => have q49 := (Tropic.X.D.good q8 true q40 true q18 q42 (Tropic.X.NF.atom q8 q18)
       (Tropic.Step.sign_cover _ _ q37) :); have q51 := (Tropic.X.D.negate q8 true q40 q42 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q41) q49 q50 :); have q52 := (Tropic.Step.sign_zero _ q40 (Tropic.Op.maxY q8 q17 q22)
       (Tropic.X.D.doneNeg _ _ _ _ _ q51 q44 q48) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q47) q32 q52 :) :); have q55 := (Tropic.Step.prod_sign _ _ _ q19 rfl _ _ q36 (Classical.byContradiction q54) :);
       have q123 := (fun (q121 : ¬Tropic.Good q8 false false q118) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q47) q32 (Tropic.Op.maxComp q8 q17 q22 q121) :); have q124 := (Tropic.Step.prod_right _ q16 _ q119 rfl
       (Classical.byContradiction q123) :); have q125 := (Tropic.X.D.good _ _ q19 _ _ _ q120 (Tropic.Step.of_zero _ _ true q124) :); have q141 := (Tropic.X.D.plus _ _ _ _ _ _ q79 (Tropic.X.D.negate _ _ _ _ _ q125 q132) q140 :);
       have q189 := (fun (q15 : ¬Tropic.Promo q8 false q19 q20) => have q174 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q148 q15) q167 q173 :); have q187 := (Tropic.X.D.doneNeg q8 true q19 q130 q108
       (Tropic.X.D.plus _ _ _ _ _ _ q141 q174 q184) q185 q186 :); (Tropic.Step.prod_nz q8 q16 q18 q19 (@Eq.refl (Hy ℝ) q19) q28 q32 (Tropic.Step.sign_zero _ _ q55 q187) :) :); have q190 := (Tropic.Step.promo_cmp _ _ _ _
       (Classical.byContradiction q189) :); have q192 := (fun (q14 : Tropic.Good q8 false false q11) => Tropic.Step.cmp_link _ q39 _ _ q190 (Tropic.Step.prod_nz q8 q16 q18 q19 rfl q28 q32) (Tropic.Step.prod_right q8 q16 q11 q20 rfl q14) :);
       have q194 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q193 1 q9 13 rfl rfl) _ _ (Tropic.spot_intro q8 q193 2 q18 13 rfl rfl) (Classical.byContradiction q30) q31 (Tropic.Mag.rootMark q8 (Scale.R.val p)) :);
       have q195 := (Tropic.Step.cmp_link _ q39 _ _ q190 (Tropic.Step.prod_nz q8 q16 q18 q19 rfl q28 q32) :); have q196 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q193 3 q16 13 rfl rfl) _ _
       (Tropic.spot_intro q8 q193 0 q11 13 rfl rfl) _ _ (Tropic.spot_intro q8 q193 4 q20 13 rfl rfl) (@Eq.refl (Hy ℝ) q20) q195 :); have q197 := (Tropic.Mag.ofUnit q8 q193 (Scale.R.val p) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) q196 :); have q198 := (Tropic.Mag.ofUnit _ _ (Scale.R.val p) _ (@Tropic.Mag.negUnit q8 q193 _
       (@Tropic.Mag.ofMul q8 q193 q16 _ (Tropic.spot_intro q8 q193 3 q16 13 rfl rfl) q18 _ (Tropic.spot_intro q8 q193 2 q18 13 rfl rfl) q19 _ (@Tropic.spot_intro q8 q193 5 q19 13 (@Eq.refl (Hy ℝ) q19) rfl) (@Eq.refl (Hy ℝ) q19)
       (Tropic.Step.prod_nz q8 q16 q18 q19 rfl q28 q32))) :); have q199 := (Tropic.Mag.weak _ _ _ q39 _ _ (Tropic.spot_intro q8 q193 5 q19 13 rfl rfl) _ _ (Tropic.spot_intro q8 q193 4 q20 13 rfl rfl) q190
       (Tropic.Step.prod_nz q8 q16 q18 q19 rfl q28 q32) (Tropic.Mag.twoMark q8 (Scale.R.val p)) :); have q200 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q194 _ q197) _ (Tropic.Mag.plus _ _ _ _ q198 _ q199) :);
       have q202 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q193 0 q11 13 rfl rfl) _ _ (Tropic.spot_intro q8 q193 1 q9 13 rfl rfl) q13 q192 _ q200 q201 :); (Tropic.Mag.finish _ _ q202 :)
     exact Classical.byContradiction q203)

theorem linked (x : F.Wave X X') : s.cable.Wire X (s.tray.see X) :=
  ⟨x.fst,s.tray.whole x.fst,fun t => ⟨fun k => x.split s.wave t k,rfl⟩⟩

theorem twin (x : F.Wave X X') : s.cable.Twin F X X' (s.tray.see X) (s.tray.see X') :=
  ⟨x,s.linked x,s.linked x.symm⟩

set_option maxHeartbeats 4000000 in
theorem energy (x : F.Wave X X') :
    (s.tray.see X).energy ≤ₐ[p] s.tray.share⁻¹ * X.energy := by
  let f : Curve G := ⟨fun t => t,fun _ _ e => e,fun _ e => e,by exact fun I => plot_fun fun J r x a => ‹Plot x›⟩
  have h := (s.twin x).energy (f:=f) (g:=f) rfl (fun _ e => e)
  have eq {D : Lab C} (Z : D.Ray) : Z.bend f = Z := by
    (suffices q0 : ∀ (w : NSA.Obj.El D.Ω), Flag.rescore (Z.val w) f.run f.mono f.mod f.legal = Z.val w from (by
        set_option backward.isDefEq.respectTransparency false in
        have q1 := @id (∀ (w : NSA.Obj.El D.Ω), (Ray.bend Z f).val w = Z.val w) q0
        exact Ray.pilot_eq _ _ q1)); intro w; (suffices q0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → f.run x = x from (by
                                                  set_option backward.isDefEq.respectTransparency false in
                                                  have q1 := @Stage.Eval.x G κ C (D.V w) (Z.val w) (Z.val w) (stageOf (Z.val w) (Z.val w))
                                                  have q2 := Stage.Eval.rescore q1 _ (@Curve.mono G f) (@Curve.mod G f) (@Curve.legal G f)
                                                  exact Stage.finish _ (Stage.Two.goal (Stage.Eval.eq_iff q2 q1)) q0)); intros; rfl
  rw [eq,eq] at h; (set_option backward.isDefEq.respectTransparency false in
                    let q3 := Ray.energy (Tray.see (tray s) X) - (Tray.share (tray s))⁻¹ * Ray.energy X
                    have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                    let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                    have q7 := fun (q2 : Grow p 1 (max q3 0)) => @Iff.mp _ (@Not (@Tropic.Cmp q5 (Scale.R.val p) (Tropic.Step.one q5) (@max (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val q3) (@Scale.R.val G 0)))) (@Iff.refl _) h (@Iff.mp _ _
                      (@RTrop.grow G p _ _) q2)
                    have q8 := fun (q1 : ¬AlmostLE p (Ray.energy (Tray.see (tray s) X)) ((Tray.share (tray s))⁻¹ * Ray.energy X)) => q1 (Iff.mpr (@Iff.refl _) q7)
                    exact Classical.byContradiction q8)

end Slice

theorem Bay.Beam.d2 {Y Y' : E.Ray} (x : F.Cal X) (y : F.Beam Y Y') :
    X.d2 Y =ₐ[p] (X + Y').energy := by
  rw [Ray.d2_formula,Ray.energy_add]; (set_option backward.isDefEq.respectTransparency false in
                                       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                       let q3 := 2 * Ray.pair X Y
                                       let q4 := Ray.energy X + Ray.energy Y - q3
                                       let q5 := Ray.energy X + Ray.energy Y'
                                       let q6 := 2 * Ray.pair X Y'
                                       let q7 := q5 + q6
                                       have q9 := @Scale.instIsStrictOrderedRingR G
                                       let q10 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 }
                                       let q11 := Tropic.Step.two q10
                                       let q12 := q4 - q7
                                       let q13 := Ray.pair X Y + Ray.pair X Y' - 0
                                       have q14 := Tropic.Op.scaleMul q10 2 (Ray.pair X Y) q3 1 2 rfl (Tropic.Op.castRow q10 2)
                                       let q15 := Tropic.Step.one q10
                                       let q16 := Ray.energy Y - Ray.energy Y'
                                       let q17 := Tropic.Step.zero q10
                                       let q18 : (Tropic.Basis q10) := { base := 43, env := Tropic.fork q10 7 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q13) fun h => q15) (Tropic.fork q10 2 (fun h => q12) fun h =>
                                                                           Ray.energy X)) (Tropic.fork q10 5 (Tropic.fork q10 4 (fun h => Ray.energy Y) fun h => Ray.energy X + Ray.energy Y) (Tropic.fork q10 6 (fun h => q3) fun h =>
                                                                           Ray.pair X Y))) (Tropic.fork q10 11 (Tropic.fork q10 9 (Tropic.fork q10 8 (fun h => q4) fun h => Ray.energy Y') (Tropic.fork q10 10 (fun h => q5) fun h => q6))
                                         (Tropic.fork q10 13 (Tropic.fork q10 12 (fun h => Ray.pair X Y') fun h => q7) (Tropic.fork q10 14 (fun h => q16) (Tropic.fork q10 15 (fun h => Ray.pair X Y + Ray.pair X Y') fun h => q17)))) }
                                       have q19 := Tropic.spot_intro q10 q18 7 (Ray.pair X Y) 43 rfl rfl
                                       have q20 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q10 q18 6 q3 43 rfl rfl) _ _ q19 _ _ q14
                                       have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 _ _ (@Tropic.Lin.radd q10 _ _ _ (@Tropic.spot_intro q10 _ 3 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q10 _ 4 _ 43 rfl rfl) _ _
                                         (@Tropic.spot_intro q10 _ 5 _ 43 rfl rfl) rfl)) _ (Tropic.Lin.rzNeg _ _ _ q20)
                                       have q22 := Tropic.spot_intro q10 q18 5 (Ray.energy X + Ray.energy Y) 43 rfl rfl
                                       have q23 := Tropic.Op.subRow q10 (Ray.energy X + Ray.energy Y) q3
                                       have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q18 8 q4 43 rfl rfl) _ _ (Tropic.spot_intro q10 q18 6 q3 43 rfl rfl) _ _ q22 q23
                                       have q25 := Tropic.spot_intro q10 q18 3 (Ray.energy X) 43 rfl rfl
                                       have q26 := Tropic.spot_intro q10 q18 9 (Ray.energy Y') 43 rfl rfl
                                       have q27 := Tropic.Lin.radd _ _ _ _ q25 _ _ q26 _ _ (Tropic.spot_intro q10 q18 10 q5 43 rfl rfl) (@Eq.refl (Scale.R G) q5)
                                       have q28 := Tropic.spot_intro q10 q18 12 (Ray.pair X Y') 43 rfl rfl
                                       have q29 := Tropic.Op.scaleMul q10 2 (Ray.pair X Y') q6 1 2 rfl (Tropic.Op.castRow q10 2)
                                       have q30 := Tropic.Lin.rscale q10 q18 q6 (Tropic.Pack.spot (Nat.pow 43 11)) (Tropic.spot_intro q10 q18 11 q6 43 rfl rfl) (Ray.pair X Y') (Tropic.Pack.spot (Nat.pow 43 12)) q28 1 2 q29
                                       have q31 := Tropic.Lin.rzNeg q10 q18 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 12)) 2))) q30
                                       have q32 := Tropic.Lin.rzPlus _ _ _ q24 _ (Tropic.Lin.rzPlus _ _ _ q27 _ q31)
                                       have q33 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q10 q18 _ (@Tropic.Lin.radd q10 q18 _ _ q19 _ _ q28 _ _ (@Tropic.spot_intro q10 q18 15 _ 43 rfl rfl) rfl)) 2
                                       have q34 := Tropic.Lin.rzPlus _ _ _ q33 _ (@Tropic.Lin.rzTimes q10 q18 _ (@Tropic.Lin.radd q10 q18 q13 _ (@Tropic.spot_intro q10 q18 0 q13 43 rfl rfl) q17 _
                                         (@Tropic.spot_intro q10 q18 16 q17 43 rfl rfl) _ _ (@Tropic.spot_intro q10 q18 15 _ 43 rfl rfl) (@Tropic.Op.subRow q10 _ q17)) 2)
                                       have q35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q18 _ (@Tropic.Lin.radd q10 q18 q16 _ (@Tropic.spot_intro q10 q18 14 q16 43 rfl rfl) _ _ q26 _ _ (@Tropic.spot_intro q10 q18 4 _ 43 rfl rfl)
                                         (@Tropic.Op.subRow q10 _ _))) _ q34
                                       have q36 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q10 q18 _ (@Tropic.Lin.radd q10 q18 q5 _ (Tropic.spot_intro q10 q18 10 q5 43 rfl rfl) q6 _ (Tropic.spot_intro q10 q18 11 q6 43 rfl rfl) q7 _
                                         (@Tropic.spot_intro q10 q18 13 q7 43 rfl rfl) rfl) _ (@Tropic.Lin.radd q10 q18 q12 _ (@Tropic.spot_intro q10 q18 2 q12 43 rfl rfl) q7 _ (@Tropic.spot_intro q10 q18 13 q7 43 rfl rfl) q4 _
                                         (Tropic.spot_intro q10 q18 8 q4 43 rfl rfl) (@Tropic.Op.subRow q10 q4 q7))) _ q35
                                       have q37 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q21 _ q32) _ q36
                                       have q38 := Tropic.Lin.ofGood _ _ false q12 true _ _ (Tropic.spot_intro q10 q18 16 q17 43 rfl rfl) (@Eq.refl (Scale.R G) q17)
                                       have q39 := Tropic.Lin.times q10 q18 false q12 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 16))) q38 2
                                       have q40 := Tropic.Lin.ofZero _ _ false q12 _ q37
                                       have q44 := @Iff.mp _ (¬Tropic.Cmp q10 p q15 q13) (@Iff.refl _) (splits y x)
                                       have q46 := @Iff.mp _ (¬Tropic.Cmp q10 p q15 q16) (@Iff.refl _) (Ray.Opp.energy (opp y))
                                       have q49 := Tropic.checked q10 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 14)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.spot (Nat.pow 43 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 14)) (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 43 2)))))) 43 rfl rfl
                                       have q61 := Tropic.checked q10 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.spot (Nat.pow 43 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 43 2)))))) 43 rfl rfl
                                       have q63 := fun (q1 : ¬AlmostEq p q4 q7) => have q43 := (fun (q42 : ¬Tropic.Cmp q10 p q15 q12) => q1 (@Iff.mpr _ _ (@Iff.refl _) q42) :); have q45 := (Tropic.Step.cmp_link _ _ _ _
                                         (Classical.byContradiction q43) (Tropic.Step.cmp_z _ _ _ _ q44) :); have q47 := (Tropic.Mag.weak q10 q18 p p q15 (Tropic.Pack.spot (Nat.pow 43 1)) (Tropic.spot_intro q10 q18 1 q15 43 rfl rfl) q12
                                         (Tropic.Pack.spot (Nat.pow 43 2)) (Tropic.spot_intro q10 q18 2 q12 43 rfl rfl) (Classical.byContradiction q43) (Tropic.Step.cmp_z _ _ _ _ q44) (Tropic.Mag.rootMark q10 p) :); have q51 := (fun
                                         (q41 : Tropic.Cmp q10 q11 q12 q16) => have q48 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q18 2 q12 43 rfl rfl) _ _ (Tropic.spot_intro q10 q18 14 q16 43 rfl rfl) q41 q45
                                         (Tropic.Mag.twoMark q10 p) :); have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q18 14 q16 43 rfl rfl) _ _ (Tropic.spot_intro q10 q18 1 q15 43 rfl rfl) q46
                                         (Tropic.Step.cmp_link _ _ _ _ q41 q45) _ (Tropic.Mag.plus _ _ _ _ q47 _ q48) q49 :); (Tropic.Mag.finish _ _ q50 :) :); have q52 := (Tropic.Lin.ofSmall q10 q18 false q12 false q16 (Tropic.Pack.spot
                                         (Nat.pow 43 14)) (Tropic.spot_intro q10 q18 14 q16 43 rfl rfl) q51 :); have q58 := (fun (q8 : ¬Tropic.Cmp q10 q11 q12 q13) => have q53 := (Tropic.Lin.ofSmall q10 q18 false q12 true q13
                                         (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.spot_intro q10 q18 0 q13 43 rfl rfl) q8 :); have q54 := (Tropic.Lin.times q10 q18 false q12 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0))) q53 2 :);
                                         have q55 := (Tropic.Lin.plus q10 q18 false q12 (Tropic.Pack.spot (Nat.pow 43 14)) q52 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0))) 2) q54 :);
                                         have q56 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q40 _ q39) _ q55 :); (Tropic.Lin.finish q10 q18 false q12 false (Tropic.Pack.spot (Nat.pow 43 2))
                                         (@Tropic.spot_intro q10 _ 2 q12 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Pack.spot (Nat.pow 43 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                         (Nat.pow 43 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 7)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 8))
                                         (Tropic.Pack.spot (Nat.pow 43 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Pack.spot
                                         (Nat.pow 43 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 11)) 1) (Tropic.Pack.swap
                                         (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 12)) 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 10)) (Tropic.Pack.spot
                                         (Nat.pow 43 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 13)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 2)) (Tropic.Pack.spot (Nat.pow 43 13))) (Tropic.Pack.swap
                                         (Tropic.Pack.spot (Nat.pow 43 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 14)) (Tropic.Pack.spot (Nat.pow 43 9))) (Tropic.Pack.swap
                                         (Tropic.Pack.spot (Nat.pow 43 4))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.Pack.spot (Nat.pow 43 12)))
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 15))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.spot (Nat.pow 43 16)))
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 15)))) 2))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 16))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 14))
                                         (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0))) 2))) q56 0 (@Tropic.checked q10 q18 _ 43 rfl rfl) q45 :) :); have q59 := (Tropic.Step.cmp_link _ _ _ _
                                         (Classical.byContradiction q58) q45 :); have q60 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q18 2 q12 43 rfl rfl) _ _ (Tropic.spot_intro q10 q18 0 q13 43 rfl rfl)
                                         (Classical.byContradiction q58) q45 (Tropic.Mag.twoMark q10 p) :); have q62 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q18 0 q13 43 rfl rfl) _ _
                                         (Tropic.spot_intro q10 q18 1 q15 43 rfl rfl) q44 q59 _ (Tropic.Mag.plus _ _ _ _ q47 _ q60) q61 :); (Tropic.Mag.finish _ _ q62 :)
                                       exact Classical.byContradiction q63)

namespace Slice
variable (s : Slice F R R' i j)

theorem d2 (x : F.Wave X X') (y : F.Wave Y Y') :
    (s.tray.see X).d2 (s.tray.see Y) ≤ₐ[p] s.tray.share⁻¹ * X.d2 Y := by
  have z := s.twin (x.add y.symm)
  have e := ((s.twin x).add (s.twin y).symm z (.refl _)).symm.energy z.fst.dst.mild
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := tray s
   let q3 := Ray.d2 (Tray.see q2 X) (Tray.see q2 Y)
   let q4 := (Tray.share q2)⁻¹
   let q5 := q4 * Ray.d2 X Y
   have q6 := Bay.Beam.d2 (Bay.Beam.fst (Bay.Wave.beam x)) (Bay.Wave.beam y)
   have q7 := @Scale.instIsStrictOrderedRingR G
   let q8 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q7 }
   let q9 := Tropic.Step.one q8
   let q10 := Ray.energy (X + Y')
   let q11 := Ray.d2 X Y - q10
   have q12 := @Iff.mp _ (¬Tropic.Cmp q8 p q9 q11) (@Iff.refl _) q6
   let q15 := q3 - q5
   let q16 := max q15 0
   let q17 := Tropic.Op.mul q8 q4 q11
   let q19 := Tropic.Step.two q8
   let q20 := Tropic.Step.zero q8
   let q21 := Tropic.Op.sub q8 q16 q20
   have q24 := Bay.Beam.fst (Bay.Wave.beam (Cable.Twin.out (twin s x)))
   have q25 := Bay.Beam.d2 q24 (Bay.Wave.beam (Cable.Twin.out (twin s y)))
   let q26 := Ray.energy (Tray.see q2 X + Tray.see q2 Y')
   let q27 := q3 - q26
   have q28 := @Iff.mp _ (¬Tropic.Cmp q8 p q9 q27) (@Iff.refl _) q25
   let q29 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q8) q16 (nat_lit 1) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q8))
   let q30 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q29
   have q31 := @Cash.Proof.azr (Scale.R G) (Tropic.X.NF.setup q8) q30
   have q32 := Tropic.X.NF.sub _ _ _ _ _ (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q8)) _ (Tropic.Op.subRow q8 q16 q20) (Tropic.X.NF.atom q8 q16) (@Eq.refl (Scale.R G) q20) q31
   let q37 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q8) (Ray.d2 X Y) (nat_lit 1) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q8))
   have q38 := @Cash.Proof.epsL (Scale.R G) (Tropic.X.NF.setup q8) q37
   have q39 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) q4 _ _ _ 1 q38
   have q40 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q39 rfl
   let q41 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q8) q4 (nat_lit 1) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q8)))
   let q42 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q37
   let q43 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q8) q4 (nat_lit 1) q37
   let q44 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q43
   have q45 := Tropic.X.NF.mul q8 q4 (Ray.d2 X Y) q5 q41 q42 q44 (@Eq.refl (Scale.R G) q5) (Tropic.X.NF.atom q8 q4) (Tropic.X.NF.atom q8 (Ray.d2 X Y)) q40
   have q46 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q8) q43 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q47 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q8) q3 (nat_lit 1) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q8))
   let q48 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q47
   have q49 := @Cash.Proof.azr (Scale.R G) (Tropic.X.NF.setup q8) q48
   have q50 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q46 q49
   have q51 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q3 q5) (Tropic.X.NF.atom q8 q3) q45 q50
   have q52 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q8) q47 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q53 := @Cash.Proof.azl (Scale.R G) (Tropic.X.NF.setup q8) q30
   have q54 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q8) q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q55 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q43
   have q56 := @Cash.Proof.left0 (Scale.R G) (Tropic.X.NF.setup q8) q44 q30 q55 (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q8)) q30 q54 q53
   have q57 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q52 q56 q53
   have q58 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q16 q15) (Tropic.X.NF.atom q8 q16) q51 q57
   have q63 := @Cash.Proof.azl (Scale.R G) (Tropic.X.NF.setup q8) (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q8))
   have q64 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q8) q29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q65 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q29
   have q66 := @Cash.Proof.both (Scale.R G) (Tropic.X.NF.setup q8) q44 q30 q55 q65 (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q8)) (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q8)) (@Cash.Proof.z (Scale.R G)
     (Tropic.X.NF.setup q8)) q54 q64 q63
   have q67 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q52 q66 q63
   let q70 := Ray.energy (Tray.see q2 (X + Y'))
   let q71 := q4 * q10
   let q72 := q70 - q71
   let q73 := max q72 0
   have q74 := @Iff.mp _ (¬Tropic.Cmp q8 p q9 q73) (@Iff.refl _) (energy s (Bay.Wave.add x (Bay.Wave.symm y)))
   let q75 := q70 - q26
   let q76 : (Tropic.Basis q8) := { base := 13, env := Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q11) fun h => q9) (Tropic.fork q8 2 (fun h => q16) fun h => q4)) (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q17)
     fun h => q73) (Tropic.fork q8 6 (fun h => q75) fun h => q27)) }
   have q79 := Tropic.checked q8 q76 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))) 13 rfl rfl
   let q82 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q8) q73 (nat_lit 1) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q8))
   let q83 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q82
   have q85 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q8) q82 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q86 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q82
   let q87 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q8) q10 (nat_lit 1) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q8))
   have q88 := @Cash.Proof.epsL (Scale.R G) (Tropic.X.NF.setup q8) q87
   have q89 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) q4 _ _ _ 1 q88
   have q90 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q89 rfl
   let q91 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q8) q4 (nat_lit 1) q87
   let q92 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q91
   have q93 := Tropic.X.NF.mul q8 q4 q10 q71 q41 (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q87) q92 (@Eq.refl (Scale.R G) q71) (Tropic.X.NF.atom q8 q4) (Tropic.X.NF.atom q8 q10) q90
   have q94 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q8) q91 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q95 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q8) q70 (nat_lit 1) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q8))
   let q96 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q95
   have q97 := @Cash.Proof.azl (Scale.R G) (Tropic.X.NF.setup q8) q96
   have q98 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q94 q97
   have q99 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q70 q71) (Tropic.X.NF.atom q8 q70) q93 q98
   have q100 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q8) q95 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q101 := @Cash.Proof.azr (Scale.R G) (Tropic.X.NF.setup q8) q83
   have q102 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q8) q91 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q103 := @Cash.Proof.azl (Scale.R G) (Tropic.X.NF.setup q8) q83
   let q104 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q91
   have q105 := @Cash.Proof.left0 (Scale.R G) (Tropic.X.NF.setup q8) q92 q83 q104 (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q8)) q83 q102 q103
   have q106 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q105 q100 q101
   have q107 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q73 q72) (Tropic.X.NF.atom q8 q73) q99 q106
   have q108 := Tropic.X.D.good _ true q16 false _ _ q107 (Tropic.Op.maxX q8 q72 q20)
   have q109 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q8) q82 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q110 := @Cash.Proof.azr (Scale.R G) (Tropic.X.NF.setup q8) q92
   have q111 := @Cash.Proof.right1 (Scale.R G) (Tropic.X.NF.setup q8) q92 q83 q86 (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q8)) q92 q109 q110
   let q112 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q95
   have q113 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q8) q92 q112
   have q114 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q111 q113
   have q116 := @Cash.Proof.ajs (Scale.R G) (Tropic.X.NF.setup q8) q48 q92
   have q117 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q8) q55 q112
   let q118 := @Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q8) q55 q112
   have q119 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q8) q118 q65
   have q120 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q117 q119
   have q121 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q8) q92 q48) (@Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q8) q118 q65)
   have q122 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q116 q120 q121
   let q127 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q8) q26 (nat_lit 1) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q8))
   have q128 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q8) q127 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q129 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q128 q97
   have q130 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q70 q26) (Tropic.X.NF.atom q8 q70) (Tropic.X.NF.atom q8 q26) q129
   let q131 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q127
   have q137 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q128 q49
   have q138 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q3 q26) (Tropic.X.NF.atom q8 q3) (Tropic.X.NF.atom q8 q26) q137
   have q140 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q8) q47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q141 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q47
   let q142 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q127
   have q143 := @Cash.Proof.both (Scale.R G) (Tropic.X.NF.setup q8) q48 q131 q141 q142 (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q8)) (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q8)) (@Cash.Proof.z (Scale.R G)
     (Tropic.X.NF.setup q8)) q140 q128 q63
   have q144 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q8) q87 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q145 := @Cash.Proof.azr (Scale.R G) (Tropic.X.NF.setup q8) q42
   have q146 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q144 q145
   have q147 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 (Ray.d2 X Y) q10) (Tropic.X.NF.atom q8 (Ray.d2 X Y)) (Tropic.X.NF.atom q8 q10) q146
   have q148 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q89 rfl
   have q149 := @Cash.Proof.ajs (Scale.R G) (Tropic.X.NF.setup q8) q44 q104
   let q150 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q87
   let q151 := @Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q8) q104 q44
   have q152 := @Cash.Proof.mulR (Scale.R G) (Tropic.X.NF.setup q8) q42 q150 q41 q44 q104 q151 q40 q148 q149
   have q153 := Tropic.X.NF.mul q8 q4 q11 q17 q41 (@Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q8) q42 q150) q151 (@Eq.refl (Scale.R G) q17) (Tropic.X.NF.atom q8 q4) q147 q152
   have q154 := @Cash.Proof.ajs (Scale.R G) (Tropic.X.NF.setup q8) q141 q104
   have q155 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q8) q142 q44
   let q156 := @Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q8) q104 q141
   let q157 := @Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q8) q142 q44
   have q158 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q8) q156 q157
   have q159 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q154 q155 q158
   have q161 := @Cash.Proof.azl (Scale.R G) (Tropic.X.NF.setup q8) q44
   have q162 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q128 q161
   have q163 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q8) q44 q96
   let q164 := @Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q8) q44 q96
   have q165 := @Cash.Proof.left0 (Scale.R G) (Tropic.X.NF.setup q8) q131 q96 q157 q44 q164 q162 q163
   have q166 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q8) q156 q164
   have q167 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q165 q166
   have q168 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q102 q140 q63
   have q169 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q46 q100 q63
   have q170 := @Cash.Proof.azl (Scale.R G) (Tropic.X.NF.setup q8) q65
   have q171 := @Cash.Proof.left0 (Scale.R G) (Tropic.X.NF.setup q8) q118 q65 q164 (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q8)) q65 q169 q170
   have q172 := @Cash.Proof.both (Scale.R G) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q8) q92 q48) (@Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q8) q118 q65) q156 q164 (@Cash.Proof.z (Scale.R G)
     (Tropic.X.NF.setup q8)) q65 q65 q168 q171 q170
   have q174 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q8) q29 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q184 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q76 1 q9 13 rfl rfl)
   have q185 := Tropic.Mag.ofUnit _ _ p _ (Tropic.Mag.negUnit _ _ _ q184)
   have q188 := fun (q186 : Tropic.Good q8 false false q4) => @Iff.mp (0 < Tray.share q2) (¬Tropic.Good q8 true true (Tray.share q2)) (Tropic.Op.ltNot q8 q20 (Tray.share q2)) (@Tray.share_pos G κ C E q2) (@Iff.mp _ _
     (@Tropic.Step.inv_good q8 _ q4 rfl _ _) (@Tropic.Step.of_zero q8 q4 _ q186))
   have q189 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q76 3 q4 13 rfl rfl) _ _ (Tropic.spot_intro q8 q76 1 q9 13 rfl rfl) (thick s) q188 (Tropic.Mag.rootMark q8 p)
   have q193 := Tropic.checked q8 q76 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 1))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))))) 13 rfl rfl
   have q195 := fun (q1 : ¬AlmostLE p q3 q5) => have q23 := (fun (q22 : ¬Tropic.Cmp q8 p q9 q16) => q1 (@Iff.mpr _ _ (@Iff.refl _) q22) :); have q35 := (fun (q18 : ¬Tropic.Cmp q8 q19 q16 q21) => have q33 := (Tropic.X.D.donePos _ _ _ _
     (Tropic.X.D.small _ false _ false _ _ q32 q18) (Tropic.X.NF.atom q8 q16) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q23) (Tropic.Step.cmp_z _ _ _ _ q28) q33 :) :); have q36 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q23) (Tropic.Step.cmp_z _ _ _ _ q28) :); have q61 := (fun (q59 : ¬Tropic.Good q8 false false (Tropic.Op.sub q8 q16 q15)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q35) q36
     (Tropic.Op.maxComp q8 q15 q20 q59) :); have q62 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q61) :); have q68 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q16 _ _ _ q58 q62) q67 :);
     have q77 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q76 1 q9 13 rfl rfl) _ _ (Tropic.spot_intro q8 q76 2 q16 13 rfl rfl) (Classical.byContradiction q23) (Tropic.Step.cmp_z _ _ _ _ q28) (Tropic.Mag.rootMark q8 p) :);
     have q81 := (fun (q69 : Tropic.Cmp q8 q19 q16 q73) => have q78 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q76 2 q16 13 rfl rfl) _ _ (Tropic.spot_intro q8 q76 5 q73 13 rfl rfl) q69 q36 (Tropic.Mag.twoMark q8 p) :);
     have q80 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q76 5 q73 13 rfl rfl) _ _ (Tropic.spot_intro q8 q76 1 q9 13 rfl rfl) q74 (Tropic.Step.cmp_link _ _ _ _ q69 q36) _ (Tropic.Mag.plus _ _ _ _ q77 _ q78) q79 :);
     (Tropic.Mag.finish _ _ q80 :) :); have q84 := (Tropic.X.D.small q8 true q16 true q73 q83 (@Tropic.X.NF.atom q8 _) q81 :); have q115 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate q8 true q16 q83 q86 q84 q85) q108 q114 :);
     have q126 := (fun (q123 : Tropic.Promo q8 false q16 q75) => have q124 := (Tropic.Step.cmp_link _ q19 _ _ (Tropic.Step.promo_cmp _ _ _ _ q123) q36 :); have q125 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q8 q76 6 q75 13 rfl rfl) _ _ (Tropic.spot_intro q8 q76 1 q9 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) e) q124 _ (@Tropic.Mag.plus q8 q76 p _ q77 _ (@Tropic.Mag.weak q8 q76 p q19 q16 _
     (Tropic.spot_intro q8 q76 2 q16 13 rfl rfl) q75 _ (Tropic.spot_intro q8 q76 6 q75 13 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q123) q36 (Tropic.Mag.twoMark q8 p))) (@Tropic.checked q8 q76 _ 13 rfl rfl) :);
     (Tropic.Mag.finish _ _ q125 :) :); have q132 := (Tropic.X.D.lack q8 q16 false q75 (@Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q8) q131 q96) q130 q126 :); have q136 := (fun (q133 : Tropic.Promo q8 true q16 q27) =>
     have q134 := (Tropic.Step.cmp_link _ q19 _ _ (Tropic.Step.promo_cmp _ _ _ _ q133) q36 :); have q135 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q76 7 q27 13 rfl rfl) _ _
     (Tropic.spot_intro q8 q76 1 q9 13 rfl rfl) q28 q134 _ (@Tropic.Mag.plus q8 q76 p _ q77 _ (@Tropic.Mag.weak q8 q76 p q19 q16 _ (Tropic.spot_intro q8 q76 2 q16 13 rfl rfl) q27 _ (Tropic.spot_intro q8 q76 7 q27 13 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q133) q36 (Tropic.Mag.twoMark q8 p))) (@Tropic.checked q8 q76 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q135 :) :); have q139 := (Tropic.X.D.lack q8 q16 true q27 (@Cash.Proof.node (Scale.R G)
     (Tropic.X.NF.setup q8) q48 q131) q138 q136 :); have q180 := (fun (q14 : ¬Tropic.Promo q8 false q16 q17) => have q160 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q139 q143) (Tropic.X.D.lack _ _ _ _ _ q153 q14) q159 :);
     have q173 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q68 q115 q122) (Tropic.X.D.plus _ _ _ _ _ _ q132 q160 q167) q172 :); have q175 := (Tropic.X.D.doneNeg q8 true q16 q65 q30 q173 (Tropic.X.NF.atom q8 q16) q174 :);
     have q176 := (Tropic.X.D.good _ _ q21 _ _ q30 (Tropic.X.NF.atom q8 q16) q175 :); have q177 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q176 q64) q32 q174 :); have q178 := (Tropic.Step.sign_zero _ q21
     (Tropic.Op.maxY q8 q15 q20) q177 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q35) q36 q178 :) :); have q181 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q180) :); have q183 := (fun
     (q13 : Tropic.Good q8 false false q11) => Tropic.Step.cmp_link _ q19 _ _ q181 q36 (Tropic.Step.prod_right q8 q4 q11 q17 rfl q13) :); have q190 := (Tropic.Mag.weak _ _ _ q19 _ _ (Tropic.spot_intro q8 q76 2 q16 13 rfl rfl) _ _
     (Tropic.spot_intro q8 q76 4 q17 13 rfl rfl) q181 q36 (Tropic.Mag.twoMark q8 p) :); have q191 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q76 p _ (@Tropic.Mag.ofMul q8 q76 q4 _ (Tropic.spot_intro q8 q76 3 q4 13 rfl rfl) q11 _
     (@Tropic.spot_intro q8 q76 0 q11 13 rfl rfl) q17 _ (@Tropic.spot_intro q8 q76 4 q17 13 (@Eq.refl (Scale.R G) q17) rfl) (@Eq.refl (Scale.R G) q17) (@Tropic.Step.cmp_link q8 q19 q16 q17 q181 q36))) _ q190 :);
     have q192 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q185 _ q77) _ (Tropic.Mag.plus _ _ _ _ q189 _ q191) :); have q194 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q76 0 q11 13 rfl rfl) _ _
     (Tropic.spot_intro q8 q76 1 q9 13 rfl rfl) q12 q183 _ q192 q193 :); (Tropic.Mag.finish _ _ q194 :)
   exact Classical.byContradiction q195)

theorem within (w : E.Ω) : (s.tray.see R w).Within i j := by
  rw [Tray.see_val]
  refine ⟨fun l => ?_, fun l => ?_⟩
  · rw [Sector.cut_see,← (s.tray.box w).up_inj, Sector.up_down,Sector.up_top,
      inf_eq_right.mpr, sup_eq_left.mpr (Sector.le _)]
    exact (R w).antitone l
  · rw [Sector.cut_see,← (s.tray.box w).up_inj,Sector.up_down',Sector.up_bot,
      sup_eq_right.mpr, inf_eq_left.mpr (Sector.le _)]
    exact (R w).antitone l.le

end Slice
end OAI.NumberTheory.RankCircuits.XTR.Lab
