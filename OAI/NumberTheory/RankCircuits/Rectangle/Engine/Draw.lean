-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Engine.Paints
public import OAI.NumberTheory.RankCircuits.Rectangle.Engine.Project

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open HX DeskTheory
open Params
lemma legal_Sends [PrismAPI] (z : Params) : Legal (@Rod.Sends _ z) := by
  have e : @Rod.Sends _ z = fun {_ _ _} r X Y => X ≤ r.pull Y := by
    funext _ _ _ r _ _; exact propext r.pull_iff.symm
  rw [e]
  exact fun I =>
          plot_fun fun J r x a =>
            plot_fun fun J_1 r x_1 a_1 =>
              plot_fun fun J_2 r_1 x_2 a_2 =>
                plot_fun fun J_3 r_2 x_3 a_3 =>
                  plot_fun fun J_4 r_3 x_4 a_4 =>
                    plot_fun fun J_5 r_4 x_5 a_5 =>
                      Transfer.Prog.plot_readProp
                        ((ρ :
                          (ρ :
                            (_ :
                              (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) ×
                                ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) ×
                              Type) ×
                            Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) ×
                          Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2)
                        (fun ρ => Atlas.landLe ρ.1.2 ρ.2)
                        (Transfer.Prog.plot_push
                          ((ρ :
                            (_ :
                              (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) ×
                                ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) ×
                              Type) ×
                            Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2)
                          (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2)
                          (Transfer.Prog.plot_push
                            ((_ :
                              (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) ×
                                ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) ×
                              Type)
                            (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2)
                            (Transfer.Prog.plot_push
                              ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) ×
                                ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2))
                              (fun ρ => Type)
                              (Transfer.Prog.plot_push
                                ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ)
                                (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)
                                (Transfer.Prog.plot_push
                                  ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ)
                                  (Transfer.Prog.plot_push
                                    ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ)
                                    (Transfer.Prog.plot_push ((_ : PUnit.{1}) × StationField)
                                      (fun ρ => Nat.Primes)
                                      (legal_auto
                                        (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
                                          (fixed StationField) Transfer.Prog.empty z.toAmbient.1)
                                        J_5)
                                      (Plot.app (Plot.asLegal a J_5)
                                        (Plot.app (legal_ieval_const r J_5)
                                          (Plot.app (legal_ieval_const r_1 J_5)
                                            (Plot.app (legal_ieval_const r_2 J_5)
                                              (Plot.app (legal_ieval_const r_3 J_5)
                                                (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))))
                                    (legal_auto z.n J_5))
                                  (legal_auto z.bar J_5))
                                (legal_auto (maps z) J_5))
                              (Plot.app (Plot.asLegal a_1 J_5)
                                (Plot.app (legal_ieval_const r_1 J_5)
                                  (Plot.app (legal_ieval_const r_2 J_5)
                                    (Plot.app (legal_ieval_const r_3 J_5)
                                      (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))
                            (Plot.app (Plot.asLegal a_4 J_5)
                              (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))
                          (Transfer.Prog.plot_read
                            ((ρ :
                              (ρ :
                                (_ :
                                  (_ :
                                    (ρ :
                                      (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) ×
                                        ℝ) ×
                                      ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) ×
                                    Type) ×
                                  Type) ×
                                Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) ×
                              Atlas.Land (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.2)
                            (fun ρ => Atlas.Land (ρ.1.1.1.1.2 ρ.1.1.1.1.1.1.1.2) ρ.1.1.1.2)
                            (fun ρ => Atlas.Rod.pull ρ.1.2 ρ.2)
                            (Transfer.Prog.plot_push
                              ((ρ :
                                (_ :
                                  (_ :
                                    (ρ :
                                      (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) ×
                                        ℝ) ×
                                      ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) ×
                                    Type) ×
                                  Type) ×
                                Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2)
                              (fun ρ => Atlas.Land (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.2)
                              (Transfer.Prog.plot_push
                                ((_ :
                                  (_ :
                                    (ρ :
                                      (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) ×
                                        ℝ) ×
                                      ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) ×
                                    Type) ×
                                  Type)
                                (fun ρ => Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2)
                                (Transfer.Prog.plot_push
                                  ((_ :
                                    (ρ :
                                      (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) ×
                                        ℝ) ×
                                      ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) ×
                                    Type)
                                  (fun ρ => Type)
                                  (Transfer.Prog.plot_push
                                    ((ρ :
                                      (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) ×
                                        ℝ) ×
                                      ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2))
                                    (fun ρ => Type)
                                    (Transfer.Prog.plot_push
                                      ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) ×
                                        ℝ)
                                      (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)
                                      (Transfer.Prog.plot_push
                                        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ)
                                        (fun ρ => ℝ)
                                        (Transfer.Prog.plot_push
                                          ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ)
                                          (Transfer.Prog.plot_push ((_ : PUnit.{1}) × StationField)
                                            (fun ρ => Nat.Primes)
                                            (legal_auto
                                              (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
                                                (fixed StationField) Transfer.Prog.empty z.toAmbient.1)
                                              J_5)
                                            (Plot.app (Plot.asLegal a J_5)
                                              (Plot.app (legal_ieval_const r J_5)
                                                (Plot.app (legal_ieval_const r_1 J_5)
                                                  (Plot.app (legal_ieval_const r_2 J_5)
                                                    (Plot.app (legal_ieval_const r_3 J_5)
                                                      (Plot.app (legal_ieval_const r_4 J_5)
                                                        (plot_id J_5))))))))
                                          (legal_auto z.n J_5))
                                        (legal_auto z.bar J_5))
                                      (legal_auto (maps z) J_5))
                                    (Plot.app (Plot.asLegal a_1 J_5)
                                      (Plot.app (legal_ieval_const r_1 J_5)
                                        (Plot.app (legal_ieval_const r_2 J_5)
                                          (Plot.app (legal_ieval_const r_3 J_5)
                                            (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))
                                  (Plot.app (Plot.asLegal a_2 J_5)
                                    (Plot.app (legal_ieval_const r_2 J_5)
                                      (Plot.app (legal_ieval_const r_3 J_5)
                                        (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))
                                (Plot.app (Plot.asLegal a_3 J_5)
                                  (Plot.app (legal_ieval_const r_3 J_5)
                                    (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))
                              a_5)))

namespace Boat
open Params
set_option linter.unusedSectionVars false
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime}

open HX.Obj
variable {o : Obs z.G} {x y : z.Bit o}
variable {z} {X Y Z : z.Stage} {K L M N P Q : z.soil p}

variable {r : z.Pen p}

/-- Land of pairs relating via pen modulo `P`. -/
def scrHot (P : z.soil p) (r : z.Pen p) : z.ground p :=
  (r.comp z.left - z.right).pull P

lemma sea_scrHot (low : r.Sends z.sea P) (l : z.sea ≤ P) :
    z.sea ≤ scrHot P r := by
  rw [scrHot,Rod.pull_iff]
  intro _ _ m
  rw [Rod.sub_hit,Rod.comp_hit]
  exact (low (z.left_sea m)).sub ((z.right_sea m).mono l)

lemma scrHot_truth (hp : z.Has p) (low : r.Sends z.sea P) (l : z.sea ≤ P)
    (m : x ∈ₕ z.master p) (n : y ∈ₕ z.master p) :
    x.pair y ∈ₕ z.hotPair (scrHot P r) ↔ Tint P (r.paint (z.dyeHot p x)) (z.dyeHot p y) := by
  rw [z.pair_color_iff hp (sea_scrHot low l) m n]
  simp [scrHot]; rfl

/-- Data ensuring paintability of r:X→Y. -/
structure CanDraw (X Y : z.Stage) (K L P Q : z.soil p) (r : z.Pen p) : Prop where
  source : Fits X K L
  target : Model Y P Q
  low : r.Sends K P
  high : r.Sends L Q

namespace CanDraw
variable (h : CanDraw X Y K L P Q r)
include h

lemma sea : r.Sends z.sea P := h.low.on h.source.low

lemma zipped :
    z.left.send ((scrHot P r ⊓ z.left.pull L) ⊓ z.earth) = L ⊓ z.earth := by
  refine le_antisymm (le_inf
    (z.left.adjoint _ _ |>.mpr (inf_le_left.trans inf_le_right))
    ((z.left_earth.on inf_le_right).send)) ?_
  rw [Land.le_iff]
  intro _ v m
  obtain ⟨l,e⟩ := Land.holds_inf.mp m
  obtain ⟨a,b,p,k,t⟩ := Land.holds_sup.mp ((h.high l).mono h.target.cover)
  refine z.left.holds_send.mpr ⟨z.zip v b, ?_, z.left_zip ..⟩
  simp [scrHot,l,z.zip_earth e k,← t,p]

open Filter

lemma total (hx : x ∈ₕ X.num) :
    ∃ y, y ∈ₕ Y.num ∧ Tint P (r.paint (z.dyeHot p x)) (z.dyeHot p y) := by
  have low := le_inf (sea_scrHot h.sea h.target.low)
    ((z.left_sea.to h.source.high).pull)
  have a := h.source.num hx
  rw [← z.project h.source.hp low h.source.high h.zipped] at a
  obtain ⟨u,m,rfl⟩ := Zone.mem_image.mp a
  obtain ⟨l,n⟩ := Zone.mem_prod.mp (z.hotPair_le _ m)
  have t : Tint P (r.paint (z.dyeHot p u.fst)) (z.dyeHot p u.snd) := by
    rw [← Pin.eta (z := u), z.pair_color_iff h.source.hp low l n] at m
    simp only [Land.holds_inf,scrHot,Rod.holds_pull,Rod.sub_hit,Rod.comp_hit,
      left_zip,right_zip,eventually_and] at m
    exact m.1
  obtain ⟨y,hy,e⟩ := h.target.lift ((z.dyeHot_truth h.source.hp h.target.high n).mpr
    ((t.mono h.target.le).iff.mp (h.high.hue (h.source.hue hx))))
  exact ⟨y,hy,t.trans e⟩

lemma den :
    (X.obj ×ₕ Y.obj).den ≤ z.hotPair (scrHot P r) := by
  intro _ u hu
  obtain ⟨l,n⟩ := (Zone.mem_prod (U := X.den) (V := Y.den)).mp hu
  rw [← h.source.den, Zone.mem_inf] at l
  rw [← h.target.den, Zone.mem_inf] at n
  rw [← Pin.eta (z := u), scrHot_truth h.source.hp h.sea h.target.low
    (h.source.master l.1) (h.target.master n.1)]
  exact (h.low.hue (z.dyeHot_member h.source.hp h.source.low l.2)).sub
    (z.dyeHot_member h.source.hp h.target.low n.2)

def graph : (X.obj ×ₕ Y.obj).Sub :=
  ⟨_,le_inf (X.obj ×ₕ Y.obj).le h.den,inf_le_left⟩

lemma mem_graph (l : x ∈ₕ X.num) (n : y ∈ₕ Y.num) :
    (X.view x l).pair (Y.view y n) ∈ₕ h.graph ↔ Tint P (r.paint (z.dyeHot p x)) (z.dyeHot p y) := by
  have a : x.pair y ∈ₕ (X.obj ×ₕ Y.obj).num := Zone.mem_prod.mpr (by simpa using And.intro l n)
  rw [El.pair_view,Sub.view_mem,graph,Zone.mem_inf,and_iff_right a]
  exact scrHot_truth h.source.hp h.sea h.target.low (h.source.master l) (h.target.master n)

/-- Actual HX arrow from pen. -/
def draw : X.obj ⟶ₕ Y.obj where
  graph := h.graph
  isGraph := {
    total := by
      intro u
      obtain ⟨x,l,rfl⟩ := X.rep u
      obtain ⟨y,n,t⟩ := h.total l
      exact ⟨_,(h.mem_graph l n).mpr t⟩
    single := by
      intro a b c
      obtain ⟨x,l,rfl⟩ := X.rep a
      obtain ⟨y,m,rfl⟩ := Y.rep b
      obtain ⟨v,n,rfl⟩ := Y.rep c
      rw [h.mem_graph,h.mem_graph, ← h.target.tint]
      exact fun f g => f.symm.trans g
  }

lemma paints : Paints X Y h.draw P r :=
  fun _ _ _ l n t => (h.mem_graph l n).mp (Hom.pair_mem_graph.mpr t)

end CanDraw

set_option maxHeartbeats 4000000 in
lemma legal_draw : Legal (@CanDraw.draw _ z _) := by
  unfold CanDraw.draw CanDraw.graph; (set_option backward.isDefEq.respectTransparency false in
                                      rename_i qi1 qi2
                                      let q6 := internalSpace Dyn
                                      let q11 := z.toChassis
                                      let q12 := q11.toParams
                                      let q13 := q12.toSettings
                                      let q14 := q13.G
                                      let q15 := Chassis.sigX q11
                                      let q16 := Chassis.H q11
                                      let q17 := q16.zoneSpace
                                      let q18 := Space.prod q17 q17
                                      let q27 := q13.L
                                      let q64 := twin q12
                                      let q67 := fun (ρ : PUnit.{1}) => StationField
                                      let q74 := fun (ρ : (_ : (_ : (_ : Sigma q67) × Nat.Primes) × ℕ) × ℝ) => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2
                                      let q85 := fun (ρ : (_ : (_ : (_ : Sigma q74) × Type) × Type) × Type) => Atlas.Rod (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.2 ρ.2
                                      let q92 := fun (ρ : (_ : (_ : Sigma q74) × Type) × Type) => Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2
                                      let q129 := Chassis.w q11
                                      let q282 := Space.hom (trivialSpace Unit) q17
                                      let q358 := Space.hom q6 q282
                                      let q438 := Space.hom q6 q358
                                      let q523 := Space.hom q6 q438
                                      let q612 := Space.hom q6 q523
                                      have q624 := fun {q613 : HPrime} {q614 : Stage z} {q615 : Stage z} {q616 : soil q12 q613} {q617 : soil q12 q613} {q618 : soil q12 q613} {q619 : soil q12 q613} {q620 : Pen q12 q613} (q621 : CanDraw q614 q615 q616 q617 q618 q619 q620) =>
                                        have q622 := (@le q14 q15 q16 (prod (Stage.obj q614) (Stage.obj q615)) :); (le_inf q622 (@CanDraw.den qi1 _ qi2 _ _ _ _ _ _ _ _ q621) :)
                                      have q631 := fun {q625 : HPrime} {q626 : Stage z} {q627 : Stage z} {q628 : soil q12 q625} {q629 : Pen q12 q625} => @inf_le_left (q16.Zone (prod (Stage.obj q626)
                                        (Stage.obj q627)).wire) Zone.instLattice.toSemilatticeInf ((prod (Stage.obj q626) (Stage.obj q627)).num) (hotPair z (scrHot q628 q629))
                                      have q713 : (∀ {q632 : HPrime} {q633 q634 : Stage z} {q635 q636 q637 q638 : soil q12 q632} {q639 : Pen q12 q632} (q640 : CanDraw q633 q634 q635 q636 q637 q638 q639), Sub.IsGraph
                                        (CanDraw.graph q640) ⊤) := fun {q632 : HPrime} {q633 : Stage z} {q634 : Stage z} {q635 : soil q12 q632} {q636 : soil q12 q632} {q637 : soil q12 q632} {q638 : soil q12 q632} {q639 : Pen q12 q632} (q640 : CanDraw q633 q634 q635 q636 q637 q638 q639) =>
                                        let q644 := ((Stage.obj q633).num :); let q653 := (CanDraw.graph q640 :); have q665 := (fun (q641 : El (Stage.obj q633) ⊤) =>
                                        have q663 : (∀ (q642 : q16.Pin ⊤ (Stage.obj q633).wire), (∃ (h : Zone.contains q644 q642), q641 = Stage.view q633 q642 h) → ∃ y, Sub.contains q653 (El.pair q641 y)) := (fun
                                        (q642 : q16.Pin ⊤ (Stage.obj q633).wire) (q643 : ∃ (h : Zone.contains q644 q642), q641 = Stage.view q633 q642 h) => let q650 := (Rod.paint q639 (dyeHot z q632 q642) :);
                                        have q661 : (∀ (q645 : Zone.contains q644 q642), q641 = Stage.view q633 q642 q645 → ∃ y, Sub.contains q653 (El.pair q641 y)) := (fun (q645 : Zone.contains q644 q642)
                                        (q646 : q641 = Stage.view q633 q642 q645) => have q647 := (@CanDraw.total qi1 _ qi2 _ _ _ _ _ _ _ _ _ _ q640 q645 :); let q654 := (fun y => Sub.contains q653 (El.pair
                                        (Stage.view q633 q642 q645) y) :); have q658 := (fun (q648 : q16.Pin ⊤ q129) (q649 : Zone.contains q634.num q648 ∧ Tint q637 q650 (dyeHot z q632 q648)) => have q656 := (fun
                                        (q651 : Zone.contains q634.num q648) (q652 : Tint q637 q650 (dyeHot z q632 q648)) => @Exists.intro (El (Stage.obj q634) ⊤) q654 (Stage.view q634 q648 q651) (@Iff.mpr _ _
                                        (@CanDraw.mem_graph qi1 z qi2 q632 _ q642 q648 q633 q634 q635 q636 q637 q638 q639 q640 q645 q651) q652) :); (@And.casesOn _ _ (fun x => Exists q654) q649 q656 :) :); have q659 := (@Exists.casesOn _ _
                                        (fun x => Exists q654) q647 q658 :); (@Eq.ndrec (Stage.El q633 ⊤) (Stage.view q633 q642 q645) (fun u => ∃ y, Sub.contains q653 (El.pair u y)) q659 q641 (Eq.symm q646) :) :); (@Exists.casesOn _ _
                                        (fun x => ∃ y, Sub.contains q653 (El.pair q641 y)) q643 q661 :) :); (@Exists.casesOn _ _ (fun x => ∃ y, Sub.contains q653 (El.pair q641 y)) (@Stage.rep qi1 _ qi2 ⊤ q633 q641) q663 :) :);
                                        let q676 := ((Stage.obj q634).num :); have q687 := (@Model.toFits qi1 _ _ _ _ _ (@CanDraw.target qi1 _ _ _ _ _ _ _ _ _ q640) :); have q712 := (fun ⦃q666 : El (Stage.obj q633) ⊤⦄ ⦃q667 : El
                                        (Stage.obj q634) ⊤⦄ ⦃q668 : El (Stage.obj q634) ⊤⦄ => have q710 : (∀ (q669 : q16.Pin ⊤ (Stage.obj q633).wire), (∃ (h : Zone.contains q644 q669), q666 = Stage.view q633 q669 h) → Sub.contains q653
                                                                                                (El.pair q666 q667) → Sub.contains q653 (El.pair q666 q668) → q667 = q668) := (fun (q669 : q16.Pin ⊤ (Stage.obj q633).wire)
                                        (q670 : ∃ (h : Zone.contains q644 q669), q666 = Stage.view q633 q669 h) => let q685 := (Rod.paint q639 (dyeHot z q632 q669) :);
                                        have q708 : (∀ (q671 : Zone.contains q644 q669), q666 = Stage.view q633 q669 q671 → Sub.contains q653 (El.pair q666 q667) → Sub.contains q653 (El.pair q666 q668) → q667 = q668) := (fun
                                        (q671 : Zone.contains q644 q669) => let q673 := (Stage.view q633 q669 q671 :); fun (q672 : q666 = q673) => let q698 := (El.pair q673 q668 :); have q705 := (fun (q674 : q16.Pin ⊤ (Stage.obj q634).wire)
                                        (q675 : ∃ (h : Zone.contains q676 q674), q667 = Stage.view q634 q674 h) =>
                                        have q703 : (∀ (q677 : Zone.contains q676 q674), q667 = Stage.view q634 q674 q677 → Sub.contains q653 (El.pair q673 q667) → Sub.contains q653 q698 → q667 = q668) := (fun
                                        (q677 : Zone.contains q676 q674) => let q679 := (Stage.view q634 q674 q677 :); fun (q678 : q667 = q679) => let q695 := (El.pair q673 q679 :); have q700 := (fun (q680 : q16.Pin ⊤ (Stage.obj q634).wire)
                                        (q681 : ∃ (h : Zone.contains q676 q680), q668 = Stage.view q634 q680 h) => have q693 := (fun (q690 : Tint q637 q685 (dyeHot z q632 q674)) (q691 : Tint q637 q685 (dyeHot z q632 q680)) =>
                                        @Tint.trans qi1 _ _ _ _ _ _ _ (@Tint.symm qi1 _ _ _ _ _ _ q690) q691 :); have q697 := (fun (q682 : Zone.contains q676 q680) (q683 : q668 = Stage.view q634 q680 q682) =>
                                        have q684 := (@congrArg _ Prop _ _ (fun _a => _a → Sub.contains q653 (El.pair q673 (Stage.view q634 q680 q682)) → q679 = Stage.view q634 q680 q682) (@propext _ _
                                        (@CanDraw.mem_graph qi1 z qi2 q632 _ q669 q674 q633 q634 q635 q636 q637 q638 q639 q640 q671 q677)) :); have q686 := (@congrArg _ Prop _ _ (fun _a => Tint q637 q685
                                        (dyeHot z q632 q674) → _a → q679 = Stage.view q634 q680 q682) (@propext _ _ (@CanDraw.mem_graph qi1 z qi2 q632 _ q669 q680 q633 q634 q635 q636 q637 q638 q639 q640 q671 q682)) :);
                                        have q688 := (@Fits.tint qi1 _ qi2 _ _ _ _ q687 _ _ _ q677 q682 :); have q689 := (@congrArg _ Prop _ _ (fun _a => Tint q637 q685 (dyeHot z q632 q674) → Tint q637 q685 (dyeHot z q632 q680) → _a)
                                        (Eq.symm (propext q688)) :); have q694 := (Eq.mpr (id q684) (Eq.mpr (id q686) (Eq.mpr (id q689) q693)) :); (@Eq.ndrec _ _ (fun ⦃c⦄ => Sub.contains q653 q695 → Sub.contains q653
                                        (El.pair q673 c) → q679 = c) q694 _ (Eq.symm q683) :) :); (@Exists.casesOn _ _ (fun x => Sub.contains q653 q695 → Sub.contains q653 q698 → q679 = q668) q681 q697 :) :);
                                        have q701 := (@Exists.casesOn _ _ (fun x => Sub.contains q653 q695 → Sub.contains q653 q698 → q679 = q668) (@Stage.rep qi1 _ qi2 ⊤ q634 q668) q700 :); (@Eq.ndrec _ _ (fun ⦃b⦄ => Sub.contains q653
                                        (El.pair q673 b) → Sub.contains q653 q698 → b = q668) q701 _ (Eq.symm q678) :) :); (@Exists.casesOn _ _ (fun x => Sub.contains q653
                                        (El.pair q673 q667) → Sub.contains q653 q698 → q667 = q668) q675 q703 :) :); have q706 := (@Exists.casesOn _ _ (fun x => Sub.contains q653 (El.pair q673 q667) → Sub.contains q653 q698 → q667 = q668)
                                        (@Stage.rep qi1 _ qi2 ⊤ q634 q667) q705 :); (@Eq.ndrec _ _ (fun ⦃a⦄ => Sub.contains q653 (El.pair a q667) → Sub.contains q653 (El.pair a q668) → q667 = q668) q706 _ (Eq.symm q672) :) :);
                                        (@Exists.casesOn _ _ (fun x => Sub.contains q653 (El.pair q666 q667) → Sub.contains q653 (El.pair q666 q668) → q667 = q668) q670 q708 :) :); (@Exists.casesOn _ _ (fun x => Sub.contains q653
                                        (El.pair q666 q667) → Sub.contains q653 (El.pair q666 q668) → q667 = q668) (@Stage.rep qi1 _ qi2 ⊤ q633 q666) q710 :) :); (Sub.IsGraph.mk q665 q712 :)
                                      let q716 := Space.hom q6 q612
                                      let q719 := Space.hom q18 q716
                                      exact fun (q1 : Probe) => have q721 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → HPrime) (q5 : Plot q4) => have q718 := (fun (q7 : Probe) (q8 : NSA.Obj.El
                                        (Arr q7.obj q2.obj)) (q9 : NSA.Obj.El q7.obj → Stage z) (q10 : Plot q9) => have q715 := (fun (q19 : Probe) (q20 : NSA.Obj.El (Arr q19.obj q7.obj)) (q21 : NSA.Obj.El q19.obj → Stage z)
                                        (q22 : Plot q21) => have q611 := (fun (q23 : Probe) (q24 : NSA.Obj.El (Arr q23.obj q19.obj)) (q25 : (j : NSA.Obj.El q23.obj) → soil q12 (q4 (ieval q8 (ieval q20 (ieval q24 j))))) (q26 : Plot q25) =>
                                        have q522 := (fun (q28 : Probe) (q29 : NSA.Obj.El (Arr q28.obj q23.obj)) (q30 : (j : NSA.Obj.El q28.obj) → soil q12 (q4 (ieval q8 (ieval q20 (ieval q24 (ieval q29 j)))))) (q31 : Plot q30) =>
                                        have q437 := (fun (q32 : Probe) (q33 : NSA.Obj.El (Arr q32.obj q28.obj)) (q34 : (j : NSA.Obj.El q32.obj) → soil q12 (q4 (ieval q8 (ieval q20 (ieval q24 (ieval q29 (ieval q33 j)))))))
                                        (q35 : Plot q34) => have q357 := (fun (q36 : Probe) (q37 : NSA.Obj.El (Arr q36.obj q32.obj)) (q38 : (j : NSA.Obj.El q36.obj) → soil q12 (q4 (ieval q8 (ieval q20 (ieval q24 (ieval q29 (ieval q33
                                        (ieval q37 j)))))))) (q39 : Plot q38) => have q281 := (fun (q40 : Probe) (q41 : NSA.Obj.El (Arr q40.obj q36.obj)) (q42 : (j : NSA.Obj.El q40.obj) → Pen q12 (q4 (ieval q8 (ieval q20 (ieval q24
                                        (ieval q29 (ieval q33 (ieval q37 (ieval q41 j))))))))) (q43 : Plot q42) => have q209 := (fun (q44 : Probe) (q45 : NSA.Obj.El (Arr q44.obj q40.obj)) (q46 : ∀ (j : NSA.Obj.El q44.obj), CanDraw (q9
                                        (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37 (ieval q41 (ieval q45 j)))))))) (q21 (ieval q24 (ieval q29 (ieval q33 (ieval q37 (ieval q41 (ieval q45 j))))))) (q25 (ieval q29 (ieval q33
                                        (ieval q37 (ieval q41 (ieval q45 j)))))) (q30 (ieval q33 (ieval q37 (ieval q41 (ieval q45 j))))) (q34 (ieval q37 (ieval q41 (ieval q45 j)))) (q38 (ieval q41 (ieval q45 j))) (q42 (ieval q45 j)))
                                        (q47 : Plot q46) => have q48 := (Plot.app (@legal_ieval_const q44.obj q40.obj q45 q44) (plot_id q44) :); have q49 := (Plot.app (@legal_ieval_const q40.obj q36.obj q41 q44) q48 :);
                                        have q50 := (Plot.app (@legal_ieval_const q36.obj q32.obj q37 q44) q49 :); have q51 := (Plot.app (@legal_ieval_const q32.obj q28.obj q33 q44) q50 :); have q52 := (Plot.app
                                        (@legal_ieval_const q28.obj q23.obj q29 q44) q51 :); have q53 := (Plot.app (@legal_ieval_const q23.obj q19.obj q24 q44) q52 :); have q54 := (Plot.app
                                        (@legal_ieval_const q19.obj q7.obj q20 q44) q53 :); have q55 := (Plot.app (@Stage.legal_obj qi1 z q44) (Plot.app (Plot.asLegal q10 q44) q54) :); have q56 := (Plot.app (@Stage.legal_obj qi1 z q44)
                                        (Plot.app (Plot.asLegal q22 q44) q53) :); have q57 := (Plot.app (Plot.app (@Hom.legal_mk q14 q15 q16 q44) q55) q56 :); have q58 := (Plot.app (Plot.app (@legal_prod q14 q15 q16 q44) q55) q56 :);
                                        have q59 := (Plot.app (@Zone.legal_inf q14 q15 q16 q44) (Plot.app (@legal_wire q14 q15 q16 q44) q58) :); have q60 := (Plot.app q59 (Plot.app (@legal_num q14 q15 q16 q44) q58) :); have q61 := (Plot.app
                                        (@legal_ieval_const q7.obj q2.obj q8 q44) q54 :); have q62 := (Plot.app (@legal_hotPair qi1 z q44) (Plot.app (Plot.asLegal q5 q44) q61) :); have q66 := (fun (q63 : NSA.Obj.El q44.obj) =>
                                        @Rod.pull._proof_1 qi1 q12 (q4 (ieval q8 (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37 (ieval q41 (ieval q45 q63))))))))) q64 q27 (Rod.comp (q42 (ieval q45 q63)) (left z) - right z) (q34
                                        (ieval q37 (ieval q41 (ieval q45 q63)))) :); have q68 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option (Sigma q67)))) (Transfer.Prog.push PUnit.{1} q67
                                        (fixed StationField) Transfer.Prog.empty q12.k) q44 :); have q69 := (Transfer.Prog.plot_push _ (fun ρ => Nat.Primes) q68 (Plot.app (Plot.asLegal q5 q44) q61) :); have q70 := (@legal_auto _ _ _
                                        (NSA.instAllLegalEl (fixed ℕ)) q13.n q44 :); have q71 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℝ)) q13.bar q44 :); have q72 := (Transfer.Prog.plot_push _ (fun ρ => ℝ)
                                        (Transfer.Prog.plot_push _ (fun ρ => ℕ) q69 q70) q71 :); have q73 := (@legal_auto _ _ _ (@NSA.instAllLegalEl _) (maps q12) q44 :); have q75 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                                        (GermKit.U.standard Type)) q64 q44 :); have q76 := (Transfer.Prog.plot_push _ (fun ρ => Type) (Transfer.Prog.plot_push _ q74 q72 q73) q75 :); have q77 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                                        (GermKit.U.standard Type)) q27 q44 :); have q78 := (Transfer.Prog.plot_push _ (fun ρ => Type) q76 q77 :); have q81 := (fun (q79 : NSA.Obj.El q44.obj) => @Rod.instSub._proof_1 qi1 q12 (q4 (ieval q8
                                        (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37 (ieval q41 (ieval q45 q79))))))))) q64 q27 (Rod.comp (q42 (ieval q45 q79)) (left z)) (right z) :); have q84 := (fun (q82 : NSA.Obj.El q44.obj) =>
                                        @Rod.comp._proof_1 qi1 q12 (q4 (ieval q8 (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37 (ieval q41 (ieval q45 q82))))))))) q64 q27 q27 (q42 (ieval q45 q82)) (left z) :);
                                        have q86 := (Transfer.Prog.plot_push _ q85 (@Transfer.Prog.plot_push q44 _ _ _ _ _ q78 q77) (Plot.app (Plot.asLegal q43 q44) q48) :); have q89 := (fun (q87 : NSA.Obj.El q44.obj) =>
                                        @left._proof_1 qi1 z (q4 (ieval q8 (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37 (ieval q41 (ieval q45 q87))))))))) :); have q90 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q89
                                        (@Transfer.Prog.plot_push q44 _ _ _ _ _ (Transfer.Prog.plot_push _ q74 q72 q73) q77) :); have q91 := (@Transfer.Prog.plot_push _ _ (fun ρ => Atlas.Rod
                                        (ρ.1.1.1.1.2 ρ.1.1.1.1.1.1.1.2) ρ.1.1.1.2 ρ.1.1.2) _ _ (fun i => left z) q86 q90 :); have q93 := (@Transfer.Prog.plot_push _ _ q92 _ _ (fun i => Rod.comp (q42 (ieval q45 i)) (left z)) q78
                                        (@Transfer.Prog.plot_read _ _ _ _ _ _ q84 q91) :); have q96 := (fun (q94 : NSA.Obj.El q44.obj) => @right._proof_1 qi1 z (q4 (ieval q8 (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37 (ieval q41
                                        (ieval q45 q94))))))))) :); have q97 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q96 (@Transfer.Prog.plot_push q44 _ _ _ _ _ (Transfer.Prog.plot_push _ q74 q72 q73) q77) :);
                                        have q98 := (@Transfer.Prog.plot_push _ _ (fun ρ => Atlas.Rod (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.1.2 ρ.1.2) _ _ (fun i => right z) q93 q97 :); have q99 := (Transfer.Prog.plot_push _ q92 q78
                                        (@Transfer.Prog.plot_read _ _ _ _ _ _ q81 q98) :); have q100 := (Transfer.Prog.plot_push _ (fun ρ => Atlas.Land (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.2) q99 (Plot.app (Plot.asLegal q35 q44) q50) :);
                                        have q101 := (@Plot.app _ _ _ _ _ _ _ _ q62 (fun i => scrHot (q34 (ieval q37 (ieval q41 (ieval q45 i)))) (q42 (ieval q45 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q66 q100) :); have q102 := (Plot.app
                                        (Plot.app (@Sub.legal_mk q14 q15 q16 q44) q58) (Plot.app q60 q101) :); have q105 := (fun (q103 : NSA.Obj.El q44.obj) => have q104 := (@CanDraw.den qi1 _ qi2 _ _ _ _ _ _ _ _ (q46 q103) :); (le_inf
                                        (@le q14 q15 q16 _) q104 :) :); have q106 := (@Plot.app _ _ _ _ _ _ _ _ q102 q105 (@plot_proof q44 _ q105) :);
                                        have q111 : (∀ (q107 : NSA.Obj.El q44.obj), (prod (Stage.obj (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37 (ieval q41 (ieval q45 q107))))))))) (Stage.obj (q21 (ieval q24 (ieval q29
                                          (ieval q33 (ieval q37 (ieval q41 (ieval q45 q107))))))))).num ⊓ hotPair z (scrHot (q34 (ieval q37 (ieval q41 (ieval q45 q107)))) (q42 (ieval q45 q107))) ≤ (prod (Stage.obj (q9 (ieval q20 (ieval q24
                                          (ieval q29 (ieval q33 (ieval q37 (ieval q41 (ieval q45 q107))))))))) (Stage.obj (q21 (ieval q24 (ieval q29 (ieval q33 (ieval q37 (ieval q41 (ieval q45 q107))))))))).num) := (fun
                                        (q107 : NSA.Obj.El q44.obj) => let q108 := (ieval q24 (ieval q29 (ieval q33 (ieval q37 (ieval q41 (ieval q45 q107))))) :); let q109 := (prod (Stage.obj (q9 (ieval q20 q108))) (Stage.obj
                                        (q21 q108)) :); (@inf_le_left (q16.Zone q109.wire) Zone.instLattice.toSemilatticeInf q109.num (hotPair z (scrHot (q34 (ieval q37 (ieval q41 (ieval q45 q107)))) (q42 (ieval q45 q107)))) :) :);
                                        have q112 := (@Plot.app _ _ _ _ _ _ _ _ q106 q111 (@plot_proof q44 _ q111) :); have q207 : (∀ (q113 : NSA.Obj.El q44.obj), Sub.IsGraph (CanDraw.graph (q46 q113)) ⊤) := (fun
                                        (q113 : NSA.Obj.El q44.obj) => let q115 := (ieval q24 (ieval q29 (ieval q33 (ieval q37 (ieval q41 (ieval q45 q113))))) :); let q116 := (ieval q20 q115 :); let q117 := (q9 q116 :);
                                        let q118 := (Stage.obj q117 :); let q120 := (q118.wire :); let q122 := (q118.num :); let q131 := (q21 q115 :); let q132 := (q131.num :); let q133 := (q4 (ieval q8 q116) :); let q134 := (q34 (ieval q37
                                        (ieval q41 (ieval q45 q113))) :); let q139 := (Stage.obj q131 :); let q140 := (CanDraw.graph (q46 q113) :); have q152 := (fun (q114 : El q118 ⊤) =>
                                        have q150 : (∀ (q119 : q16.Pin ⊤ q120), (∃ (h : Zone.contains q122 q119), q114 = Stage.view q117 q119 h) → ∃ y, Sub.contains q140 (El.pair q114 y)) := (fun (q119 : q16.Pin ⊤ q120) =>
                                        let q123 := (fun h => q114 = Stage.view q117 q119 h :); fun (q121 : Exists q123) => let q135 := (Rod.paint (q42 (ieval q45 q113)) (dyeHot z q133 q119) :);
                                        have q148 : (∀ (q124 : Zone.contains q122 q119), q114 = Stage.view q117 q119 q124 → ∃ y, Sub.contains q140 (El.pair q114 y)) := (fun (q124 : Zone.contains q122 q119) =>
                                        let q126 := (Stage.view q117 q119 q124 :); fun (q125 : q114 = q126) => have q127 := (@CanDraw.total qi1 _ qi2 _ _ _ _ _ _ _ _ _ _ (q46 q113) q124 :); let q141 := (fun y => Sub.contains q140
                                        (El.pair q126 y) :); have q145 : (∀ (q128 : q16.Pin ⊤ q129), Zone.contains q132 q128 ∧ Tint q134 q135 (dyeHot z q133 q128) → Exists q141) := (fun (q128 : q16.Pin ⊤ q129) =>
                                        let q136 := (dyeHot z q133 q128 :); fun (q130 : Zone.contains q132 q128 ∧ Tint q134 q135 q136) => have q143 := (fun (q137 : Zone.contains q132 q128) (q138 : Tint q134 q135 q136) => @Exists.intro
                                        (El q139 ⊤) q141 (Stage.view q131 q128 q137) (@Iff.mpr _ _ (@CanDraw.mem_graph qi1 z qi2 q133 _ q119 q128 q117 q131 _ _ q134 _ _ (q46 q113) q124 q137) q138) :); (@And.casesOn _ _ (fun x =>
                                        Exists q141) q130 q143 :) :); have q146 := (@Exists.casesOn _ _ (fun x => Exists q141) q127 q145 :); (@Eq.ndrec (Stage.El q117 ⊤) q126 (fun u => ∃ y, Sub.contains q140 (El.pair u y)) q146 q114
                                        (@Eq.symm _ q114 q126 q125) :) :); (@Exists.casesOn _ _ (fun x => ∃ y, Sub.contains q140 (El.pair q114 y)) q121 q148 :) :); (@Exists.casesOn _ _ (fun x => ∃ y, Sub.contains q140 (El.pair q114 y))
                                        (@Stage.rep qi1 _ qi2 ⊤ q117 q114) q150 :) :); let q163 := (q139.wire :); let q165 := (q139.num :); have q179 := (@Model.toFits qi1 _ _ _ _ _ (@CanDraw.target qi1 z q133 q117 q131 _ _ q134 _ _
                                        (q46 q113)) :); have q206 := (fun ⦃q153 : El q118 ⊤⦄ ⦃q154 : El q139 ⊤⦄ ⦃q155 : El q139 ⊤⦄ =>
                                        have q204 : (∀ (q156 : q16.Pin ⊤ q120), (∃ (h : Zone.contains q122 q156), q153 = Stage.view q117 q156 h) → Sub.contains q140 (El.pair q153 q154) → Sub.contains q140
                                          (El.pair q153 q155) → q154 = q155) := (fun (q156 : q16.Pin ⊤ q120) => let q158 := (fun h => q153 = Stage.view q117 q156 h :); fun (q157 : Exists q158) => let q176 := (Rod.paint (q42
                                        (ieval q45 q113)) (dyeHot z q133 q156) :); have q202 : (∀ (q159 : Zone.contains q122 q156), q153 = Stage.view q117 q156 q159 → Sub.contains q140 (El.pair q153 q154) → Sub.contains q140
                                                                                     (El.pair q153 q155) → q154 = q155) := (fun (q159 : Zone.contains q122 q156) => let q161 := (Stage.view q117 q156 q159 :); fun (q160 : q153 = q161) =>
                                        let q191 := (El.pair q161 q155 :); let q197 := (El.pair q161 q154 :);
                                        have q199 : (∀ (q162 : q16.Pin ⊤ q163), (∃ (h : Zone.contains q165 q162), q154 = Stage.view q131 q162 h) → Sub.contains q140 q197 → Sub.contains q140 q191 → q154 = q155) := (fun
                                        (q162 : q16.Pin ⊤ q163) => let q166 := (fun h => q154 = Stage.view q131 q162 h :); fun (q164 : Exists q166) => let q177 := (dyeHot z q133 q162 :);
                                        have q196 : (∀ (q167 : Zone.contains q165 q162), q154 = Stage.view q131 q162 q167 → Sub.contains q140 (El.pair q161 q154) → Sub.contains q140 q191 → q154 = q155) := (fun
                                        (q167 : Zone.contains q165 q162) => let q169 := (Stage.view q131 q162 q167 :); fun (q168 : q154 = q169) => let q188 := (El.pair q161 q169 :);
                                        have q193 : (∀ (q170 : q16.Pin ⊤ q163), (∃ (h : Zone.contains q165 q170), q155 = Stage.view q131 q170 h) → Sub.contains q140 q188 → Sub.contains q140 q191 → q169 = q155) := (fun
                                        (q170 : q16.Pin ⊤ q163) => let q172 := (fun h => q155 = Stage.view q131 q170 h :); fun (q171 : Exists q172) => let q181 := (dyeHot z q133 q170 :); have q186 := (fun (q183 : Tint q134 q176 q177)
                                        (q184 : Tint q134 q176 q181) => @Tint.trans qi1 _ _ _ _ _ _ _ (@Tint.symm qi1 _ _ _ _ _ _ q183) q184 :); have q190 := (fun (q173 : Zone.contains q165 q170) (q174 : q155 = Stage.view q131 q170 q173) =>
                                        have q175 := (@congrArg _ Prop _ _ (fun _a => _a → Sub.contains q140 (El.pair q161 (Stage.view q131 q170 q173)) → q169 = Stage.view q131 q170 q173) (@propext _ _
                                        (@CanDraw.mem_graph qi1 z qi2 q133 _ q156 q162 q117 q131 _ _ q134 _ _ (q46 q113) q159 q167)) :); have q178 := (@congrArg _ Prop _ _ (fun _a =>
                                        Tint q134 q176 q177 → _a → q169 = Stage.view q131 q170 q173) (@propext _ _ (@CanDraw.mem_graph qi1 z qi2 q133 _ q156 q170 q117 q131 _ _ q134 _ _ (q46 q113) q159 q173)) :);
                                        have q180 := (@Fits.tint qi1 _ qi2 _ _ _ _ q179 _ _ _ q167 q173 :); have q182 := (@congrArg _ Prop _ _ (fun _a => Tint q134 q176 q177 → Tint q134 q176 q181 → _a) (Eq.symm (propext q180)) :);
                                        have q187 := (Eq.mpr (id q175) (Eq.mpr (id q178) (Eq.mpr (id q182) q186)) :); (@Eq.ndrec _ _ (fun ⦃c⦄ => Sub.contains q140 q188 → Sub.contains q140 (El.pair q161 c) → q169 = c) q187 _
                                        (@Eq.symm _ q155 _ q174) :) :); (@Exists.casesOn _ _ (fun x => Sub.contains q140 q188 → Sub.contains q140 q191 → q169 = q155) q171 q190 :) :); have q194 := (@Exists.casesOn _ _ (fun x =>
                                        Sub.contains q140 q188 → Sub.contains q140 q191 → q169 = q155) (@Stage.rep qi1 _ qi2 ⊤ q131 q155) q193 :); (@Eq.ndrec _ _ (fun ⦃b⦄ => Sub.contains q140
                                        (El.pair q161 b) → Sub.contains q140 q191 → b = q155) q194 _ (@Eq.symm _ q154 q169 q168) :) :); (@Exists.casesOn _ _ (fun x =>
                                        Sub.contains q140 q197 → Sub.contains q140 q191 → q154 = q155) q164 q196 :) :); have q200 := (@Exists.casesOn _ _ (fun x => Sub.contains q140 q197 → Sub.contains q140 q191 → q154 = q155)
                                        (@Stage.rep qi1 _ qi2 ⊤ q131 q154) q199 :); (@Eq.ndrec _ _ (fun ⦃a⦄ => Sub.contains q140 (El.pair a q154) → Sub.contains q140 (El.pair a q155) → q154 = q155) q200 _ (@Eq.symm _ q153 q161 q160) :) :);
                                        (@Exists.casesOn _ _ (fun x => Sub.contains q140 (El.pair q153 q154) → Sub.contains q140 (El.pair q153 q155) → q154 = q155) q157 q202 :) :); (@Exists.casesOn _ _ (fun x => Sub.contains q140
                                        (El.pair q153 q154) → Sub.contains q140 (El.pair q153 q155) → q154 = q155) (@Stage.rep qi1 _ qi2 ⊤ q117 q153) q204 :) :); (Sub.IsGraph.mk q152 q206 :) :); (@Plot.app _ _ _ _ _ _ _ _
                                        (Plot.app q57 q112) q207 (@plot_proof q44 _ q207) :) :); have q213 := (fun (q210 : NSA.Obj.El q40.obj) (q211 : CanDraw (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37 (ieval q41 q210)))))))
                                        (q21 (ieval q24 (ieval q29 (ieval q33 (ieval q37 (ieval q41 q210)))))) (q25 (ieval q29 (ieval q33 (ieval q37 (ieval q41 q210))))) (q30 (ieval q33 (ieval q37 (ieval q41 q210)))) (q34 (ieval q37
                                        (ieval q41 q210))) (q38 (ieval q41 q210)) (q42 q210)) => le_inf (@le q14 q15 q16 _) (@CanDraw.den qi1 z qi2 _ _ _ _ _ _ _ _ q211) :); have q216 := (fun (q214 : NSA.Obj.El q40.obj) => @inf_le_left
                                        (q16.Zone (prod (Stage.obj (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37 (ieval q41 q214)))))))) (Stage.obj (q21 (ieval q24 (ieval q29 (ieval q33 (ieval q37
                                        (ieval q41 q214)))))))).wire) Zone.instLattice.toSemilatticeInf ((prod (Stage.obj (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37 (ieval q41 q214)))))))) (Stage.obj (q21 (ieval q24
                                        (ieval q29 (ieval q33 (ieval q37 (ieval q41 q214)))))))).num) (hotPair z (scrHot (q34 (ieval q37 (ieval q41 q214))) (q42 q214))) :); have q279 := (fun (q217 : NSA.Obj.El q40.obj) (q218 : CanDraw (q9
                                        (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37 (ieval q41 q217))))))) (q21 (ieval q24 (ieval q29 (ieval q33 (ieval q37 (ieval q41 q217)))))) (q25 (ieval q29 (ieval q33 (ieval q37
                                        (ieval q41 q217))))) (q30 (ieval q33 (ieval q37 (ieval q41 q217)))) (q34 (ieval q37 (ieval q41 q217))) (q38 (ieval q41 q217)) (q42 q217)) => have q238 := (fun (q219 : El (Stage.obj (q9 (ieval q20
                                        (ieval q24 (ieval q29 (ieval q33 (ieval q37 (ieval q41 q217)))))))) ⊤) => have q236 := (fun (q220 : q16.Pin ⊤ (Stage.obj (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37
                                        (ieval q41 q217)))))))).wire) (q221 : ∃ (h : Zone.contains (Stage.obj (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37 (ieval q41 q217)))))))).num q220), q219 = Stage.view (q9 (ieval q20
                                        (ieval q24 (ieval q29 (ieval q33 (ieval q37 (ieval q41 q217))))))) q220 h) => have q234 := (fun (q222 : Zone.contains (Stage.obj (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37
                                        (ieval q41 q217)))))))).num q220) (q223 : q219 = Stage.view (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37 (ieval q41 q217))))))) q220 q222) => have q231 := (fun (q224 : q16.Pin ⊤ q129)
                                        (q225 : Zone.contains (q21 (ieval q24 (ieval q29 (ieval q33 (ieval q37 (ieval q41 q217)))))).num q224 ∧ Tint (q34 (ieval q37 (ieval q41 q217))) (Rod.paint (q42 q217) (dyeHot z (q4 (ieval q8 (ieval q20
                                        (ieval q24 (ieval q29 (ieval q33 (ieval q37 (ieval q41 q217)))))))) q220)) (dyeHot z (q4 (ieval q8 (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37 (ieval q41 q217)))))))) q224)) =>
                                        have q229 := (fun (q226 : Zone.contains (q21 (ieval q24 (ieval q29 (ieval q33 (ieval q37 (ieval q41 q217)))))).num q224) (q227 : Tint (q34 (ieval q37 (ieval q41 q217))) (Rod.paint (q42 q217) (dyeHot z
                                        (q4 (ieval q8 (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37 (ieval q41 q217)))))))) q220)) (dyeHot z (q4 (ieval q8 (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37
                                        (ieval q41 q217)))))))) q224)) => @Exists.intro (El (Stage.obj (q21 (ieval q24 (ieval q29 (ieval q33 (ieval q37 (ieval q41 q217))))))) ⊤) (fun y => Sub.contains (CanDraw.graph q218) (El.pair
                                        (Stage.view (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37 (ieval q41 q217))))))) q220 q222) y)) (Stage.view (q21 (ieval q24 (ieval q29 (ieval q33 (ieval q37
                                        (ieval q41 q217)))))) q224 q226) (@Iff.mpr _ _ (@CanDraw.mem_graph qi1 z qi2 _ _ q220 q224 _ _ _ _ _ _ _ q218 q222 q226) q227) :); (@And.casesOn _ _ (fun x => ∃ y, Sub.contains (CanDraw.graph q218)
                                        (El.pair (Stage.view (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37 (ieval q41 q217))))))) q220 q222) y)) q225 q229 :) :); have q232 := (@Exists.casesOn _ _ (fun x => ∃ y, Sub.contains
                                        (CanDraw.graph q218) (El.pair (Stage.view (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37 (ieval q41 q217))))))) q220 q222) y))
                                        (@CanDraw.total qi1 z qi2 _ _ q220 _ _ _ _ _ _ _ q218 q222) q231 :); (@Eq.ndrec (Stage.El (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37 (ieval q41 q217))))))) ⊤) (Stage.view (q9
                                        (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37 (ieval q41 q217))))))) q220 q222) (fun u => ∃ y, Sub.contains (CanDraw.graph q218) (El.pair u y)) q232 q219 (@Eq.symm _ q219 _ q223) :) :);
                                        (@Exists.casesOn _ _ (fun x => ∃ y, Sub.contains (CanDraw.graph q218) (El.pair q219 y)) q221 q234 :) :); (@Exists.casesOn _ _ (fun x => ∃ y, Sub.contains (CanDraw.graph q218) (El.pair q219 y))
                                        (@Stage.rep qi1 z qi2 _ _ q219) q236 :) :); have q278 := (fun ⦃q239 : El (Stage.obj (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37 (ieval q41 q217)))))))) ⊤⦄ ⦃q240 : El (Stage.obj (q21
                                        (ieval q24 (ieval q29 (ieval q33 (ieval q37 (ieval q41 q217))))))) ⊤⦄ ⦃q241 : El (Stage.obj (q21 (ieval q24 (ieval q29 (ieval q33 (ieval q37 (ieval q41 q217))))))) ⊤⦄ => have q276 := (fun
                                        (q242 : q16.Pin ⊤ (Stage.obj (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37 (ieval q41 q217)))))))).wire) (q243 : ∃ (h : Zone.contains (Stage.obj (q9 (ieval q20 (ieval q24 (ieval q29
                                        (ieval q33 (ieval q37 (ieval q41 q217)))))))).num q242), q239 = Stage.view (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37 (ieval q41 q217))))))) q242 h) => have q274 := (fun
                                        (q244 : Zone.contains (Stage.obj (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37 (ieval q41 q217)))))))).num q242) (q245 : q239 = Stage.view (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33
                                        (ieval q37 (ieval q41 q217))))))) q242 q244) => have q271 := (fun (q246 : q16.Pin ⊤ (Stage.obj (q21 (ieval q24 (ieval q29 (ieval q33 (ieval q37 (ieval q41 q217))))))).wire)
                                        (q247 : ∃ (h : Zone.contains (Stage.obj (q21 (ieval q24 (ieval q29 (ieval q33 (ieval q37 (ieval q41 q217))))))).num q246), q240 = Stage.view (q21 (ieval q24 (ieval q29 (ieval q33 (ieval q37
                                        (ieval q41 q217)))))) q246 h) => have q269 := (fun (q248 : Zone.contains (Stage.obj (q21 (ieval q24 (ieval q29 (ieval q33 (ieval q37 (ieval q41 q217))))))).num q246) (q249 : q240 = Stage.view (q21
                                        (ieval q24 (ieval q29 (ieval q33 (ieval q37 (ieval q41 q217)))))) q246 q248) => have q266 := (fun (q250 : q16.Pin ⊤ (Stage.obj (q21 (ieval q24 (ieval q29 (ieval q33 (ieval q37
                                        (ieval q41 q217))))))).wire) (q251 : ∃ (h : Zone.contains (Stage.obj (q21 (ieval q24 (ieval q29 (ieval q33 (ieval q37 (ieval q41 q217))))))).num q250), q241 = Stage.view (q21 (ieval q24 (ieval q29
                                        (ieval q33 (ieval q37 (ieval q41 q217)))))) q250 h) => have q261 := (fun (q258 : Tint (q34 (ieval q37 (ieval q41 q217))) (Rod.paint (q42 q217) (dyeHot z (q4 (ieval q8 (ieval q20 (ieval q24 (ieval q29
                                        (ieval q33 (ieval q37 (ieval q41 q217)))))))) q242)) (dyeHot z (q4 (ieval q8 (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37 (ieval q41 q217)))))))) q246)) (q259 : Tint (q34 (ieval q37
                                        (ieval q41 q217))) (Rod.paint (q42 q217) (dyeHot z (q4 (ieval q8 (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37 (ieval q41 q217)))))))) q242)) (dyeHot z (q4 (ieval q8 (ieval q20 (ieval q24
                                        (ieval q29 (ieval q33 (ieval q37 (ieval q41 q217)))))))) q250)) => @Tint.trans qi1 _ _ _ _ _ _ _ (@Tint.symm qi1 z _ _ _ _ _ q258) q259 :); have q264 := (fun (q252 : Zone.contains (Stage.obj (q21
                                        (ieval q24 (ieval q29 (ieval q33 (ieval q37 (ieval q41 q217))))))).num q250) (q253 : q241 = Stage.view (q21 (ieval q24 (ieval q29 (ieval q33 (ieval q37 (ieval q41 q217)))))) q250 q252) =>
                                        have q254 := (@congrArg _ Prop _ _ (fun _a => _a → Sub.contains (CanDraw.graph q218) (El.pair (Stage.view (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37 (ieval q41 q217))))))) q242 q244)
                                        (Stage.view (q21 (ieval q24 (ieval q29 (ieval q33 (ieval q37 (ieval q41 q217)))))) q250 q252)) → Stage.view (q21 (ieval q24 (ieval q29 (ieval q33 (ieval q37
                                        (ieval q41 q217)))))) q246 q248 = Stage.view (q21 (ieval q24 (ieval q29 (ieval q33 (ieval q37 (ieval q41 q217)))))) q250 q252) (@propext _ _
                                        (@CanDraw.mem_graph qi1 z qi2 _ _ q242 q246 _ _ _ _ _ _ _ q218 q244 q248)) :); have q255 := (@congrArg _ Prop _ _ (fun _a => Tint (q34 (ieval q37 (ieval q41 q217))) (Rod.paint (q42 q217) (dyeHot z (q4
                                        (ieval q8 (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37 (ieval q41 q217)))))))) q242)) (dyeHot z (q4 (ieval q8 (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37
                                        (ieval q41 q217)))))))) q246) → _a → Stage.view (q21 (ieval q24 (ieval q29 (ieval q33 (ieval q37 (ieval q41 q217)))))) q246 q248 = Stage.view (q21 (ieval q24 (ieval q29 (ieval q33 (ieval q37
                                        (ieval q41 q217)))))) q250 q252) (@propext _ _ (@CanDraw.mem_graph qi1 z qi2 _ _ q242 q250 _ _ _ _ _ _ _ q218 q244 q252)) :); have q256 := (propext (@Fits.tint qi1 z qi2 _ _ _ _
                                        (@Model.toFits qi1 z _ _ _ _ (@CanDraw.target qi1 z _ _ _ _ _ _ _ _ q218)) _ q246 q250 q248 q252) :); have q257 := (@congrArg _ Prop _ _ (fun _a => Tint (q34 (ieval q37 (ieval q41 q217))) (Rod.paint
                                        (q42 q217) (dyeHot z (q4 (ieval q8 (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37 (ieval q41 q217)))))))) q242)) (dyeHot z (q4 (ieval q8 (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37
                                        (ieval q41 q217)))))))) q246) → Tint (q34 (ieval q37 (ieval q41 q217))) (Rod.paint (q42 q217) (dyeHot z (q4 (ieval q8 (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37
                                        (ieval q41 q217)))))))) q242)) (dyeHot z (q4 (ieval q8 (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37 (ieval q41 q217)))))))) q250) → _a) (Eq.symm q256) :); have q262 := (Eq.mpr (id q254)
                                        (Eq.mpr (id q255) (Eq.mpr (id q257) q261)) :); (@Eq.ndrec _ _ (fun ⦃c⦄ => Sub.contains (CanDraw.graph q218) (El.pair (Stage.view (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37
                                        (ieval q41 q217))))))) q242 q244) (Stage.view (q21 (ieval q24 (ieval q29 (ieval q33 (ieval q37 (ieval q41 q217)))))) q246 q248)) → Sub.contains (CanDraw.graph q218) (El.pair (Stage.view (q9 (ieval q20
                                        (ieval q24 (ieval q29 (ieval q33 (ieval q37 (ieval q41 q217))))))) q242 q244) c) → Stage.view (q21 (ieval q24 (ieval q29 (ieval q33 (ieval q37 (ieval q41 q217)))))) q246 q248 = c) q262 _
                                        (@Eq.symm _ q241 _ q253) :) :); (@Exists.casesOn _ _ (fun x => Sub.contains (CanDraw.graph q218) (El.pair (Stage.view (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37
                                        (ieval q41 q217))))))) q242 q244) (Stage.view (q21 (ieval q24 (ieval q29 (ieval q33 (ieval q37 (ieval q41 q217)))))) q246 q248)) → Sub.contains (CanDraw.graph q218) (El.pair (Stage.view (q9 (ieval q20
                                        (ieval q24 (ieval q29 (ieval q33 (ieval q37 (ieval q41 q217))))))) q242 q244) q241) → Stage.view (q21 (ieval q24 (ieval q29 (ieval q33 (ieval q37
                                        (ieval q41 q217)))))) q246 q248 = q241) q251 q264 :) :); have q267 := (@Exists.casesOn _ _ (fun x => Sub.contains (CanDraw.graph q218) (El.pair (Stage.view (q9 (ieval q20 (ieval q24 (ieval q29
                                        (ieval q33 (ieval q37 (ieval q41 q217))))))) q242 q244) (Stage.view (q21 (ieval q24 (ieval q29 (ieval q33 (ieval q37 (ieval q41 q217)))))) q246 q248)) → Sub.contains (CanDraw.graph q218) (El.pair
                                        (Stage.view (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37 (ieval q41 q217))))))) q242 q244) q241) → Stage.view (q21 (ieval q24 (ieval q29 (ieval q33 (ieval q37
                                        (ieval q41 q217)))))) q246 q248 = q241) (@Stage.rep qi1 z qi2 _ _ q241) q266 :); (@Eq.ndrec _ _ (fun ⦃b⦄ => Sub.contains (CanDraw.graph q218) (El.pair (Stage.view (q9 (ieval q20 (ieval q24 (ieval q29
                                        (ieval q33 (ieval q37 (ieval q41 q217))))))) q242 q244) b) → Sub.contains (CanDraw.graph q218) (El.pair (Stage.view (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37
                                        (ieval q41 q217))))))) q242 q244) q241) → b = q241) q267 _ (@Eq.symm _ q240 _ q249) :) :); (@Exists.casesOn _ _ (fun x => Sub.contains (CanDraw.graph q218) (El.pair (Stage.view (q9 (ieval q20
                                        (ieval q24 (ieval q29 (ieval q33 (ieval q37 (ieval q41 q217))))))) q242 q244) q240) → Sub.contains (CanDraw.graph q218) (El.pair (Stage.view (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37
                                        (ieval q41 q217))))))) q242 q244) q241) → q240 = q241) q247 q269 :) :); have q272 := (@Exists.casesOn _ _ (fun x => Sub.contains (CanDraw.graph q218) (El.pair (Stage.view (q9 (ieval q20 (ieval q24
                                        (ieval q29 (ieval q33 (ieval q37 (ieval q41 q217))))))) q242 q244) q240) → Sub.contains (CanDraw.graph q218) (El.pair (Stage.view (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37
                                        (ieval q41 q217))))))) q242 q244) q241) → q240 = q241) (@Stage.rep qi1 z qi2 _ _ q240) q271 :); (@Eq.ndrec _ _ (fun ⦃a⦄ => Sub.contains (CanDraw.graph q218) (El.pair a q240) → Sub.contains
                                        (CanDraw.graph q218) (El.pair a q241) → q240 = q241) q272 _ (@Eq.symm _ q239 _ q245) :) :); (@Exists.casesOn _ _ (fun x => Sub.contains (CanDraw.graph q218) (El.pair q239 q240) → Sub.contains
                                        (CanDraw.graph q218) (El.pair q239 q241) → q240 = q241) q243 q274 :) :); (@Exists.casesOn _ _ (fun x => Sub.contains (CanDraw.graph q218) (El.pair q239 q240) → Sub.contains (CanDraw.graph q218)
                                        (El.pair q239 q241) → q240 = q241) (@Stage.rep qi1 z qi2 _ _ q239) q276 :) :); (Sub.IsGraph.mk q238 q278 :) :); (@plot_fun q40 (fun i => CanDraw (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33
                                        (ieval q37 (ieval q41 i))))))) (q21 (ieval q24 (ieval q29 (ieval q33 (ieval q37 (ieval q41 i)))))) (q25 (ieval q29 (ieval q33 (ieval q37 (ieval q41 i))))) (q30 (ieval q33 (ieval q37 (ieval q41 i))))
                                        (q34 (ieval q37 (ieval q41 i))) (q38 (ieval q41 i)) (q42 i)) (fun i x => Hom (Stage.obj (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37 (ieval q41 i)))))))) (Stage.obj (q21 (ieval q24
                                        (ieval q29 (ieval q33 (ieval q37 (ieval q41 i)))))))) (trivialSpace Unit) q17 (fun i => instLawTrivialSpaceUnit (CanDraw (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37 (ieval q41 i)))))))
                                        (q21 (ieval q24 (ieval q29 (ieval q33 (ieval q37 (ieval q41 i)))))) (q25 (ieval q29 (ieval q33 (ieval q37 (ieval q41 i))))) (q30 (ieval q33 (ieval q37 (ieval q41 i)))) (q34 (ieval q37 (ieval q41 i)))
                                        (q38 (ieval q41 i)) (q42 i))) (fun i x => Hom.instLawZoneSpace) (fun i h =>
                                        { graph := { zone := (prod (Stage.obj (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37 (ieval q41 i)))))))) (Stage.obj (q21 (ieval q24 (ieval q29 (ieval q33 (ieval q37
                                                       (ieval q41 i)))))))).num ⊓ hotPair z (scrHot (q34 (ieval q37 (ieval q41 i))) (q42 i)), lo := q213 i h, hi := q216 i }, isGraph := q279 i h }) q209 :) :); have q287 := (fun
                                        (q283 : NSA.Obj.El q36.obj) {q284 : Pen q12 (q4 (ieval q8 (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37 q283)))))))} (q285 : CanDraw (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33
                                        (ieval q37 q283)))))) (q21 (ieval q24 (ieval q29 (ieval q33 (ieval q37 q283))))) (q25 (ieval q29 (ieval q33 (ieval q37 q283)))) (q30 (ieval q33 (ieval q37 q283))) (q34 (ieval q37 q283))
                                        (q38 q283) q284) => le_inf (@le q14 q15 q16 _) (@CanDraw.den qi1 z qi2 _ _ _ _ _ _ _ q284 q285) :); have q291 := (fun (q288 : NSA.Obj.El q36.obj) {q289 : Pen q12 (q4 (ieval q8 (ieval q20 (ieval q24
                                        (ieval q29 (ieval q33 (ieval q37 q288)))))))} => @inf_le_left (q16.Zone (prod (Stage.obj (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37 q288))))))) (Stage.obj (q21 (ieval q24 (ieval q29
                                        (ieval q33 (ieval q37 q288))))))).wire) Zone.instLattice.toSemilatticeInf ((prod (Stage.obj (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37 q288))))))) (Stage.obj (q21 (ieval q24 (ieval q29
                                        (ieval q33 (ieval q37 q288))))))).num) (hotPair z (scrHot (q34 (ieval q37 q288)) q289)) :); have q355 := (fun (q292 : NSA.Obj.El q36.obj) {q293 : Pen q12 (q4 (ieval q8 (ieval q20 (ieval q24 (ieval q29
                                        (ieval q33 (ieval q37 q292)))))))} (q294 : CanDraw (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37 q292)))))) (q21 (ieval q24 (ieval q29 (ieval q33 (ieval q37 q292))))) (q25 (ieval q29
                                        (ieval q33 (ieval q37 q292)))) (q30 (ieval q33 (ieval q37 q292))) (q34 (ieval q37 q292)) (q38 q292) q293) => have q314 := (fun (q295 : El (Stage.obj (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33
                                        (ieval q37 q292))))))) ⊤) => have q312 := (fun (q296 : q16.Pin ⊤ (Stage.obj (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37 q292))))))).wire) (q297 : ∃ (h : Zone.contains (Stage.obj (q9
                                        (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37 q292))))))).num q296), q295 = Stage.view (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37 q292)))))) q296 h) => have q310 := (fun
                                        (q298 : Zone.contains (Stage.obj (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37 q292))))))).num q296) (q299 : q295 = Stage.view (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33
                                        (ieval q37 q292)))))) q296 q298) => have q307 := (fun (q300 : q16.Pin ⊤ q129) (q301 : Zone.contains (q21 (ieval q24 (ieval q29 (ieval q33 (ieval q37 q292))))).num q300 ∧ Tint (q34 (ieval q37 q292))
                                        (Rod.paint q293 (dyeHot z (q4 (ieval q8 (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37 q292))))))) q296)) (dyeHot z (q4 (ieval q8 (ieval q20 (ieval q24 (ieval q29 (ieval q33
                                        (ieval q37 q292))))))) q300)) => have q305 := (fun (q302 : Zone.contains (q21 (ieval q24 (ieval q29 (ieval q33 (ieval q37 q292))))).num q300) (q303 : Tint (q34 (ieval q37 q292)) (Rod.paint q293
                                        (dyeHot z (q4 (ieval q8 (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37 q292))))))) q296)) (dyeHot z (q4 (ieval q8 (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37 q292))))))) q300)) =>
                                        @Exists.intro (El (Stage.obj (q21 (ieval q24 (ieval q29 (ieval q33 (ieval q37 q292)))))) ⊤) (fun y => Sub.contains (CanDraw.graph q294) (El.pair (Stage.view (q9 (ieval q20 (ieval q24 (ieval q29
                                        (ieval q33 (ieval q37 q292)))))) q296 q298) y)) (Stage.view (q21 (ieval q24 (ieval q29 (ieval q33 (ieval q37 q292))))) q300 q302) (@Iff.mpr _ _
                                        (@CanDraw.mem_graph qi1 z qi2 _ _ q296 q300 _ _ _ _ _ _ q293 q294 q298 q302) q303) :); (@And.casesOn _ _ (fun x => ∃ y, Sub.contains (CanDraw.graph q294) (El.pair (Stage.view (q9 (ieval q20 (ieval q24
                                        (ieval q29 (ieval q33 (ieval q37 q292)))))) q296 q298) y)) q301 q305 :) :); have q308 := (@Exists.casesOn _ _ (fun x => ∃ y, Sub.contains (CanDraw.graph q294) (El.pair (Stage.view (q9 (ieval q20
                                        (ieval q24 (ieval q29 (ieval q33 (ieval q37 q292)))))) q296 q298) y)) (@CanDraw.total qi1 z qi2 _ _ q296 _ _ _ _ _ _ q293 q294 q298) q307 :); (@Eq.ndrec (Stage.El (q9 (ieval q20 (ieval q24 (ieval q29
                                        (ieval q33 (ieval q37 q292)))))) ⊤) (Stage.view (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37 q292)))))) q296 q298) (fun u => ∃ y, Sub.contains (CanDraw.graph q294)
                                        (El.pair u y)) q308 q295 (@Eq.symm _ q295 _ q299) :) :); (@Exists.casesOn _ _ (fun x => ∃ y, Sub.contains (CanDraw.graph q294) (El.pair q295 y)) q297 q310 :) :); (@Exists.casesOn _ _ (fun x =>
                                        ∃ y, Sub.contains (CanDraw.graph q294) (El.pair q295 y)) (@Stage.rep qi1 z qi2 _ _ q295) q312 :) :); have q354 := (fun ⦃q315 : El (Stage.obj (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33
                                        (ieval q37 q292))))))) ⊤⦄ ⦃q316 : El (Stage.obj (q21 (ieval q24 (ieval q29 (ieval q33 (ieval q37 q292)))))) ⊤⦄ ⦃q317 : El (Stage.obj (q21 (ieval q24 (ieval q29 (ieval q33 (ieval q37 q292)))))) ⊤⦄ =>
                                        have q352 := (fun (q318 : q16.Pin ⊤ (Stage.obj (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37 q292))))))).wire) (q319 : ∃ (h : Zone.contains (Stage.obj (q9 (ieval q20 (ieval q24 (ieval q29
                                        (ieval q33 (ieval q37 q292))))))).num q318), q315 = Stage.view (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37 q292)))))) q318 h) => have q350 := (fun (q320 : Zone.contains (Stage.obj (q9
                                        (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37 q292))))))).num q318) (q321 : q315 = Stage.view (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37 q292)))))) q318 q320) =>
                                        have q347 := (fun (q322 : q16.Pin ⊤ (Stage.obj (q21 (ieval q24 (ieval q29 (ieval q33 (ieval q37 q292)))))).wire) (q323 : ∃ (h : Zone.contains (Stage.obj (q21 (ieval q24 (ieval q29 (ieval q33
                                        (ieval q37 q292)))))).num q322), q316 = Stage.view (q21 (ieval q24 (ieval q29 (ieval q33 (ieval q37 q292))))) q322 h) => have q345 := (fun (q324 : Zone.contains (Stage.obj (q21 (ieval q24 (ieval q29
                                        (ieval q33 (ieval q37 q292)))))).num q322) (q325 : q316 = Stage.view (q21 (ieval q24 (ieval q29 (ieval q33 (ieval q37 q292))))) q322 q324) => have q342 := (fun (q326 : q16.Pin ⊤ (Stage.obj (q21
                                        (ieval q24 (ieval q29 (ieval q33 (ieval q37 q292)))))).wire) (q327 : ∃ (h : Zone.contains (Stage.obj (q21 (ieval q24 (ieval q29 (ieval q33 (ieval q37 q292)))))).num q326), q317 = Stage.view (q21
                                        (ieval q24 (ieval q29 (ieval q33 (ieval q37 q292))))) q326 h) => have q337 := (fun (q334 : Tint (q34 (ieval q37 q292)) (Rod.paint q293 (dyeHot z (q4 (ieval q8 (ieval q20 (ieval q24 (ieval q29
                                        (ieval q33 (ieval q37 q292))))))) q318)) (dyeHot z (q4 (ieval q8 (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37 q292))))))) q322)) (q335 : Tint (q34 (ieval q37 q292)) (Rod.paint q293 (dyeHot z
                                        (q4 (ieval q8 (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37 q292))))))) q318)) (dyeHot z (q4 (ieval q8 (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37 q292))))))) q326)) =>
                                        @Tint.trans qi1 _ _ _ _ _ _ _ (@Tint.symm qi1 z _ _ _ _ _ q334) q335 :); have q340 := (fun (q328 : Zone.contains (Stage.obj (q21 (ieval q24 (ieval q29 (ieval q33 (ieval q37 q292)))))).num q326)
                                        (q329 : q317 = Stage.view (q21 (ieval q24 (ieval q29 (ieval q33 (ieval q37 q292))))) q326 q328) => have q330 := (@congrArg _ Prop _ _ (fun _a => _a → Sub.contains (CanDraw.graph q294) (El.pair
                                        (Stage.view (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37 q292)))))) q318 q320) (Stage.view (q21 (ieval q24 (ieval q29 (ieval q33 (ieval q37 q292))))) q326 q328)) → Stage.view (q21
                                        (ieval q24 (ieval q29 (ieval q33 (ieval q37 q292))))) q322 q324 = Stage.view (q21 (ieval q24 (ieval q29 (ieval q33 (ieval q37 q292))))) q326 q328) (@propext _ _
                                        (@CanDraw.mem_graph qi1 z qi2 _ _ q318 q322 _ _ _ _ _ _ q293 q294 q320 q324)) :); have q331 := (@congrArg _ Prop _ _ (fun _a => Tint (q34 (ieval q37 q292)) (Rod.paint q293 (dyeHot z (q4 (ieval q8
                                        (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37 q292))))))) q318)) (dyeHot z (q4 (ieval q8 (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37 q292))))))) q322) → _a → Stage.view (q21
                                        (ieval q24 (ieval q29 (ieval q33 (ieval q37 q292))))) q322 q324 = Stage.view (q21 (ieval q24 (ieval q29 (ieval q33 (ieval q37 q292))))) q326 q328) (@propext _ _
                                        (@CanDraw.mem_graph qi1 z qi2 _ _ q318 q326 _ _ _ _ _ _ q293 q294 q320 q328)) :); have q332 := (propext (@Fits.tint qi1 z qi2 _ _ _ _ (@Model.toFits qi1 z _ _ _ _
                                        (@CanDraw.target qi1 z _ _ _ _ _ _ _ q293 q294)) _ q322 q326 q324 q328) :); have q333 := (@congrArg _ Prop _ _ (fun _a => Tint (q34 (ieval q37 q292)) (Rod.paint q293 (dyeHot z (q4 (ieval q8 (ieval q20
                                        (ieval q24 (ieval q29 (ieval q33 (ieval q37 q292))))))) q318)) (dyeHot z (q4 (ieval q8 (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37 q292))))))) q322) → Tint (q34 (ieval q37 q292))
                                        (Rod.paint q293 (dyeHot z (q4 (ieval q8 (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37 q292))))))) q318)) (dyeHot z (q4 (ieval q8 (ieval q20 (ieval q24 (ieval q29 (ieval q33
                                        (ieval q37 q292))))))) q326) → _a) (Eq.symm q332) :); have q338 := (Eq.mpr (id q330) (Eq.mpr (id q331) (Eq.mpr (id q333) q337)) :); (@Eq.ndrec _ _ (fun ⦃c⦄ => Sub.contains (CanDraw.graph q294)
                                        (El.pair (Stage.view (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37 q292)))))) q318 q320) (Stage.view (q21 (ieval q24 (ieval q29 (ieval q33 (ieval q37 q292))))) q322 q324)) → Sub.contains
                                        (CanDraw.graph q294) (El.pair (Stage.view (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37 q292)))))) q318 q320) c) → Stage.view (q21 (ieval q24 (ieval q29 (ieval q33
                                        (ieval q37 q292))))) q322 q324 = c) q338 _ (@Eq.symm _ q317 _ q329) :) :); (@Exists.casesOn _ _ (fun x => Sub.contains (CanDraw.graph q294) (El.pair (Stage.view (q9 (ieval q20 (ieval q24 (ieval q29
                                        (ieval q33 (ieval q37 q292)))))) q318 q320) (Stage.view (q21 (ieval q24 (ieval q29 (ieval q33 (ieval q37 q292))))) q322 q324)) → Sub.contains (CanDraw.graph q294) (El.pair (Stage.view (q9 (ieval q20
                                        (ieval q24 (ieval q29 (ieval q33 (ieval q37 q292)))))) q318 q320) q317) → Stage.view (q21 (ieval q24 (ieval q29 (ieval q33 (ieval q37 q292))))) q322 q324 = q317) q327 q340 :) :);
                                        have q343 := (@Exists.casesOn _ _ (fun x => Sub.contains (CanDraw.graph q294) (El.pair (Stage.view (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37 q292)))))) q318 q320) (Stage.view (q21
                                        (ieval q24 (ieval q29 (ieval q33 (ieval q37 q292))))) q322 q324)) → Sub.contains (CanDraw.graph q294) (El.pair (Stage.view (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33
                                        (ieval q37 q292)))))) q318 q320) q317) → Stage.view (q21 (ieval q24 (ieval q29 (ieval q33 (ieval q37 q292))))) q322 q324 = q317) (@Stage.rep qi1 z qi2 _ _ q317) q342 :); (@Eq.ndrec _ _ (fun ⦃b⦄ =>
                                        Sub.contains (CanDraw.graph q294) (El.pair (Stage.view (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37 q292)))))) q318 q320) b) → Sub.contains (CanDraw.graph q294) (El.pair (Stage.view (q9
                                        (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37 q292)))))) q318 q320) q317) → b = q317) q343 _ (@Eq.symm _ q316 _ q325) :) :); (@Exists.casesOn _ _ (fun x => Sub.contains (CanDraw.graph q294)
                                        (El.pair (Stage.view (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37 q292)))))) q318 q320) q316) → Sub.contains (CanDraw.graph q294) (El.pair (Stage.view (q9 (ieval q20 (ieval q24
                                        (ieval q29 (ieval q33 (ieval q37 q292)))))) q318 q320) q317) → q316 = q317) q323 q345 :) :); have q348 := (@Exists.casesOn _ _ (fun x => Sub.contains (CanDraw.graph q294) (El.pair (Stage.view (q9
                                        (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37 q292)))))) q318 q320) q316) → Sub.contains (CanDraw.graph q294) (El.pair (Stage.view (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33
                                        (ieval q37 q292)))))) q318 q320) q317) → q316 = q317) (@Stage.rep qi1 z qi2 _ _ q316) q347 :); (@Eq.ndrec _ _ (fun ⦃a⦄ => Sub.contains (CanDraw.graph q294) (El.pair a q316) → Sub.contains
                                        (CanDraw.graph q294) (El.pair a q317) → q316 = q317) q348 _ (@Eq.symm _ q315 _ q321) :) :); (@Exists.casesOn _ _ (fun x => Sub.contains (CanDraw.graph q294) (El.pair q315 q316) → Sub.contains
                                        (CanDraw.graph q294) (El.pair q315 q317) → q316 = q317) q319 q350 :) :); (@Exists.casesOn _ _ (fun x => Sub.contains (CanDraw.graph q294) (El.pair q315 q316) → Sub.contains (CanDraw.graph q294)
                                        (El.pair q315 q317) → q316 = q317) (@Stage.rep qi1 z qi2 _ _ q315) q352 :) :); (Sub.IsGraph.mk q314 q354 :) :); (@plot_fun q36 (fun i => Pen q12 (q4 (ieval q8 (ieval q20 (ieval q24 (ieval q29
                                        (ieval q33 (ieval q37 i)))))))) (fun i x => CanDraw (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37 i)))))) (q21 (ieval q24 (ieval q29 (ieval q33 (ieval q37 i))))) (q25 (ieval q29
                                        (ieval q33 (ieval q37 i)))) (q30 (ieval q33 (ieval q37 i))) (q34 (ieval q37 i)) (q38 i) x → Hom (Stage.obj (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37 i))))))) (Stage.obj (q21
                                        (ieval q24 (ieval q29 (ieval q33 (ieval q37 i))))))) q6 q282 (fun i => instLawElInternalSpaceDyn (rods q12 (q4 (ieval q8 (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37 i))))))) q27 q27))
                                        (fun i x => instLawForallHom) (fun i {r} h => { graph := { zone := (prod (Stage.obj (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33 (ieval q37 i))))))) (Stage.obj (q21 (ieval q24 (ieval q29 (ieval q33
                                                                                                     (ieval q37 i))))))).num ⊓ hotPair z (scrHot (q34 (ieval q37 i)) r), lo := q287 i h, hi := q291 i }, isGraph := q355 i h }) q281 :) :);
                                        have q364 := (fun (q359 : NSA.Obj.El q32.obj) {q360 : soil q12 (q4 (ieval q8 (ieval q20 (ieval q24 (ieval q29 (ieval q33 q359))))))} {q361 : Pen q12 (q4 (ieval q8 (ieval q20 (ieval q24 (ieval q29
                                        (ieval q33 q359))))))} (q362 : CanDraw (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33 q359))))) (q21 (ieval q24 (ieval q29 (ieval q33 q359)))) (q25 (ieval q29 (ieval q33 q359))) (q30
                                        (ieval q33 q359)) (q34 q359) q360 q361) => le_inf (@le q14 q15 q16 _) (@CanDraw.den qi1 z qi2 _ _ _ _ _ _ q360 q361 q362) :); have q368 := (fun (q365 : NSA.Obj.El q32.obj) {q366 : Pen q12 (q4
                                        (ieval q8 (ieval q20 (ieval q24 (ieval q29 (ieval q33 q365))))))} => @inf_le_left (q16.Zone (prod (Stage.obj (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33 q365)))))) (Stage.obj (q21 (ieval q24
                                        (ieval q29 (ieval q33 q365)))))).wire) Zone.instLattice.toSemilatticeInf ((prod (Stage.obj (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33 q365)))))) (Stage.obj (q21 (ieval q24 (ieval q29
                                        (ieval q33 q365)))))).num) (hotPair z (scrHot (q34 q365) q366)) :); have q435 := (fun (q369 : NSA.Obj.El q32.obj) {q370 : soil q12 (q4 (ieval q8 (ieval q20 (ieval q24 (ieval q29
                                        (ieval q33 q369))))))} {q371 : Pen q12 (q4 (ieval q8 (ieval q20 (ieval q24 (ieval q29 (ieval q33 q369))))))} (q372 : CanDraw (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33 q369))))) (q21 (ieval q24
                                        (ieval q29 (ieval q33 q369)))) (q25 (ieval q29 (ieval q33 q369))) (q30 (ieval q33 q369)) (q34 q369) q370 q371) => have q392 := (fun (q373 : El (Stage.obj (q9 (ieval q20 (ieval q24 (ieval q29
                                        (ieval q33 q369)))))) ⊤) => have q390 := (fun (q374 : q16.Pin ⊤ (Stage.obj (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33 q369)))))).wire) (q375 : ∃ (h : Zone.contains (Stage.obj (q9 (ieval q20
                                        (ieval q24 (ieval q29 (ieval q33 q369)))))).num q374), q373 = Stage.view (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33 q369))))) q374 h) => have q388 := (fun (q376 : Zone.contains (Stage.obj (q9
                                        (ieval q20 (ieval q24 (ieval q29 (ieval q33 q369)))))).num q374) (q377 : q373 = Stage.view (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33 q369))))) q374 q376) => have q385 := (fun
                                        (q378 : q16.Pin ⊤ q129) (q379 : Zone.contains (q21 (ieval q24 (ieval q29 (ieval q33 q369)))).num q378 ∧ Tint (q34 q369) (Rod.paint q371 (dyeHot z (q4 (ieval q8 (ieval q20 (ieval q24 (ieval q29
                                        (ieval q33 q369)))))) q374)) (dyeHot z (q4 (ieval q8 (ieval q20 (ieval q24 (ieval q29 (ieval q33 q369)))))) q378)) => have q383 := (fun (q380 : Zone.contains (q21 (ieval q24 (ieval q29
                                        (ieval q33 q369)))).num q378) (q381 : Tint (q34 q369) (Rod.paint q371 (dyeHot z (q4 (ieval q8 (ieval q20 (ieval q24 (ieval q29 (ieval q33 q369)))))) q374)) (dyeHot z (q4 (ieval q8 (ieval q20
                                        (ieval q24 (ieval q29 (ieval q33 q369)))))) q378)) => @Exists.intro (El (Stage.obj (q21 (ieval q24 (ieval q29 (ieval q33 q369))))) ⊤) (fun y => Sub.contains (CanDraw.graph q372) (El.pair (Stage.view
                                        (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33 q369))))) q374 q376) y)) (Stage.view (q21 (ieval q24 (ieval q29 (ieval q33 q369)))) q378 q380) (@Iff.mpr _ _
                                        (@CanDraw.mem_graph qi1 z qi2 _ _ q374 q378 _ _ _ _ _ q370 q371 q372 q376 q380) q381) :); (@And.casesOn _ _ (fun x => ∃ y, Sub.contains (CanDraw.graph q372) (El.pair (Stage.view (q9 (ieval q20
                                        (ieval q24 (ieval q29 (ieval q33 q369))))) q374 q376) y)) q379 q383 :) :); have q386 := (@Exists.casesOn _ _ (fun x => ∃ y, Sub.contains (CanDraw.graph q372) (El.pair (Stage.view (q9 (ieval q20
                                        (ieval q24 (ieval q29 (ieval q33 q369))))) q374 q376) y)) (@CanDraw.total qi1 z qi2 _ _ q374 _ _ _ _ _ q370 q371 q372 q376) q385 :); (@Eq.ndrec (Stage.El (q9 (ieval q20 (ieval q24 (ieval q29
                                        (ieval q33 q369))))) ⊤) (Stage.view (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33 q369))))) q374 q376) (fun u => ∃ y, Sub.contains (CanDraw.graph q372) (El.pair u y)) q386 q373
                                        (@Eq.symm _ q373 _ q377) :) :); (@Exists.casesOn _ _ (fun x => ∃ y, Sub.contains (CanDraw.graph q372) (El.pair q373 y)) q375 q388 :) :); (@Exists.casesOn _ _ (fun x => ∃ y, Sub.contains
                                        (CanDraw.graph q372) (El.pair q373 y)) (@Stage.rep qi1 z qi2 _ _ q373) q390 :) :); have q434 := (fun ⦃q393 : El (Stage.obj (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33 q369)))))) ⊤⦄ ⦃q394 : El
                                        (Stage.obj (q21 (ieval q24 (ieval q29 (ieval q33 q369))))) ⊤⦄ ⦃q395 : El (Stage.obj (q21 (ieval q24 (ieval q29 (ieval q33 q369))))) ⊤⦄ => have q400 := (@Stage.rep qi1 _ qi2 ⊤ (q21 (ieval q24
                                        (ieval q29 (ieval q33 q369)))) q394 :); have q405 := (@Stage.rep qi1 _ qi2 ⊤ (q21 (ieval q24 (ieval q29 (ieval q33 q369)))) q395 :); have q432 := (fun (q396 : q16.Pin ⊤ (Stage.obj (q9 (ieval q20
                                        (ieval q24 (ieval q29 (ieval q33 q369)))))).wire) (q397 : ∃ (h : Zone.contains (Stage.obj (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33 q369)))))).num q396), q393 = Stage.view (q9 (ieval q20
                                        (ieval q24 (ieval q29 (ieval q33 q369))))) q396 h) => have q430 := (fun (q398 : Zone.contains (Stage.obj (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33 q369)))))).num q396) (q399 : q393 = Stage.view
                                        (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33 q369))))) q396 q398) => have q427 := (fun (q401 : q16.Pin ⊤ (Stage.obj (q21 (ieval q24 (ieval q29 (ieval q33 q369))))).wire)
                                        (q402 : ∃ (h : Zone.contains (Stage.obj (q21 (ieval q24 (ieval q29 (ieval q33 q369))))).num q401), q394 = Stage.view (q21 (ieval q24 (ieval q29 (ieval q33 q369)))) q401 h) => have q425 := (fun
                                        (q403 : Zone.contains (Stage.obj (q21 (ieval q24 (ieval q29 (ieval q33 q369))))).num q401) (q404 : q394 = Stage.view (q21 (ieval q24 (ieval q29 (ieval q33 q369)))) q401 q403) => have q422 := (fun
                                        (q406 : q16.Pin ⊤ (Stage.obj (q21 (ieval q24 (ieval q29 (ieval q33 q369))))).wire) (q407 : ∃ (h : Zone.contains (Stage.obj (q21 (ieval q24 (ieval q29 (ieval q33 q369))))).num q406), q395 = Stage.view
                                        (q21 (ieval q24 (ieval q29 (ieval q33 q369)))) q406 h) => have q417 := (fun (q414 : Tint (q34 q369) (Rod.paint q371 (dyeHot z (q4 (ieval q8 (ieval q20 (ieval q24 (ieval q29
                                        (ieval q33 q369)))))) q396)) (dyeHot z (q4 (ieval q8 (ieval q20 (ieval q24 (ieval q29 (ieval q33 q369)))))) q401)) (q415 : Tint (q34 q369) (Rod.paint q371 (dyeHot z (q4 (ieval q8 (ieval q20 (ieval q24
                                        (ieval q29 (ieval q33 q369)))))) q396)) (dyeHot z (q4 (ieval q8 (ieval q20 (ieval q24 (ieval q29 (ieval q33 q369)))))) q406)) => @Tint.trans qi1 _ _ _ _ _ _ _
                                        (@Tint.symm qi1 z _ _ _ _ _ q414) q415 :); have q420 := (fun (q408 : Zone.contains (Stage.obj (q21 (ieval q24 (ieval q29 (ieval q33 q369))))).num q406) (q409 : q395 = Stage.view (q21 (ieval q24
                                        (ieval q29 (ieval q33 q369)))) q406 q408) => have q410 := (@congrArg _ Prop _ _ (fun _a => _a → Sub.contains (CanDraw.graph q372) (El.pair (Stage.view (q9 (ieval q20 (ieval q24 (ieval q29
                                        (ieval q33 q369))))) q396 q398) (Stage.view (q21 (ieval q24 (ieval q29 (ieval q33 q369)))) q406 q408)) → Stage.view (q21 (ieval q24 (ieval q29 (ieval q33 q369)))) q401 q403 = Stage.view (q21
                                        (ieval q24 (ieval q29 (ieval q33 q369)))) q406 q408) (@propext _ _ (@CanDraw.mem_graph qi1 z qi2 _ _ q396 q401 _ _ _ _ _ q370 q371 q372 q398 q403)) :); have q411 := (@congrArg _ Prop _ _ (fun _a =>
                                        Tint (q34 q369) (Rod.paint q371 (dyeHot z (q4 (ieval q8 (ieval q20 (ieval q24 (ieval q29 (ieval q33 q369)))))) q396)) (dyeHot z (q4 (ieval q8 (ieval q20 (ieval q24 (ieval q29
                                        (ieval q33 q369)))))) q401) → _a → Stage.view (q21 (ieval q24 (ieval q29 (ieval q33 q369)))) q401 q403 = Stage.view (q21 (ieval q24 (ieval q29 (ieval q33 q369)))) q406 q408) (@propext _ _
                                        (@CanDraw.mem_graph qi1 z qi2 _ _ q396 q406 _ _ _ _ _ q370 q371 q372 q398 q408)) :); have q412 := (propext (@Fits.tint qi1 z qi2 _ _ q370 _ (@Model.toFits qi1 z _ _ _ q370
                                        (@CanDraw.target qi1 z _ _ _ _ _ _ q370 q371 q372)) _ q401 q406 q403 q408) :); have q413 := (@congrArg _ Prop _ _ (fun _a => Tint (q34 q369) (Rod.paint q371 (dyeHot z (q4 (ieval q8 (ieval q20
                                        (ieval q24 (ieval q29 (ieval q33 q369)))))) q396)) (dyeHot z (q4 (ieval q8 (ieval q20 (ieval q24 (ieval q29 (ieval q33 q369)))))) q401) → Tint (q34 q369) (Rod.paint q371 (dyeHot z (q4 (ieval q8
                                        (ieval q20 (ieval q24 (ieval q29 (ieval q33 q369)))))) q396)) (dyeHot z (q4 (ieval q8 (ieval q20 (ieval q24 (ieval q29 (ieval q33 q369)))))) q406) → _a) (Eq.symm q412) :); have q418 := (Eq.mpr
                                        (id q410) (Eq.mpr (id q411) (Eq.mpr (id q413) q417)) :); (@Eq.ndrec _ _ (fun ⦃c⦄ => Sub.contains (CanDraw.graph q372) (El.pair (Stage.view (q9 (ieval q20 (ieval q24 (ieval q29
                                        (ieval q33 q369))))) q396 q398) (Stage.view (q21 (ieval q24 (ieval q29 (ieval q33 q369)))) q401 q403)) → Sub.contains (CanDraw.graph q372) (El.pair (Stage.view (q9 (ieval q20 (ieval q24 (ieval q29
                                        (ieval q33 q369))))) q396 q398) c) → Stage.view (q21 (ieval q24 (ieval q29 (ieval q33 q369)))) q401 q403 = c) q418 _ (@Eq.symm _ q395 _ q409) :) :); (@Exists.casesOn _ _ (fun x => Sub.contains
                                        (CanDraw.graph q372) (El.pair (Stage.view (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33 q369))))) q396 q398) (Stage.view (q21 (ieval q24 (ieval q29 (ieval q33 q369)))) q401 q403)) → Sub.contains
                                        (CanDraw.graph q372) (El.pair (Stage.view (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33 q369))))) q396 q398) q395) → Stage.view (q21 (ieval q24 (ieval q29
                                        (ieval q33 q369)))) q401 q403 = q395) q407 q420 :) :); have q423 := (@Exists.casesOn _ _ (fun x => Sub.contains (CanDraw.graph q372) (El.pair (Stage.view (q9 (ieval q20 (ieval q24 (ieval q29
                                        (ieval q33 q369))))) q396 q398) (Stage.view (q21 (ieval q24 (ieval q29 (ieval q33 q369)))) q401 q403)) → Sub.contains (CanDraw.graph q372) (El.pair (Stage.view (q9 (ieval q20 (ieval q24 (ieval q29
                                        (ieval q33 q369))))) q396 q398) q395) → Stage.view (q21 (ieval q24 (ieval q29 (ieval q33 q369)))) q401 q403 = q395) q405 q422 :); (@Eq.ndrec _ _ (fun ⦃b⦄ => Sub.contains (CanDraw.graph q372) (El.pair
                                        (Stage.view (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33 q369))))) q396 q398) b) → Sub.contains (CanDraw.graph q372) (El.pair (Stage.view (q9 (ieval q20 (ieval q24 (ieval q29
                                        (ieval q33 q369))))) q396 q398) q395) → b = q395) q423 _ (@Eq.symm _ q394 _ q404) :) :); (@Exists.casesOn _ _ (fun x => Sub.contains (CanDraw.graph q372) (El.pair (Stage.view (q9 (ieval q20 (ieval q24
                                        (ieval q29 (ieval q33 q369))))) q396 q398) q394) → Sub.contains (CanDraw.graph q372) (El.pair (Stage.view (q9 (ieval q20 (ieval q24 (ieval q29
                                        (ieval q33 q369))))) q396 q398) q395) → q394 = q395) q402 q425 :) :); have q428 := (@Exists.casesOn _ _ (fun x => Sub.contains (CanDraw.graph q372) (El.pair (Stage.view (q9 (ieval q20 (ieval q24
                                        (ieval q29 (ieval q33 q369))))) q396 q398) q394) → Sub.contains (CanDraw.graph q372) (El.pair (Stage.view (q9 (ieval q20 (ieval q24 (ieval q29
                                        (ieval q33 q369))))) q396 q398) q395) → q394 = q395) q400 q427 :); (@Eq.ndrec _ _ (fun ⦃a⦄ => Sub.contains (CanDraw.graph q372) (El.pair a q394) → Sub.contains (CanDraw.graph q372)
                                        (El.pair a q395) → q394 = q395) q428 _ (@Eq.symm _ q393 _ q399) :) :); (@Exists.casesOn _ _ (fun x => Sub.contains (CanDraw.graph q372) (El.pair q393 q394) → Sub.contains (CanDraw.graph q372)
                                        (El.pair q393 q395) → q394 = q395) q397 q430 :) :); (@Exists.casesOn _ _ (fun x => Sub.contains (CanDraw.graph q372) (El.pair q393 q394) → Sub.contains (CanDraw.graph q372)
                                        (El.pair q393 q395) → q394 = q395) (@Stage.rep qi1 z qi2 _ _ q393) q432 :) :); (Sub.IsGraph.mk q392 q434 :) :); (@plot_fun q32 (fun i => soil q12 (q4 (ieval q8 (ieval q20 (ieval q24 (ieval q29
                                        (ieval q33 i))))))) (fun i x => {r : Pen q12 (q4 (ieval q8 (ieval q20 (ieval q24 (ieval q29 (ieval q33 i))))))} → CanDraw (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33 i))))) (q21 (ieval q24
                                        (ieval q29 (ieval q33 i)))) (q25 (ieval q29 (ieval q33 i))) (q30 (ieval q33 i)) (q34 i) x r → Hom (Stage.obj (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33 i)))))) (Stage.obj (q21 (ieval q24
                                        (ieval q29 (ieval q33 i)))))) q6 q358 (fun i => instLawElInternalSpaceDyn (parcel q12 (q4 (ieval q8 (ieval q20 (ieval q24 (ieval q29 (ieval q33 i)))))) q27)) (fun i x => instLawForallHom)
                                        (fun i {Q} {r} h => { graph := { zone := (prod (Stage.obj (q9 (ieval q20 (ieval q24 (ieval q29 (ieval q33 i)))))) (Stage.obj (q21 (ieval q24 (ieval q29 (ieval q33 i)))))).num ⊓ hotPair z (scrHot
                                                                           (q34 i) r), lo := q364 i h, hi := q368 i }, isGraph := q435 i h }) q357 :) :); have q445 := (fun (q439 : NSA.Obj.El q28.obj) {q440 : soil q12 (q4 (ieval q8
                                        (ieval q20 (ieval q24 (ieval q29 q439)))))} {q441 : soil q12 (q4 (ieval q8 (ieval q20 (ieval q24 (ieval q29 q439)))))} {q442 : Pen q12 (q4 (ieval q8 (ieval q20 (ieval q24
                                        (ieval q29 q439)))))} (q443 : CanDraw (q9 (ieval q20 (ieval q24 (ieval q29 q439)))) (q21 (ieval q24 (ieval q29 q439))) (q25 (ieval q29 q439)) (q30 q439) q440 q441 q442) => le_inf (@le q14 q15 q16 _)
                                        (@CanDraw.den qi1 z qi2 _ _ _ _ _ q440 q441 q442 q443) :); have q450 := (fun (q446 : NSA.Obj.El q28.obj) {q447 : soil q12 (q4 (ieval q8 (ieval q20 (ieval q24 (ieval q29 q446)))))} {q448 : Pen q12 (q4
                                        (ieval q8 (ieval q20 (ieval q24 (ieval q29 q446)))))} => @inf_le_left (q16.Zone (prod (Stage.obj (q9 (ieval q20 (ieval q24 (ieval q29 q446))))) (Stage.obj (q21 (ieval q24
                                        (ieval q29 q446))))).wire) Zone.instLattice.toSemilatticeInf ((prod (Stage.obj (q9 (ieval q20 (ieval q24 (ieval q29 q446))))) (Stage.obj (q21 (ieval q24 (ieval q29 q446))))).num) (hotPair z
                                        (scrHot q447 q448)) :); have q520 := (fun (q451 : NSA.Obj.El q28.obj) {q452 : soil q12 (q4 (ieval q8 (ieval q20 (ieval q24 (ieval q29 q451)))))} {q453 : soil q12 (q4 (ieval q8 (ieval q20 (ieval q24
                                        (ieval q29 q451)))))} {q454 : Pen q12 (q4 (ieval q8 (ieval q20 (ieval q24 (ieval q29 q451)))))} (q455 : CanDraw (q9 (ieval q20 (ieval q24 (ieval q29 q451)))) (q21 (ieval q24 (ieval q29 q451))) (q25
                                        (ieval q29 q451)) (q30 q451) q452 q453 q454) => have q476 := (fun (q456 : El (Stage.obj (q9 (ieval q20 (ieval q24 (ieval q29 q451))))) ⊤) => have q457 := (@Stage.rep qi1 _ qi2 ⊤ (q9 (ieval q20
                                        (ieval q24 (ieval q29 q451)))) q456 :); have q474 := (fun (q458 : q16.Pin ⊤ (Stage.obj (q9 (ieval q20 (ieval q24 (ieval q29 q451))))).wire) (q459 : ∃ (h : Zone.contains (Stage.obj (q9 (ieval q20
                                        (ieval q24 (ieval q29 q451))))).num q458), q456 = Stage.view (q9 (ieval q20 (ieval q24 (ieval q29 q451)))) q458 h) => have q472 := (fun (q460 : Zone.contains (Stage.obj (q9 (ieval q20 (ieval q24
                                        (ieval q29 q451))))).num q458) (q461 : q456 = Stage.view (q9 (ieval q20 (ieval q24 (ieval q29 q451)))) q458 q460) => have q469 := (fun (q462 : q16.Pin ⊤ q129) (q463 : Zone.contains (q21 (ieval q24
                                        (ieval q29 q451))).num q462 ∧ Tint q452 (Rod.paint q454 (dyeHot z (q4 (ieval q8 (ieval q20 (ieval q24 (ieval q29 q451))))) q458)) (dyeHot z (q4 (ieval q8 (ieval q20 (ieval q24
                                        (ieval q29 q451))))) q462)) => have q467 := (fun (q464 : Zone.contains (q21 (ieval q24 (ieval q29 q451))).num q462) (q465 : Tint q452 (Rod.paint q454 (dyeHot z (q4 (ieval q8 (ieval q20 (ieval q24
                                        (ieval q29 q451))))) q458)) (dyeHot z (q4 (ieval q8 (ieval q20 (ieval q24 (ieval q29 q451))))) q462)) => @Exists.intro (El (Stage.obj (q21 (ieval q24 (ieval q29 q451)))) ⊤) (fun y => Sub.contains
                                        (CanDraw.graph q455) (El.pair (Stage.view (q9 (ieval q20 (ieval q24 (ieval q29 q451)))) q458 q460) y)) (Stage.view (q21 (ieval q24 (ieval q29 q451))) q462 q464) (@Iff.mpr _ _
                                        (@CanDraw.mem_graph qi1 z qi2 _ _ q458 q462 _ _ _ _ q452 q453 q454 q455 q460 q464) q465) :); (@And.casesOn _ _ (fun x => ∃ y, Sub.contains (CanDraw.graph q455) (El.pair (Stage.view (q9 (ieval q20
                                        (ieval q24 (ieval q29 q451)))) q458 q460) y)) q463 q467 :) :); have q470 := (@Exists.casesOn _ _ (fun x => ∃ y, Sub.contains (CanDraw.graph q455) (El.pair (Stage.view (q9 (ieval q20 (ieval q24
                                        (ieval q29 q451)))) q458 q460) y)) (@CanDraw.total qi1 z qi2 _ _ q458 _ _ _ _ q452 q453 q454 q455 q460) q469 :); (@Eq.ndrec (Stage.El (q9 (ieval q20 (ieval q24 (ieval q29 q451)))) ⊤) (Stage.view (q9
                                        (ieval q20 (ieval q24 (ieval q29 q451)))) q458 q460) (fun u => ∃ y, Sub.contains (CanDraw.graph q455) (El.pair u y)) q470 q456 (@Eq.symm _ q456 _ q461) :) :); (@Exists.casesOn _ _ (fun x =>
                                        ∃ y, Sub.contains (CanDraw.graph q455) (El.pair q456 y)) q459 q472 :) :); (@Exists.casesOn _ _ (fun x => ∃ y, Sub.contains (CanDraw.graph q455) (El.pair q456 y)) q457 q474 :) :);
                                        have q519 := (fun ⦃q477 : El (Stage.obj (q9 (ieval q20 (ieval q24 (ieval q29 q451))))) ⊤⦄ ⦃q478 : El (Stage.obj (q21 (ieval q24 (ieval q29 q451)))) ⊤⦄ ⦃q479 : El (Stage.obj (q21 (ieval q24
                                        (ieval q29 q451)))) ⊤⦄ => have q480 := (@Stage.rep qi1 _ qi2 ⊤ (q9 (ieval q20 (ieval q24 (ieval q29 q451)))) q477 :); have q485 := (@Stage.rep qi1 _ qi2 ⊤ (q21 (ieval q24 (ieval q29 q451))) q478 :);
                                        have q490 := (@Stage.rep qi1 _ qi2 ⊤ (q21 (ieval q24 (ieval q29 q451))) q479 :); have q517 := (fun (q481 : q16.Pin ⊤ (Stage.obj (q9 (ieval q20 (ieval q24 (ieval q29 q451))))).wire)
                                        (q482 : ∃ (h : Zone.contains (Stage.obj (q9 (ieval q20 (ieval q24 (ieval q29 q451))))).num q481), q477 = Stage.view (q9 (ieval q20 (ieval q24 (ieval q29 q451)))) q481 h) => have q515 := (fun
                                        (q483 : Zone.contains (Stage.obj (q9 (ieval q20 (ieval q24 (ieval q29 q451))))).num q481) (q484 : q477 = Stage.view (q9 (ieval q20 (ieval q24 (ieval q29 q451)))) q481 q483) => have q512 := (fun
                                        (q486 : q16.Pin ⊤ (Stage.obj (q21 (ieval q24 (ieval q29 q451)))).wire) (q487 : ∃ (h : Zone.contains (Stage.obj (q21 (ieval q24 (ieval q29 q451)))).num q486), q478 = Stage.view (q21 (ieval q24
                                        (ieval q29 q451))) q486 h) => have q510 := (fun (q488 : Zone.contains (Stage.obj (q21 (ieval q24 (ieval q29 q451)))).num q486) (q489 : q478 = Stage.view (q21 (ieval q24
                                        (ieval q29 q451))) q486 q488) => have q507 := (fun (q491 : q16.Pin ⊤ (Stage.obj (q21 (ieval q24 (ieval q29 q451)))).wire) (q492 : ∃ (h : Zone.contains (Stage.obj (q21 (ieval q24
                                        (ieval q29 q451)))).num q491), q479 = Stage.view (q21 (ieval q24 (ieval q29 q451))) q491 h) => have q502 := (fun (q499 : Tint q452 (Rod.paint q454 (dyeHot z (q4 (ieval q8 (ieval q20 (ieval q24
                                        (ieval q29 q451))))) q481)) (dyeHot z (q4 (ieval q8 (ieval q20 (ieval q24 (ieval q29 q451))))) q486)) (q500 : Tint q452 (Rod.paint q454 (dyeHot z (q4 (ieval q8 (ieval q20 (ieval q24
                                        (ieval q29 q451))))) q481)) (dyeHot z (q4 (ieval q8 (ieval q20 (ieval q24 (ieval q29 q451))))) q491)) => @Tint.trans qi1 _ _ _ _ _ _ _ (@Tint.symm qi1 z _ _ q452 _ _ q499) q500 :); have q505 := (fun
                                        (q493 : Zone.contains (Stage.obj (q21 (ieval q24 (ieval q29 q451)))).num q491) (q494 : q479 = Stage.view (q21 (ieval q24 (ieval q29 q451))) q491 q493) => have q495 := (@congrArg _ Prop _ _ (fun _a =>
                                        _a → Sub.contains (CanDraw.graph q455) (El.pair (Stage.view (q9 (ieval q20 (ieval q24 (ieval q29 q451)))) q481 q483) (Stage.view (q21 (ieval q24 (ieval q29 q451))) q491 q493)) → Stage.view (q21
                                        (ieval q24 (ieval q29 q451))) q486 q488 = Stage.view (q21 (ieval q24 (ieval q29 q451))) q491 q493) (@propext _ _ (@CanDraw.mem_graph qi1 z qi2 _ _ q481 q486 _ _ _ _ q452 q453 q454 q455 q483 q488)) :);
                                        have q496 := (@congrArg _ Prop _ _ (fun _a => Tint q452 (Rod.paint q454 (dyeHot z (q4 (ieval q8 (ieval q20 (ieval q24 (ieval q29 q451))))) q481)) (dyeHot z (q4 (ieval q8 (ieval q20 (ieval q24
                                        (ieval q29 q451))))) q486) → _a → Stage.view (q21 (ieval q24 (ieval q29 q451))) q486 q488 = Stage.view (q21 (ieval q24 (ieval q29 q451))) q491 q493) (@propext _ _
                                        (@CanDraw.mem_graph qi1 z qi2 _ _ q481 q491 _ _ _ _ q452 q453 q454 q455 q483 q493)) :); have q497 := (propext (@Fits.tint qi1 z qi2 _ q452 q453 _ (@Model.toFits qi1 z _ _ q452 q453
                                        (@CanDraw.target qi1 z _ _ _ _ _ q452 q453 q454 q455)) _ q486 q491 q488 q493) :); have q498 := (@congrArg _ Prop _ _ (fun _a => Tint q452 (Rod.paint q454 (dyeHot z (q4 (ieval q8 (ieval q20 (ieval q24
                                        (ieval q29 q451))))) q481)) (dyeHot z (q4 (ieval q8 (ieval q20 (ieval q24 (ieval q29 q451))))) q486) → Tint q452 (Rod.paint q454 (dyeHot z (q4 (ieval q8 (ieval q20 (ieval q24
                                        (ieval q29 q451))))) q481)) (dyeHot z (q4 (ieval q8 (ieval q20 (ieval q24 (ieval q29 q451))))) q491) → _a) (Eq.symm q497) :); have q503 := (Eq.mpr (id q495) (Eq.mpr (id q496) (Eq.mpr
                                        (id q498) q502)) :); (@Eq.ndrec _ _ (fun ⦃c⦄ => Sub.contains (CanDraw.graph q455) (El.pair (Stage.view (q9 (ieval q20 (ieval q24 (ieval q29 q451)))) q481 q483) (Stage.view (q21 (ieval q24
                                        (ieval q29 q451))) q486 q488)) → Sub.contains (CanDraw.graph q455) (El.pair (Stage.view (q9 (ieval q20 (ieval q24 (ieval q29 q451)))) q481 q483) c) → Stage.view (q21 (ieval q24
                                        (ieval q29 q451))) q486 q488 = c) q503 _ (Eq.symm q494) :) :); (@Exists.casesOn _ _ (fun x => Sub.contains (CanDraw.graph q455) (El.pair (Stage.view (q9 (ieval q20 (ieval q24
                                        (ieval q29 q451)))) q481 q483) (Stage.view (q21 (ieval q24 (ieval q29 q451))) q486 q488)) → Sub.contains (CanDraw.graph q455) (El.pair (Stage.view (q9 (ieval q20 (ieval q24
                                        (ieval q29 q451)))) q481 q483) q479) → Stage.view (q21 (ieval q24 (ieval q29 q451))) q486 q488 = q479) q492 q505 :) :); have q508 := (@Exists.casesOn _ _ (fun x => Sub.contains (CanDraw.graph q455)
                                        (El.pair (Stage.view (q9 (ieval q20 (ieval q24 (ieval q29 q451)))) q481 q483) (Stage.view (q21 (ieval q24 (ieval q29 q451))) q486 q488)) → Sub.contains (CanDraw.graph q455) (El.pair (Stage.view (q9
                                        (ieval q20 (ieval q24 (ieval q29 q451)))) q481 q483) q479) → Stage.view (q21 (ieval q24 (ieval q29 q451))) q486 q488 = q479) q490 q507 :); (@Eq.ndrec _ _ (fun ⦃b⦄ => Sub.contains (CanDraw.graph q455)
                                        (El.pair (Stage.view (q9 (ieval q20 (ieval q24 (ieval q29 q451)))) q481 q483) b) → Sub.contains (CanDraw.graph q455) (El.pair (Stage.view (q9 (ieval q20 (ieval q24
                                        (ieval q29 q451)))) q481 q483) q479) → b = q479) q508 _ (Eq.symm q489) :) :); (@Exists.casesOn _ _ (fun x => Sub.contains (CanDraw.graph q455) (El.pair (Stage.view (q9 (ieval q20 (ieval q24
                                        (ieval q29 q451)))) q481 q483) q478) → Sub.contains (CanDraw.graph q455) (El.pair (Stage.view (q9 (ieval q20 (ieval q24 (ieval q29 q451)))) q481 q483) q479) → q478 = q479) q487 q510 :) :);
                                        have q513 := (@Exists.casesOn _ _ (fun x => Sub.contains (CanDraw.graph q455) (El.pair (Stage.view (q9 (ieval q20 (ieval q24 (ieval q29 q451)))) q481 q483) q478) → Sub.contains (CanDraw.graph q455)
                                        (El.pair (Stage.view (q9 (ieval q20 (ieval q24 (ieval q29 q451)))) q481 q483) q479) → q478 = q479) q485 q512 :); (@Eq.ndrec _ _ (fun ⦃a⦄ => Sub.contains (CanDraw.graph q455)
                                        (El.pair a q478) → Sub.contains (CanDraw.graph q455) (El.pair a q479) → q478 = q479) q513 _ (@Eq.symm _ q477 _ q484) :) :); (@Exists.casesOn _ _ (fun x => Sub.contains (CanDraw.graph q455)
                                        (El.pair q477 q478) → Sub.contains (CanDraw.graph q455) (El.pair q477 q479) → q478 = q479) q482 q515 :) :); (@Exists.casesOn _ _ (fun x => Sub.contains (CanDraw.graph q455)
                                        (El.pair q477 q478) → Sub.contains (CanDraw.graph q455) (El.pair q477 q479) → q478 = q479) q480 q517 :) :); (Sub.IsGraph.mk q476 q519 :) :); (@plot_fun q28 (fun i => soil q12 (q4 (ieval q8 (ieval q20
                                        (ieval q24 (ieval q29 i)))))) (fun i x => {Q : soil q12 (q4 (ieval q8 (ieval q20 (ieval q24 (ieval q29 i)))))} → {r : Pen q12 (q4 (ieval q8 (ieval q20 (ieval q24 (ieval q29 i)))))} → CanDraw (q9
                                        (ieval q20 (ieval q24 (ieval q29 i)))) (q21 (ieval q24 (ieval q29 i))) (q25 (ieval q29 i)) (q30 i) x Q r → Hom (Stage.obj (q9 (ieval q20 (ieval q24 (ieval q29 i))))) (Stage.obj (q21 (ieval q24
                                        (ieval q29 i))))) q6 q438 (fun i => instLawElInternalSpaceDyn (parcel q12 (q4 (ieval q8 (ieval q20 (ieval q24 (ieval q29 i))))) q27)) (fun i x => instLawForallHom) (fun i {P Q} {r} h =>
                                        { graph := { zone := (prod (Stage.obj (q9 (ieval q20 (ieval q24 (ieval q29 i))))) (Stage.obj (q21 (ieval q24 (ieval q29 i))))).num ⊓ hotPair z
                                                       (scrHot P r), lo := q445 i h, hi := q450 i }, isGraph := q520 i h }) q437 :) :); have q531 := (fun (q524 : NSA.Obj.El q23.obj) {q525 : soil q12 (q4 (ieval q8 (ieval q20
                                        (ieval q24 q524))))} {q526 : soil q12 (q4 (ieval q8 (ieval q20 (ieval q24 q524))))} {q527 : soil q12 (q4 (ieval q8 (ieval q20 (ieval q24 q524))))} {q528 : Pen q12 (q4 (ieval q8 (ieval q20
                                        (ieval q24 q524))))} (q529 : CanDraw (q9 (ieval q20 (ieval q24 q524))) (q21 (ieval q24 q524)) (q25 q524) q525 q526 q527 q528) => le_inf (@le q14 q15 q16 _)
                                        (@CanDraw.den qi1 _ qi2 _ _ _ _ _ _ _ _ q529) :); have q536 := (fun (q532 : NSA.Obj.El q23.obj) {q533 : soil q12 (q4 (ieval q8 (ieval q20 (ieval q24 q532))))} {q534 : Pen q12 (q4 (ieval q8 (ieval q20
                                        (ieval q24 q532))))} => @inf_le_left (q16.Zone (prod (Stage.obj (q9 (ieval q20 (ieval q24 q532)))) (Stage.obj (q21 (ieval q24 q532)))).wire) Zone.instLattice.toSemilatticeInf ((prod (Stage.obj (q9
                                        (ieval q20 (ieval q24 q532)))) (Stage.obj (q21 (ieval q24 q532)))).num) (hotPair z (scrHot q533 q534)) :); have q609 := (fun (q537 : NSA.Obj.El q23.obj) {q538 : soil q12 (q4 (ieval q8 (ieval q20
                                        (ieval q24 q537))))} {q539 : soil q12 (q4 (ieval q8 (ieval q20 (ieval q24 q537))))} {q540 : soil q12 (q4 (ieval q8 (ieval q20 (ieval q24 q537))))} {q541 : Pen q12 (q4 (ieval q8 (ieval q20
                                        (ieval q24 q537))))} (q542 : CanDraw (q9 (ieval q20 (ieval q24 q537))) (q21 (ieval q24 q537)) (q25 q537) q538 q539 q540 q541) => have q564 := (fun (q543 : El (Stage.obj (q9 (ieval q20
                                        (ieval q24 q537)))) ⊤) => have q544 := (@Stage.rep qi1 _ qi2 ⊤ (q9 (ieval q20 (ieval q24 q537))) q543 :); have q562 := (fun (q545 : q16.Pin ⊤ (Stage.obj (q9 (ieval q20 (ieval q24 q537)))).wire)
                                        (q546 : ∃ (h : Zone.contains (Stage.obj (q9 (ieval q20 (ieval q24 q537)))).num q545), q543 = Stage.view (q9 (ieval q20 (ieval q24 q537))) q545 h) => have q560 := (fun (q547 : Zone.contains (Stage.obj
                                        (q9 (ieval q20 (ieval q24 q537)))).num q545) (q548 : q543 = Stage.view (q9 (ieval q20 (ieval q24 q537))) q545 q547) => have q549 := (@CanDraw.total qi1 _ qi2 _ _ _ _ _ _ _ _ _ _ q542 q547 :);
                                        have q557 := (fun (q550 : q16.Pin ⊤ q129) (q551 : Zone.contains (q21 (ieval q24 q537)).num q550 ∧ Tint q539 (Rod.paint q541 (dyeHot z (q4 (ieval q8 (ieval q20 (ieval q24 q537)))) q545)) (dyeHot z (q4
                                        (ieval q8 (ieval q20 (ieval q24 q537)))) q550)) => have q555 := (fun (q552 : Zone.contains (q21 (ieval q24 q537)).num q550) (q553 : Tint q539 (Rod.paint q541 (dyeHot z (q4 (ieval q8 (ieval q20
                                        (ieval q24 q537)))) q545)) (dyeHot z (q4 (ieval q8 (ieval q20 (ieval q24 q537)))) q550)) => @Exists.intro (El (Stage.obj (q21 (ieval q24 q537))) ⊤) (fun y => Sub.contains (CanDraw.graph q542) (El.pair
                                        (Stage.view (q9 (ieval q20 (ieval q24 q537))) q545 q547) y)) (Stage.view (q21 (ieval q24 q537)) q550 q552) (@Iff.mpr _ _
                                        (@CanDraw.mem_graph qi1 z qi2 _ _ q545 q550 _ _ _ q538 q539 q540 q541 q542 q547 q552) q553) :); (@And.casesOn _ _ (fun x => ∃ y, Sub.contains (CanDraw.graph q542) (El.pair (Stage.view (q9 (ieval q20
                                        (ieval q24 q537))) q545 q547) y)) q551 q555 :) :); have q558 := (@Exists.casesOn _ _ (fun x => ∃ y, Sub.contains (CanDraw.graph q542) (El.pair (Stage.view (q9 (ieval q20
                                        (ieval q24 q537))) q545 q547) y)) q549 q557 :); (@Eq.ndrec (Stage.El (q9 (ieval q20 (ieval q24 q537))) ⊤) (Stage.view (q9 (ieval q20 (ieval q24 q537))) q545 q547) (fun u => ∃ y, Sub.contains
                                        (CanDraw.graph q542) (El.pair u y)) q558 q543 (Eq.symm q548) :) :); (@Exists.casesOn _ _ (fun x => ∃ y, Sub.contains (CanDraw.graph q542) (El.pair q543 y)) q546 q560 :) :); (@Exists.casesOn _ _
                                        (fun x => ∃ y, Sub.contains (CanDraw.graph q542) (El.pair q543 y)) q544 q562 :) :); have q585 := (@Model.toFits qi1 _ _ _ _ _ (@CanDraw.target qi1 _ _ _ _ _ _ _ _ _ q542) :);
                                        have q608 := (fun ⦃q565 : El (Stage.obj (q9 (ieval q20 (ieval q24 q537)))) ⊤⦄ ⦃q566 : El (Stage.obj (q21 (ieval q24 q537))) ⊤⦄ ⦃q567 : El (Stage.obj (q21 (ieval q24 q537))) ⊤⦄ =>
                                        have q568 := (@Stage.rep qi1 _ qi2 ⊤ (q9 (ieval q20 (ieval q24 q537))) q565 :); have q573 := (@Stage.rep qi1 _ qi2 ⊤ (q21 (ieval q24 q537)) q566 :); have q578 := (@Stage.rep qi1 _ qi2 ⊤ (q21
                                        (ieval q24 q537)) q567 :); have q606 := (fun (q569 : q16.Pin ⊤ (Stage.obj (q9 (ieval q20 (ieval q24 q537)))).wire) (q570 : ∃ (h : Zone.contains (Stage.obj (q9 (ieval q20
                                        (ieval q24 q537)))).num q569), q565 = Stage.view (q9 (ieval q20 (ieval q24 q537))) q569 h) => have q604 := (fun (q571 : Zone.contains (Stage.obj (q9 (ieval q20 (ieval q24 q537)))).num q569)
                                        (q572 : q565 = Stage.view (q9 (ieval q20 (ieval q24 q537))) q569 q571) => have q601 := (fun (q574 : q16.Pin ⊤ (Stage.obj (q21 (ieval q24 q537))).wire) (q575 : ∃ (h : Zone.contains (Stage.obj (q21
                                        (ieval q24 q537))).num q574), q566 = Stage.view (q21 (ieval q24 q537)) q574 h) => have q599 := (fun (q576 : Zone.contains (Stage.obj (q21 (ieval q24 q537))).num q574) (q577 : q566 = Stage.view (q21
                                        (ieval q24 q537)) q574 q576) => have q596 := (fun (q579 : q16.Pin ⊤ (Stage.obj (q21 (ieval q24 q537))).wire) (q580 : ∃ (h : Zone.contains (Stage.obj (q21
                                        (ieval q24 q537))).num q579), q567 = Stage.view (q21 (ieval q24 q537)) q579 h) => have q591 := (fun (q588 : Tint q539 (Rod.paint q541 (dyeHot z (q4 (ieval q8 (ieval q20 (ieval q24 q537)))) q569))
                                        (dyeHot z (q4 (ieval q8 (ieval q20 (ieval q24 q537)))) q574)) (q589 : Tint q539 (Rod.paint q541 (dyeHot z (q4 (ieval q8 (ieval q20 (ieval q24 q537)))) q569)) (dyeHot z (q4 (ieval q8 (ieval q20
                                        (ieval q24 q537)))) q579)) => @Tint.trans qi1 _ _ _ _ _ _ _ (@Tint.symm qi1 z _ _ q539 _ _ q588) q589 :); have q594 := (fun (q581 : Zone.contains (Stage.obj (q21 (ieval q24 q537))).num q579)
                                        (q582 : q567 = Stage.view (q21 (ieval q24 q537)) q579 q581) => have q583 := (@congrArg _ Prop _ _ (fun _a => _a → Sub.contains (CanDraw.graph q542) (El.pair (Stage.view (q9 (ieval q20
                                        (ieval q24 q537))) q569 q571) (Stage.view (q21 (ieval q24 q537)) q579 q581)) → Stage.view (q21 (ieval q24 q537)) q574 q576 = Stage.view (q21 (ieval q24 q537)) q579 q581) (@propext _ _
                                        (@CanDraw.mem_graph qi1 z qi2 _ _ q569 q574 _ _ _ q538 q539 q540 q541 q542 q571 q576)) :); have q584 := (@congrArg _ Prop _ _ (fun _a => Tint q539 (Rod.paint q541 (dyeHot z (q4 (ieval q8 (ieval q20
                                        (ieval q24 q537)))) q569)) (dyeHot z (q4 (ieval q8 (ieval q20 (ieval q24 q537)))) q574) → _a → Stage.view (q21 (ieval q24 q537)) q574 q576 = Stage.view (q21 (ieval q24 q537)) q579 q581) (@propext _ _
                                        (@CanDraw.mem_graph qi1 z qi2 _ _ q569 q579 _ _ _ q538 q539 q540 q541 q542 q571 q581)) :); have q586 := (@Fits.tint qi1 _ qi2 _ _ _ _ q585 _ _ _ q576 q581 :); have q587 := (@congrArg _ Prop _ _
                                        (fun _a => Tint q539 (Rod.paint q541 (dyeHot z (q4 (ieval q8 (ieval q20 (ieval q24 q537)))) q569)) (dyeHot z (q4 (ieval q8 (ieval q20 (ieval q24 q537)))) q574) → Tint q539 (Rod.paint q541 (dyeHot z
                                        (q4 (ieval q8 (ieval q20 (ieval q24 q537)))) q569)) (dyeHot z (q4 (ieval q8 (ieval q20 (ieval q24 q537)))) q579) → _a) (Eq.symm (propext q586)) :); have q592 := (Eq.mpr (id q583) (Eq.mpr (id q584)
                                        (Eq.mpr (id q587) q591)) :); (@Eq.ndrec _ _ (fun ⦃c⦄ => Sub.contains (CanDraw.graph q542) (El.pair (Stage.view (q9 (ieval q20 (ieval q24 q537))) q569 q571) (Stage.view (q21
                                        (ieval q24 q537)) q574 q576)) → Sub.contains (CanDraw.graph q542) (El.pair (Stage.view (q9 (ieval q20 (ieval q24 q537))) q569 q571) c) → Stage.view (q21 (ieval q24 q537)) q574 q576 = c) q592 _
                                        (Eq.symm q582) :) :); (@Exists.casesOn _ _ (fun x => Sub.contains (CanDraw.graph q542) (El.pair (Stage.view (q9 (ieval q20 (ieval q24 q537))) q569 q571) (Stage.view (q21
                                        (ieval q24 q537)) q574 q576)) → Sub.contains (CanDraw.graph q542) (El.pair (Stage.view (q9 (ieval q20 (ieval q24 q537))) q569 q571) q567) → Stage.view (q21
                                        (ieval q24 q537)) q574 q576 = q567) q580 q594 :) :); have q597 := (@Exists.casesOn _ _ (fun x => Sub.contains (CanDraw.graph q542) (El.pair (Stage.view (q9 (ieval q20 (ieval q24 q537))) q569 q571)
                                        (Stage.view (q21 (ieval q24 q537)) q574 q576)) → Sub.contains (CanDraw.graph q542) (El.pair (Stage.view (q9 (ieval q20 (ieval q24 q537))) q569 q571) q567) → Stage.view (q21
                                        (ieval q24 q537)) q574 q576 = q567) q578 q596 :); (@Eq.ndrec _ _ (fun ⦃b⦄ => Sub.contains (CanDraw.graph q542) (El.pair (Stage.view (q9 (ieval q20 (ieval q24 q537))) q569 q571) b) → Sub.contains
                                        (CanDraw.graph q542) (El.pair (Stage.view (q9 (ieval q20 (ieval q24 q537))) q569 q571) q567) → b = q567) q597 _ (Eq.symm q577) :) :); (@Exists.casesOn _ _ (fun x => Sub.contains (CanDraw.graph q542)
                                        (El.pair (Stage.view (q9 (ieval q20 (ieval q24 q537))) q569 q571) q566) → Sub.contains (CanDraw.graph q542) (El.pair (Stage.view (q9 (ieval q20
                                        (ieval q24 q537))) q569 q571) q567) → q566 = q567) q575 q599 :) :); have q602 := (@Exists.casesOn _ _ (fun x => Sub.contains (CanDraw.graph q542) (El.pair (Stage.view (q9 (ieval q20
                                        (ieval q24 q537))) q569 q571) q566) → Sub.contains (CanDraw.graph q542) (El.pair (Stage.view (q9 (ieval q20 (ieval q24 q537))) q569 q571) q567) → q566 = q567) q573 q601 :); (@Eq.ndrec _ _ (fun ⦃a⦄ =>
                                        Sub.contains (CanDraw.graph q542) (El.pair a q566) → Sub.contains (CanDraw.graph q542) (El.pair a q567) → q566 = q567) q602 _ (Eq.symm q572) :) :); (@Exists.casesOn _ _ (fun x => Sub.contains
                                        (CanDraw.graph q542) (El.pair q565 q566) → Sub.contains (CanDraw.graph q542) (El.pair q565 q567) → q566 = q567) q570 q604 :) :); (@Exists.casesOn _ _ (fun x => Sub.contains (CanDraw.graph q542)
                                        (El.pair q565 q566) → Sub.contains (CanDraw.graph q542) (El.pair q565 q567) → q566 = q567) q568 q606 :) :); (Sub.IsGraph.mk q564 q608 :) :); (@plot_fun q23 (fun i => soil q12 (q4 (ieval q8 (ieval q20
                                        (ieval q24 i))))) (fun i x => {P Q : soil q12 (q4 (ieval q8 (ieval q20 (ieval q24 i))))} → {r : Pen q12 (q4 (ieval q8 (ieval q20 (ieval q24 i))))} → CanDraw (q9 (ieval q20 (ieval q24 i))) (q21
                                        (ieval q24 i)) (q25 i) x P Q r → Hom (Stage.obj (q9 (ieval q20 (ieval q24 i)))) (Stage.obj (q21 (ieval q24 i)))) q6 q523 (fun i => instLawElInternalSpaceDyn (parcel q12 (q4 (ieval q8 (ieval q20
                                        (ieval q24 i)))) q27)) (fun i x => instLawForallHom) (fun i {L P Q} {r} h =>
                                        { graph := { zone := (prod (Stage.obj (q9 (ieval q20 (ieval q24 i)))) (Stage.obj (q21 (ieval q24 i)))).num ⊓ hotPair z (scrHot P r), lo := q531 i h, hi := q536 i }, isGraph := q609 i h }) q522 :) :);
                                        (@plot_fun q19 (fun i => soil q12 (q4 (ieval q8 (ieval q20 i)))) (fun i x => {L P Q : soil q12 (q4 (ieval q8 (ieval q20 i)))} → {r : Pen q12 (q4 (ieval q8 (ieval q20 i)))} → CanDraw (q9 (ieval q20 i))
                                        (q21 i) x L P Q r → Hom (Stage.obj (q9 (ieval q20 i))) (Stage.obj (q21 i))) q6 q612 (fun i => instLawElInternalSpaceDyn (parcel q12 (q4 (ieval q8 (ieval q20 i))) q27)) (fun i x => instLawForallHom)
                                        (fun i {K L P Q} {r} h => { graph := { zone := (prod (Stage.obj (q9 (ieval q20 i))) (Stage.obj (q21 i))).num ⊓ hotPair z (scrHot P r), lo := q624 h, hi := q631 }, isGraph := q713 h }) q611 :) :);
                                        (@plot_fun q7 (fun i => Stage z) (fun i x => {K L P Q : soil q12 (q4 (ieval q8 i))} → {r : Pen q12 (q4 (ieval q8 i))} → CanDraw (q9 i) x K L P Q r → Hom (Stage.obj (q9 i)) (Stage.obj x)) q18 q716
                                        (fun i => Stage.instLawProdZoneSpaceH) (fun i x => instLawForallHom) (fun i {Y} {K L P Q} {r} h =>
                                        { graph := { zone := (prod (Stage.obj (q9 i)) (Stage.obj Y)).num ⊓ hotPair z (scrHot P r), lo := q624 h, hi := q631 }, isGraph := q713 h }) q715 :) :); (@plot_fun q2 (fun i => Stage z) (fun i x =>
                                        {Y : Stage z} → {K L P Q : soil q12 (q4 i)} → {r : Pen q12 (q4 i)} → CanDraw x Y K L P Q r → Hom (Stage.obj x) (Stage.obj Y)) q18 q719 (fun i => Stage.instLawProdZoneSpaceH) (fun i x =>
                                        instLawForallHom) (fun i {X Y} {K L P Q} {r} h => { graph := { zone := (prod (Stage.obj X) (Stage.obj Y)).num ⊓ hotPair z (scrHot P r), lo := q624 h, hi := q631 }, isGraph := q713 h }) q718 :) :);
                                        (@plot_fun q1 (fun i => HPrime) (fun i x => {X Y : Stage z} → {K L P Q : soil q12 x} → {r : Pen q12 x} → CanDraw X Y K L P Q r → Hom (Stage.obj X) (Stage.obj Y)) q6 (Space.hom q18 q719) (fun i =>
                                           instLawElInternalSpaceDyn hPrimes) (fun i x => instLawForallHom) (fun i {p} {X Y} {K L P Q} {r} h =>
                                           { graph := { zone := (prod (Stage.obj X) (Stage.obj Y)).num ⊓ hotPair z (scrHot P r), lo := q624 h, hi := q631 }, isGraph := q713 h }) q721 :))

open Classical in
/-- Automatic guarded renderer, zero off. -/
def render (flag : Prop) (X Y : z.Stage) (K L P Q : z.soil p) (r : z.Pen p)
    (ok : flag → z.Has p → Fits X K L ∧ Model Y P Q) :
    X.obj ⟶ₕ Y.obj :=
  if h : flag ∧ z.Has p ∧ r.Sends K P ∧ r.Sends L Q then
    CanDraw.draw ⟨(ok h.1 h.2.1).1,(ok h.1 h.2.1).2,h.2.2.1,h.2.2.2⟩
  else 0

lemma legal_render : Legal (@render _ z _) := by unfold render; (set_option backward.isDefEq.respectTransparency false in
                                                                 rename_i qi1 qi2
                                                                 let q6 := internalSpace Dyn
                                                                 let q15 := z.toChassis
                                                                 let q16 := q15.toParams
                                                                 let q17 := q16.toSettings
                                                                 let q18 := (Chassis.H q15).zoneSpace
                                                                 let q19 := Space.prod q18 q18
                                                                 let q28 := q17.L
                                                                 have q58 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2)))
                                                                 have q114 := fun {q99 : HPrime} (q100 : Prop) (q101 : Stage z) (q102 : Stage z) (q103 : soil q16 q99) (q104 : soil q16 q99) (q105 : soil q16 q99) (q106 : soil q16 q99)
                                                                   (q107 : Pen q16 q99) (q108 : q100 → Settings.Has q17 q99 → Fits q101 q103 q104 ∧ Model q102 q105 q106)
                                                                   (q109 : q100 ∧ Settings.Has q17 q99 ∧ Rod.Sends q107 q103 q105 ∧ Rod.Sends q107 q104 q106) => have q110 := (q108 (@And.left q100 _ q109) (@And.left _ _
                                                                   (@And.right q100 _ q109)) :); have q111 := (And.left (@And.right _ _ (@And.right q100 _ q109)) :); have q112 := (And.right (@And.right _ _ (@And.right q100 _ q109)) :);
                                                                   (@CanDraw.mk qi1 _ _ _ _ _ _ _ _ _ (And.left q110) (And.right q110) q111 q112 :)
                                                                 let q143 := Space.hom (trivialSpace Unit) q18
                                                                 let q153 := Space.hom q6 q143
                                                                 let q164 := Space.hom q6 q153
                                                                 let q176 := Space.hom q6 q164
                                                                 let q189 := Space.hom q6 q176
                                                                 let q203 := Space.hom q6 q189
                                                                 let q218 := Space.hom q19 q203
                                                                 let q234 := Space.hom q19 q218
                                                                 exact fun (q1 : Probe) => have q236 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → HPrime) (q5 : Plot q4) => have q233 := (fun
                                                                   (q7 : Probe) (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : NSA.Obj.El q7.obj → Prop) (q10 : Plot q9) => have q217 := (fun (q11 : Probe) (q12 : NSA.Obj.El (Arr q11.obj q7.obj))
                                                                   (q13 : NSA.Obj.El q11.obj → Stage z) (q14 : Plot q13) => have q202 := (fun (q20 : Probe) (q21 : NSA.Obj.El (Arr q20.obj q11.obj)) (q22 : NSA.Obj.El q20.obj → Stage z)
                                                                   (q23 : Plot q22) => have q188 := (fun (q24 : Probe) (q25 : NSA.Obj.El (Arr q24.obj q20.obj)) (q26 : (j : NSA.Obj.El q24.obj) → soil q16 (q4 (ieval q8 (ieval q12 (ieval q21
                                                                   (ieval q25 j)))))) (q27 : Plot q26) => have q175 := (fun (q29 : Probe) (q30 : NSA.Obj.El (Arr q29.obj q24.obj)) (q31 : (j : NSA.Obj.El q29.obj) → soil q16 (q4 (ieval q8
                                                                   (ieval q12 (ieval q21 (ieval q25 (ieval q30 j))))))) (q32 : Plot q31) => have q163 := (fun (q33 : Probe) (q34 : NSA.Obj.El (Arr q33.obj q29.obj))
                                                                   (q35 : (j : NSA.Obj.El q33.obj) → soil q16 (q4 (ieval q8 (ieval q12 (ieval q21 (ieval q25 (ieval q30 (ieval q34 j)))))))) (q36 : Plot q35) => have q152 := (fun (q37 : Probe)
                                                                   (q38 : NSA.Obj.El (Arr q37.obj q33.obj)) (q39 : (j : NSA.Obj.El q37.obj) → soil q16 (q4 (ieval q8 (ieval q12 (ieval q21 (ieval q25 (ieval q30 (ieval q34
                                                                   (ieval q38 j))))))))) (q40 : Plot q39) => have q142 := (fun (q41 : Probe) (q42 : NSA.Obj.El (Arr q41.obj q37.obj)) (q43 : (j : NSA.Obj.El q41.obj) → Pen q16 (q4 (ieval q8
                                                                   (ieval q12 (ieval q21 (ieval q25 (ieval q30 (ieval q34 (ieval q38 (ieval q42 j)))))))))) (q44 : Plot q43) => have q134 := (fun (q45 : Probe) (q46 : NSA.Obj.El
                                                                   (Arr q45.obj q41.obj)) (q47 : ∀ (j : NSA.Obj.El q45.obj), q9 (ieval q12 (ieval q21 (ieval q25 (ieval q30 (ieval q34 (ieval q38 (ieval q42
                                                                   (ieval q46 j)))))))) → Settings.Has q17 (q4 (ieval q8 (ieval q12 (ieval q21 (ieval q25 (ieval q30 (ieval q34 (ieval q38 (ieval q42 (ieval q46 j)))))))))) → Fits (q13
                                                                   (ieval q21 (ieval q25 (ieval q30 (ieval q34 (ieval q38 (ieval q42 (ieval q46 j)))))))) (q26 (ieval q30 (ieval q34 (ieval q38 (ieval q42 (ieval q46 j)))))) (q31 (ieval q34
                                                                   (ieval q38 (ieval q42 (ieval q46 j))))) ∧ Model (q22 (ieval q25 (ieval q30 (ieval q34 (ieval q38 (ieval q42 (ieval q46 j))))))) (q35 (ieval q38 (ieval q42 (ieval q46 j))))
                                                                   (q39 (ieval q42 (ieval q46 j)))) (q48 : Plot q47) => have q49 := (Plot.app (@legal_ieval_const q45.obj q41.obj q46 q45) (plot_id q45) :); have q50 := (Plot.app
                                                                   (@legal_ieval_const q41.obj q37.obj q42 q45) q49 :); have q51 := (Plot.app (@legal_ieval_const q37.obj q33.obj q38 q45) q50 :); have q52 := (Plot.app
                                                                   (@legal_ieval_const q33.obj q29.obj q34 q45) q51 :); have q53 := (Plot.app (@legal_ieval_const q29.obj q24.obj q30 q45) q52 :); have q54 := (Plot.app
                                                                   (@legal_ieval_const q24.obj q20.obj q25 q45) q53 :); have q55 := (Plot.app (@legal_ieval_const q20.obj q11.obj q21 q45) q54 :); have q56 := (Plot.app
                                                                   (@legal_ieval_const q11.obj q7.obj q12 q45) q55 :); have q57 := (Plot.app (legal_and q45) (Plot.app (Plot.asLegal q10 q45) q56) :); have q59 := (@legal_auto _ _ _ q58
                                                                   (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset hPrimes) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                                   (GermKit.U.standard Type) Transfer.Prog.empty hPrimes) q17.primes) q45 :); have q60 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q45) q56 :);
                                                                   have q61 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q59 (Plot.app (Plot.asLegal q5 q45) q60) :); have q62 := (Transfer.Prog.plot_readProp _ (fun ρ =>
                                                                   ρ.2 ∈ ρ.1.2) q61 :); have q63 := (Plot.app (@legal_Sends qi1 q16 q45) (Plot.app (Plot.asLegal q5 q45) q60) :); have q64 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                                                                   (GermKit.U.standard Type)) q28 q45 :); have q65 := (Plot.app (Plot.app (Plot.app q63 q64) q64) (Plot.app (Plot.asLegal q44 q45) q49) :); have q66 := (Plot.app q65 (Plot.app
                                                                   (Plot.asLegal q27 q45) q53) :); have q67 := (Plot.app q66 (Plot.app (Plot.asLegal q36 q45) q51) :); have q68 := (Plot.app q65 (Plot.app (Plot.asLegal q32 q45) q52) :);
                                                                   have q69 := (Plot.app q68 (Plot.app (Plot.asLegal q40 q45) q50) :); have q70 := (Plot.app (Plot.app (legal_and q45) q62) (Plot.app (Plot.app (legal_and q45) q67) q69) :);
                                                                   have q98 := (fun (q71 : Probe) (q72 : NSA.Obj.El (Arr q71.obj q45.obj)) (q73 : ∀ (j : NSA.Obj.El q71.obj), q9 (ieval q12 (ieval q21 (ieval q25 (ieval q30 (ieval q34
                                                                   (ieval q38 (ieval q42 (ieval q46 (ieval q72 j))))))))) ∧ Settings.Has q17 (q4 (ieval q8 (ieval q12 (ieval q21 (ieval q25 (ieval q30 (ieval q34 (ieval q38 (ieval q42
                                                                   (ieval q46 (ieval q72 j))))))))))) ∧ Rod.Sends (q43 (ieval q46 (ieval q72 j))) (q26 (ieval q30 (ieval q34 (ieval q38 (ieval q42 (ieval q46 (ieval q72 j))))))) (q35
                                                                   (ieval q38 (ieval q42 (ieval q46 (ieval q72 j))))) ∧ Rod.Sends (q43 (ieval q46 (ieval q72 j))) (q31 (ieval q34 (ieval q38 (ieval q42 (ieval q46 (ieval q72 j)))))) (q39
                                                                   (ieval q42 (ieval q46 (ieval q72 j))))) (q74 : Plot q73) => have q75 := (Plot.app (@legal_ieval_const q71.obj q45.obj q72 q71) (plot_id q71) :); have q76 := (Plot.app
                                                                   (@legal_ieval_const q45.obj q41.obj q46 q71) q75 :); have q77 := (Plot.app (@legal_ieval_const q41.obj q37.obj q42 q71) q76 :); have q78 := (Plot.app
                                                                   (@legal_ieval_const q37.obj q33.obj q38 q71) q77 :); have q79 := (Plot.app (@legal_ieval_const q33.obj q29.obj q34 q71) q78 :); have q80 := (Plot.app
                                                                   (@legal_ieval_const q29.obj q24.obj q30 q71) q79 :); have q81 := (Plot.app (@legal_ieval_const q24.obj q20.obj q25 q71) q80 :); have q82 := (Plot.app
                                                                   (@legal_ieval_const q20.obj q11.obj q21 q71) q81 :); have q83 := (Plot.app (@legal_ieval_const q11.obj q7.obj q12 q71) q82 :); have q84 := (Plot.app
                                                                   (@legal_ieval_const q7.obj q2.obj q8 q71) q83 :); have q85 := (Plot.app (@legal_draw qi1 _ qi2 q71) (Plot.app (Plot.asLegal q5 q71) q84) :); have q86 := (Plot.app q85
                                                                   (Plot.app (Plot.asLegal q14 q71) q82) :); have q87 := (Plot.app q86 (Plot.app (Plot.asLegal q23 q71) q81) :); have q88 := (Plot.app q87 (Plot.app
                                                                   (Plot.asLegal q27 q71) q80) :); have q89 := (Plot.app q88 (Plot.app (Plot.asLegal q32 q71) q79) :); have q90 := (Plot.app q89 (Plot.app (Plot.asLegal q36 q71) q78) :);
                                                                   have q91 := (Plot.app q90 (Plot.app (Plot.asLegal q40 q71) q77) :); have q92 := (Plot.app q91 (Plot.app (Plot.asLegal q44 q71) q76) :); have q96 := (fun
                                                                   (q93 : NSA.Obj.El q71.obj) => have q94 := (q47 _ (And.left (q73 q93)) (@And.left _ _ (@And.right _ _ (q73 q93))) :); (@CanDraw.mk qi1 _ _ _ _ _ _ _ _ _ (And.left q94)
                                                                   (@And.right _ _ q94) (@And.left _ _ (@And.right _ _ (@And.right _ _ (q73 q93)))) (@And.right _ _ (@And.right _ _ (@And.right _ _ (q73 q93)))) :) :);
                                                                   (@Plot.app _ _ _ _ _ _ _ _ q92 q96 (@plot_proof q71 _ q96) :) :); have q115 := (@plot_fun q45 (fun i => q9 (ieval q12 (ieval q21 (ieval q25 (ieval q30 (ieval q34 (ieval q38
                                                                   (ieval q42 (ieval q46 i)))))))) ∧ Settings.Has q17 (q4 (ieval q8 (ieval q12 (ieval q21 (ieval q25 (ieval q30 (ieval q34 (ieval q38 (ieval q42
                                                                   (ieval q46 i)))))))))) ∧ Rod.Sends (q43 (ieval q46 i)) (q26 (ieval q30 (ieval q34 (ieval q38 (ieval q42 (ieval q46 i)))))) (q35 (ieval q38 (ieval q42
                                                                   (ieval q46 i)))) ∧ Rod.Sends (q43 (ieval q46 i)) (q31 (ieval q34 (ieval q38 (ieval q42 (ieval q46 i))))) (q39 (ieval q42 (ieval q46 i)))) (fun i x => Hom (Stage.obj (q13
                                                                   (ieval q21 (ieval q25 (ieval q30 (ieval q34 (ieval q38 (ieval q42 (ieval q46 i))))))))) (Stage.obj (q22 (ieval q25 (ieval q30 (ieval q34 (ieval q38 (ieval q42
                                                                   (ieval q46 i))))))))) (trivialSpace Unit) q18 (fun i => instLawTrivialSpaceUnit (q9 (ieval q12 (ieval q21 (ieval q25 (ieval q30 (ieval q34 (ieval q38 (ieval q42
                                                                   (ieval q46 i)))))))) ∧ Settings.Has q17 (q4 (ieval q8 (ieval q12 (ieval q21 (ieval q25 (ieval q30 (ieval q34 (ieval q38 (ieval q42 (ieval q46 i)))))))))) ∧ Rod.Sends (q43
                                                                   (ieval q46 i)) (q26 (ieval q30 (ieval q34 (ieval q38 (ieval q42 (ieval q46 i)))))) (q35 (ieval q38 (ieval q42 (ieval q46 i)))) ∧ Rod.Sends (q43 (ieval q46 i)) (q31
                                                                   (ieval q34 (ieval q38 (ieval q42 (ieval q46 i))))) (q39 (ieval q42 (ieval q46 i))))) (fun i x => Hom.instLawZoneSpace) (fun i h => CanDraw.draw (q114 (q9 (ieval q12
                                                                   (ieval q21 (ieval q25 (ieval q30 (ieval q34 (ieval q38 (ieval q42 (ieval q46 i))))))))) (q13 (ieval q21 (ieval q25 (ieval q30 (ieval q34 (ieval q38 (ieval q42
                                                                   (ieval q46 i)))))))) (q22 (ieval q25 (ieval q30 (ieval q34 (ieval q38 (ieval q42 (ieval q46 i))))))) (q26 (ieval q30 (ieval q34 (ieval q38 (ieval q42 (ieval q46 i)))))) (q31
                                                                   (ieval q34 (ieval q38 (ieval q42 (ieval q46 i))))) (q35 (ieval q38 (ieval q42 (ieval q46 i)))) (q39 (ieval q42 (ieval q46 i))) (q43 (ieval q46 i)) (q47 i) h)) q98 :);
                                                                   have q131 := (fun (q116 : Probe) (q117 : NSA.Obj.El (Arr q116.obj q45.obj)) (q118 : ∀ (j : NSA.Obj.El q116.obj), ¬(q9 (ieval q12 (ieval q21 (ieval q25 (ieval q30 (ieval q34
                                                                   (ieval q38 (ieval q42 (ieval q46 (ieval q117 j))))))))) ∧ Settings.Has q17 (q4 (ieval q8 (ieval q12 (ieval q21 (ieval q25 (ieval q30 (ieval q34 (ieval q38 (ieval q42
                                                                   (ieval q46 (ieval q117 j))))))))))) ∧ Rod.Sends (q43 (ieval q46 (ieval q117 j))) (q26 (ieval q30 (ieval q34 (ieval q38 (ieval q42 (ieval q46 (ieval q117 j))))))) (q35
                                                                   (ieval q38 (ieval q42 (ieval q46 (ieval q117 j))))) ∧ Rod.Sends (q43 (ieval q46 (ieval q117 j))) (q31 (ieval q34 (ieval q38 (ieval q42 (ieval q46 (ieval q117 j)))))) (q39
                                                                   (ieval q42 (ieval q46 (ieval q117 j)))))) (q119 : Plot q118) => have q120 := (@Hom.legal_zero q17.G (Chassis.sigX q15) (Chassis.H q15) q116 :); have q121 := (Plot.app
                                                                   (@legal_ieval_const q116.obj q45.obj q117 q116) (plot_id q116) :); have q122 := (Plot.app (@legal_ieval_const q45.obj q41.obj q46 q116) q121 :); have q123 := (Plot.app
                                                                   (@legal_ieval_const q41.obj q37.obj q42 q116) q122 :); have q124 := (Plot.app (@legal_ieval_const q37.obj q33.obj q38 q116) q123 :); have q125 := (Plot.app
                                                                   (@legal_ieval_const q33.obj q29.obj q34 q116) q124 :); have q126 := (Plot.app (@legal_ieval_const q29.obj q24.obj q30 q116) q125 :); have q127 := (Plot.app
                                                                   (@legal_ieval_const q24.obj q20.obj q25 q116) q126 :); have q128 := (Plot.app (@legal_ieval_const q20.obj q11.obj q21 q116) q127 :); have q129 := (Plot.app
                                                                   (@Stage.legal_obj qi1 z q116) (Plot.app (Plot.asLegal q14 q116) q128) :); have q130 := (Plot.app (@Stage.legal_obj qi1 z q116) (Plot.app (Plot.asLegal q23 q116) q127) :);
                                                                   (Plot.app (Plot.app q120 q129) q130 :) :); have q132 := (@plot_fun q45 (fun i => ¬(q9 (ieval q12 (ieval q21 (ieval q25 (ieval q30 (ieval q34 (ieval q38 (ieval q42
                                                                   (ieval q46 i)))))))) ∧ Settings.Has q17 (q4 (ieval q8 (ieval q12 (ieval q21 (ieval q25 (ieval q30 (ieval q34 (ieval q38 (ieval q42 (ieval q46 i)))))))))) ∧ Rod.Sends (q43
                                                                   (ieval q46 i)) (q26 (ieval q30 (ieval q34 (ieval q38 (ieval q42 (ieval q46 i)))))) (q35 (ieval q38 (ieval q42 (ieval q46 i)))) ∧ Rod.Sends (q43 (ieval q46 i)) (q31
                                                                   (ieval q34 (ieval q38 (ieval q42 (ieval q46 i))))) (q39 (ieval q42 (ieval q46 i))))) (fun i x => Hom (Stage.obj (q13 (ieval q21 (ieval q25 (ieval q30 (ieval q34 (ieval q38
                                                                   (ieval q42 (ieval q46 i))))))))) (Stage.obj (q22 (ieval q25 (ieval q30 (ieval q34 (ieval q38 (ieval q42 (ieval q46 i))))))))) (trivialSpace Unit) q18 (fun i =>
                                                                   instLawTrivialSpaceUnit ¬(q9 (ieval q12 (ieval q21 (ieval q25 (ieval q30 (ieval q34 (ieval q38 (ieval q42 (ieval q46 i)))))))) ∧ Settings.Has q17 (q4 (ieval q8 (ieval q12
                                                                   (ieval q21 (ieval q25 (ieval q30 (ieval q34 (ieval q38 (ieval q42 (ieval q46 i)))))))))) ∧ Rod.Sends (q43 (ieval q46 i)) (q26 (ieval q30 (ieval q34 (ieval q38 (ieval q42
                                                                   (ieval q46 i)))))) (q35 (ieval q38 (ieval q42 (ieval q46 i)))) ∧ Rod.Sends (q43 (ieval q46 i)) (q31 (ieval q34 (ieval q38 (ieval q42 (ieval q46 i))))) (q39 (ieval q42
                                                                   (ieval q46 i))))) (fun i x => Hom.instLawZoneSpace) (fun i h => 0) q131 :); (@plot_dite _ _ _ _ _ (fun (i : NSA.Obj.El q45.obj) => @instDecidableAnd (q9 (ieval q12
                                                                   (ieval q21 (ieval q25 (ieval q30 (ieval q34 (ieval q38 (ieval q42 (ieval q46 i))))))))) (Settings.Has q17 (q4 (ieval q8 (ieval q12 (ieval q21 (ieval q25 (ieval q30
                                                                   (ieval q34 (ieval q38 (ieval q42 (ieval q46 i)))))))))) ∧ Rod.Sends (q43 (ieval q46 i)) (q26 (ieval q30 (ieval q34 (ieval q38 (ieval q42 (ieval q46 i)))))) (q35 (ieval q38
                                                                   (ieval q42 (ieval q46 i)))) ∧ Rod.Sends (q43 (ieval q46 i)) (q31 (ieval q34 (ieval q38 (ieval q42 (ieval q46 i))))) (q39 (ieval q42 (ieval q46 i)))) (Classical.propDecidable
                                                                   (q9 (ieval q12 (ieval q21 (ieval q25 (ieval q30 (ieval q34 (ieval q38 (ieval q42 (ieval q46 i)))))))))) (@instDecidableAnd (Settings.Has q17 (q4 (ieval q8 (ieval q12
                                                                   (ieval q21 (ieval q25 (ieval q30 (ieval q34 (ieval q38 (ieval q42 (ieval q46 i))))))))))) (Rod.Sends (q43 (ieval q46 i)) (q26 (ieval q30 (ieval q34 (ieval q38 (ieval q42
                                                                   (ieval q46 i)))))) (q35 (ieval q38 (ieval q42 (ieval q46 i)))) ∧ Rod.Sends (q43 (ieval q46 i)) (q31 (ieval q34 (ieval q38 (ieval q42 (ieval q46 i))))) (q39 (ieval q42
                                                                   (ieval q46 i)))) (Classical.propDecidable (Settings.Has q17 (q4 (ieval q8 (ieval q12 (ieval q21 (ieval q25 (ieval q30 (ieval q34 (ieval q38 (ieval q42
                                                                   (ieval q46 i)))))))))))) (@instDecidableAnd (Rod.Sends (q43 (ieval q46 i)) (q26 (ieval q30 (ieval q34 (ieval q38 (ieval q42 (ieval q46 i)))))) (q35 (ieval q38 (ieval q42
                                                                   (ieval q46 i))))) (Rod.Sends (q43 (ieval q46 i)) (q31 (ieval q34 (ieval q38 (ieval q42 (ieval q46 i))))) (q39 (ieval q42 (ieval q46 i)))) (Classical.propDecidable (Rod.Sends
                                                                   (q43 (ieval q46 i)) (q26 (ieval q30 (ieval q34 (ieval q38 (ieval q42 (ieval q46 i)))))) (q35 (ieval q38 (ieval q42 (ieval q46 i)))))) (Classical.propDecidable (Rod.Sends
                                                                   (q43 (ieval q46 i)) (q31 (ieval q34 (ieval q38 (ieval q42 (ieval q46 i))))) (q39 (ieval q42 (ieval q46 i)))))))) _ _ (Plot.app q57 q70) q115 q132 :) :); have q140 := (fun
                                                                   (q135 : NSA.Obj.El q41.obj) (q136 : q9 (ieval q12 (ieval q21 (ieval q25 (ieval q30 (ieval q34 (ieval q38 (ieval q42 q135))))))) → Settings.Has q17 (q4 (ieval q8 (ieval q12
                                                                   (ieval q21 (ieval q25 (ieval q30 (ieval q34 (ieval q38 (ieval q42 q135))))))))) → Fits (q13 (ieval q21 (ieval q25 (ieval q30 (ieval q34 (ieval q38 (ieval q42 q135)))))))
                                                                   (q26 (ieval q30 (ieval q34 (ieval q38 (ieval q42 q135))))) (q31 (ieval q34 (ieval q38 (ieval q42 q135)))) ∧ Model (q22 (ieval q25 (ieval q30 (ieval q34 (ieval q38
                                                                   (ieval q42 q135)))))) (q35 (ieval q38 (ieval q42 q135))) (q39 (ieval q42 q135))) (q137 : q9 (ieval q12 (ieval q21 (ieval q25 (ieval q30 (ieval q34 (ieval q38
                                                                   (ieval q42 q135))))))) ∧ Settings.Has q17 (q4 (ieval q8 (ieval q12 (ieval q21 (ieval q25 (ieval q30 (ieval q34 (ieval q38 (ieval q42 q135))))))))) ∧ Rod.Sends (q43 q135)
                                                                   (q26 (ieval q30 (ieval q34 (ieval q38 (ieval q42 q135))))) (q35 (ieval q38 (ieval q42 q135))) ∧ Rod.Sends (q43 q135) (q31 (ieval q34 (ieval q38 (ieval q42 q135)))) (q39
                                                                   (ieval q42 q135))) => have q138 := (q136 (@And.left _ _ q137) (@And.left _ _ (@And.right _ _ q137)) :); (@CanDraw.mk qi1 _ _ _ _ _ _ _ _ _ (And.left q138)
                                                                   (@And.right _ _ q138) (@And.left _ _ (@And.right _ _ (@And.right _ _ q137))) (@And.right _ _ (@And.right _ _ (@And.right _ _ q137))) :) :); (@plot_fun q41 (fun i => q9
                                                                   (ieval q12 (ieval q21 (ieval q25 (ieval q30 (ieval q34 (ieval q38 (ieval q42 i))))))) → Settings.Has q17 (q4 (ieval q8 (ieval q12 (ieval q21 (ieval q25 (ieval q30 (ieval q34
                                                                   (ieval q38 (ieval q42 i))))))))) → Fits (q13 (ieval q21 (ieval q25 (ieval q30 (ieval q34 (ieval q38 (ieval q42 i))))))) (q26 (ieval q30 (ieval q34 (ieval q38
                                                                   (ieval q42 i))))) (q31 (ieval q34 (ieval q38 (ieval q42 i)))) ∧ Model (q22 (ieval q25 (ieval q30 (ieval q34 (ieval q38 (ieval q42 i)))))) (q35 (ieval q38 (ieval q42 i)))
                                                                   (q39 (ieval q42 i))) (fun i x => Hom (Stage.obj (q13 (ieval q21 (ieval q25 (ieval q30 (ieval q34 (ieval q38 (ieval q42 i)))))))) (Stage.obj (q22 (ieval q25 (ieval q30
                                                                   (ieval q34 (ieval q38 (ieval q42 i)))))))) (trivialSpace Unit) q18 (fun i => instLawTrivialSpaceUnit (q9 (ieval q12 (ieval q21 (ieval q25 (ieval q30 (ieval q34 (ieval q38
                                                                   (ieval q42 i))))))) → Settings.Has q17 (q4 (ieval q8 (ieval q12 (ieval q21 (ieval q25 (ieval q30 (ieval q34 (ieval q38 (ieval q42 i))))))))) → Fits (q13 (ieval q21
                                                                   (ieval q25 (ieval q30 (ieval q34 (ieval q38 (ieval q42 i))))))) (q26 (ieval q30 (ieval q34 (ieval q38 (ieval q42 i))))) (q31 (ieval q34 (ieval q38 (ieval q42 i)))) ∧ Model
                                                                   (q22 (ieval q25 (ieval q30 (ieval q34 (ieval q38 (ieval q42 i)))))) (q35 (ieval q38 (ieval q42 i))) (q39 (ieval q42 i)))) (fun i x => Hom.instLawZoneSpace) (fun
                                                                   (i : NSA.Obj.El q41.obj) => fun (ok : q9 (ieval q12 (ieval q21 (ieval q25 (ieval q30 (ieval q34 (ieval q38 (ieval q42 i))))))) → Settings.Has q17 (q4 (ieval q8 (ieval q12
                                                                   (ieval q21 (ieval q25 (ieval q30 (ieval q34 (ieval q38 (ieval q42 i))))))))) → Fits (q13 (ieval q21 (ieval q25 (ieval q30 (ieval q34 (ieval q38 (ieval q42 i))))))) (q26
                                                                   (ieval q30 (ieval q34 (ieval q38 (ieval q42 i))))) (q31 (ieval q34 (ieval q38 (ieval q42 i)))) ∧ Model (q22 (ieval q25 (ieval q30 (ieval q34 (ieval q38 (ieval q42 i))))))
                                                                   (q35 (ieval q38 (ieval q42 i))) (q39 (ieval q42 i))) => @dite (Hom (Stage.obj (q13 (ieval q21 (ieval q25 (ieval q30 (ieval q34 (ieval q38 (ieval q42 i)))))))) (Stage.obj
                                                                   (q22 (ieval q25 (ieval q30 (ieval q34 (ieval q38 (ieval q42 i)))))))) (q9 (ieval q12 (ieval q21 (ieval q25 (ieval q30 (ieval q34 (ieval q38
                                                                   (ieval q42 i))))))) ∧ Settings.Has q17 (q4 (ieval q8 (ieval q12 (ieval q21 (ieval q25 (ieval q30 (ieval q34 (ieval q38 (ieval q42 i))))))))) ∧ Rod.Sends (q43 i) (q26
                                                                   (ieval q30 (ieval q34 (ieval q38 (ieval q42 i))))) (q35 (ieval q38 (ieval q42 i))) ∧ Rod.Sends (q43 i) (q31 (ieval q34 (ieval q38 (ieval q42 i)))) (q39 (ieval q42 i)))
                                                                   (@instDecidableAnd (q9 (ieval q12 (ieval q21 (ieval q25 (ieval q30 (ieval q34 (ieval q38 (ieval q42 i)))))))) (Settings.Has q17 (q4 (ieval q8 (ieval q12 (ieval q21
                                                                   (ieval q25 (ieval q30 (ieval q34 (ieval q38 (ieval q42 i))))))))) ∧ Rod.Sends (q43 i) (q26 (ieval q30 (ieval q34 (ieval q38 (ieval q42 i))))) (q35 (ieval q38
                                                                   (ieval q42 i))) ∧ Rod.Sends (q43 i) (q31 (ieval q34 (ieval q38 (ieval q42 i)))) (q39 (ieval q42 i))) (Classical.propDecidable (q9 (ieval q12 (ieval q21 (ieval q25 (ieval q30
                                                                   (ieval q34 (ieval q38 (ieval q42 i))))))))) (@instDecidableAnd (Settings.Has q17 (q4 (ieval q8 (ieval q12 (ieval q21 (ieval q25 (ieval q30 (ieval q34 (ieval q38
                                                                   (ieval q42 i)))))))))) (Rod.Sends (q43 i) (q26 (ieval q30 (ieval q34 (ieval q38 (ieval q42 i))))) (q35 (ieval q38 (ieval q42 i))) ∧ Rod.Sends (q43 i) (q31 (ieval q34
                                                                   (ieval q38 (ieval q42 i)))) (q39 (ieval q42 i))) (Classical.propDecidable (Settings.Has q17 (q4 (ieval q8 (ieval q12 (ieval q21 (ieval q25 (ieval q30 (ieval q34 (ieval q38
                                                                   (ieval q42 i))))))))))) (@instDecidableAnd (Rod.Sends (q43 i) (q26 (ieval q30 (ieval q34 (ieval q38 (ieval q42 i))))) (q35 (ieval q38 (ieval q42 i)))) (Rod.Sends (q43 i)
                                                                   (q31 (ieval q34 (ieval q38 (ieval q42 i)))) (q39 (ieval q42 i))) (Classical.propDecidable (Rod.Sends (q43 i) (q26 (ieval q30 (ieval q34 (ieval q38 (ieval q42 i))))) (q35
                                                                   (ieval q38 (ieval q42 i))))) (Classical.propDecidable (Rod.Sends (q43 i) (q31 (ieval q34 (ieval q38 (ieval q42 i)))) (q39 (ieval q42 i))))))) (fun h => CanDraw.draw
                                                                   (q140 i ok h)) (fun h => 0)) q134 :) :); have q150 := (fun (q144 : NSA.Obj.El q37.obj) (q145 : Pen q16 (q4 (ieval q8 (ieval q12 (ieval q21 (ieval q25 (ieval q30 (ieval q34
                                                                   (ieval q38 q144))))))))) (q146 : q9 (ieval q12 (ieval q21 (ieval q25 (ieval q30 (ieval q34 (ieval q38 q144)))))) → Settings.Has q17 (q4 (ieval q8 (ieval q12 (ieval q21
                                                                   (ieval q25 (ieval q30 (ieval q34 (ieval q38 q144)))))))) → Fits (q13 (ieval q21 (ieval q25 (ieval q30 (ieval q34 (ieval q38 q144)))))) (q26 (ieval q30 (ieval q34
                                                                   (ieval q38 q144)))) (q31 (ieval q34 (ieval q38 q144))) ∧ Model (q22 (ieval q25 (ieval q30 (ieval q34 (ieval q38 q144))))) (q35 (ieval q38 q144)) (q39 q144)) (q147 : q9
                                                                   (ieval q12 (ieval q21 (ieval q25 (ieval q30 (ieval q34 (ieval q38 q144)))))) ∧ Settings.Has q17 (q4 (ieval q8 (ieval q12 (ieval q21 (ieval q25 (ieval q30 (ieval q34
                                                                   (ieval q38 q144)))))))) ∧ Rod.Sends q145 (q26 (ieval q30 (ieval q34 (ieval q38 q144)))) (q35 (ieval q38 q144)) ∧ Rod.Sends q145 (q31 (ieval q34 (ieval q38 q144)))
                                                                   (q39 q144)) => have q148 := (q146 (@And.left _ _ q147) (@And.left _ _ (@And.right _ _ q147)) :); (@CanDraw.mk qi1 _ _ _ _ _ _ _ _ _ (And.left q148) (@And.right _ _ q148)
                                                                   (@And.left _ _ (@And.right _ _ (@And.right _ _ q147))) (@And.right _ _ (@And.right _ _ (@And.right _ _ q147))) :) :); (@plot_fun q37 (fun i => Pen q16 (q4 (ieval q8
                                                                   (ieval q12 (ieval q21 (ieval q25 (ieval q30 (ieval q34 (ieval q38 i))))))))) (fun i x => (q9 (ieval q12 (ieval q21 (ieval q25 (ieval q30 (ieval q34
                                                                   (ieval q38 i)))))) → Settings.Has q17 (q4 (ieval q8 (ieval q12 (ieval q21 (ieval q25 (ieval q30 (ieval q34 (ieval q38 i)))))))) → Fits (q13 (ieval q21 (ieval q25 (ieval q30
                                                                   (ieval q34 (ieval q38 i)))))) (q26 (ieval q30 (ieval q34 (ieval q38 i)))) (q31 (ieval q34 (ieval q38 i))) ∧ Model (q22 (ieval q25 (ieval q30 (ieval q34 (ieval q38 i)))))
                                                                   (q35 (ieval q38 i)) (q39 i)) → Hom (Stage.obj (q13 (ieval q21 (ieval q25 (ieval q30 (ieval q34 (ieval q38 i))))))) (Stage.obj (q22 (ieval q25 (ieval q30 (ieval q34
                                                                   (ieval q38 i))))))) q6 q143 (fun i => instLawElInternalSpaceDyn (rods q16 (q4 (ieval q8 (ieval q12 (ieval q21 (ieval q25 (ieval q30 (ieval q34 (ieval q38 i)))))))) q28 q28))
                                                                   (fun i x => instLawForallHom) (fun (i : NSA.Obj.El q37.obj) => fun (r : Pen q16 (q4 (ieval q8 (ieval q12 (ieval q21 (ieval q25 (ieval q30 (ieval q34 (ieval q38 i))))))))) =>
                                                                   fun (ok : q9 (ieval q12 (ieval q21 (ieval q25 (ieval q30 (ieval q34 (ieval q38 i)))))) → Settings.Has q17 (q4 (ieval q8 (ieval q12 (ieval q21 (ieval q25 (ieval q30
                                                                   (ieval q34 (ieval q38 i)))))))) → Fits (q13 (ieval q21 (ieval q25 (ieval q30 (ieval q34 (ieval q38 i)))))) (q26 (ieval q30 (ieval q34 (ieval q38 i)))) (q31 (ieval q34
                                                                   (ieval q38 i))) ∧ Model (q22 (ieval q25 (ieval q30 (ieval q34 (ieval q38 i))))) (q35 (ieval q38 i)) (q39 i)) => @dite (Hom (Stage.obj (q13 (ieval q21 (ieval q25 (ieval q30
                                                                   (ieval q34 (ieval q38 i))))))) (Stage.obj (q22 (ieval q25 (ieval q30 (ieval q34 (ieval q38 i))))))) (q9 (ieval q12 (ieval q21 (ieval q25 (ieval q30 (ieval q34
                                                                   (ieval q38 i)))))) ∧ Settings.Has q17 (q4 (ieval q8 (ieval q12 (ieval q21 (ieval q25 (ieval q30 (ieval q34 (ieval q38 i)))))))) ∧ Rod.Sends r (q26 (ieval q30 (ieval q34
                                                                   (ieval q38 i)))) (q35 (ieval q38 i)) ∧ Rod.Sends r (q31 (ieval q34 (ieval q38 i))) (q39 i)) (@instDecidableAnd (q9 (ieval q12 (ieval q21 (ieval q25 (ieval q30 (ieval q34
                                                                   (ieval q38 i))))))) (Settings.Has q17 (q4 (ieval q8 (ieval q12 (ieval q21 (ieval q25 (ieval q30 (ieval q34 (ieval q38 i)))))))) ∧ Rod.Sends r (q26 (ieval q30 (ieval q34
                                                                   (ieval q38 i)))) (q35 (ieval q38 i)) ∧ Rod.Sends r (q31 (ieval q34 (ieval q38 i))) (q39 i)) (Classical.propDecidable (q9 (ieval q12 (ieval q21 (ieval q25 (ieval q30
                                                                   (ieval q34 (ieval q38 i)))))))) (@instDecidableAnd (Settings.Has q17 (q4 (ieval q8 (ieval q12 (ieval q21 (ieval q25 (ieval q30 (ieval q34 (ieval q38 i))))))))) (Rod.Sends r
                                                                   (q26 (ieval q30 (ieval q34 (ieval q38 i)))) (q35 (ieval q38 i)) ∧ Rod.Sends r (q31 (ieval q34 (ieval q38 i))) (q39 i)) (Classical.propDecidable (Settings.Has q17 (q4
                                                                   (ieval q8 (ieval q12 (ieval q21 (ieval q25 (ieval q30 (ieval q34 (ieval q38 i)))))))))) (@instDecidableAnd (Rod.Sends r (q26 (ieval q30 (ieval q34 (ieval q38 i)))) (q35
                                                                   (ieval q38 i))) (Rod.Sends r (q31 (ieval q34 (ieval q38 i))) (q39 i)) (Classical.propDecidable (Rod.Sends r (q26 (ieval q30 (ieval q34 (ieval q38 i)))) (q35 (ieval q38 i))))
                                                                   (Classical.propDecidable (Rod.Sends r (q31 (ieval q34 (ieval q38 i))) (q39 i)))))) (fun h => CanDraw.draw (q150 i r ok h)) (fun h => 0)) q142 :) :); have q161 := (fun
                                                                   (q154 : NSA.Obj.El q33.obj) (q155 : soil q16 (q4 (ieval q8 (ieval q12 (ieval q21 (ieval q25 (ieval q30 (ieval q34 q154)))))))) (q156 : Pen q16 (q4 (ieval q8 (ieval q12
                                                                   (ieval q21 (ieval q25 (ieval q30 (ieval q34 q154)))))))) (q157 : q9 (ieval q12 (ieval q21 (ieval q25 (ieval q30 (ieval q34 q154))))) → Settings.Has q17 (q4 (ieval q8
                                                                   (ieval q12 (ieval q21 (ieval q25 (ieval q30 (ieval q34 q154))))))) → Fits (q13 (ieval q21 (ieval q25 (ieval q30 (ieval q34 q154))))) (q26 (ieval q30 (ieval q34 q154))) (q31
                                                                   (ieval q34 q154)) ∧ Model (q22 (ieval q25 (ieval q30 (ieval q34 q154)))) (q35 q154) q155) (q158 : q9 (ieval q12 (ieval q21 (ieval q25 (ieval q30
                                                                   (ieval q34 q154))))) ∧ Settings.Has q17 (q4 (ieval q8 (ieval q12 (ieval q21 (ieval q25 (ieval q30 (ieval q34 q154))))))) ∧ Rod.Sends q156 (q26 (ieval q30 (ieval q34 q154)))
                                                                   (q35 q154) ∧ Rod.Sends q156 (q31 (ieval q34 q154)) q155) => have q159 := (q157 (@And.left _ _ q158) (@And.left _ _ (@And.right _ _ q158)) :);
                                                                   (@CanDraw.mk qi1 _ _ _ _ _ _ _ _ _ (And.left q159) (@And.right _ _ q159) (And.left (@And.right _ _ (@And.right _ _ q158))) (And.right (@And.right _ _
                                                                   (@And.right _ _ q158))) :) :); (@plot_fun q33 (fun i => soil q16 (q4 (ieval q8 (ieval q12 (ieval q21 (ieval q25 (ieval q30 (ieval q34 i)))))))) (fun i x => Pen q16 (q4
                                                                   (ieval q8 (ieval q12 (ieval q21 (ieval q25 (ieval q30 (ieval q34 i))))))) → (q9 (ieval q12 (ieval q21 (ieval q25 (ieval q30 (ieval q34 i))))) → Settings.Has q17 (q4
                                                                   (ieval q8 (ieval q12 (ieval q21 (ieval q25 (ieval q30 (ieval q34 i))))))) → Fits (q13 (ieval q21 (ieval q25 (ieval q30 (ieval q34 i))))) (q26 (ieval q30 (ieval q34 i))) (q31
                                                                   (ieval q34 i)) ∧ Model (q22 (ieval q25 (ieval q30 (ieval q34 i)))) (q35 i) x) → Hom (Stage.obj (q13 (ieval q21 (ieval q25 (ieval q30 (ieval q34 i)))))) (Stage.obj (q22
                                                                   (ieval q25 (ieval q30 (ieval q34 i)))))) q6 q153 (fun i => instLawElInternalSpaceDyn (parcel q16 (q4 (ieval q8 (ieval q12 (ieval q21 (ieval q25 (ieval q30
                                                                   (ieval q34 i))))))) q28)) (fun i x => instLawForallHom) (fun (i : NSA.Obj.El q33.obj) => fun (Q : soil q16 (q4 (ieval q8 (ieval q12 (ieval q21 (ieval q25 (ieval q30
                                                                   (ieval q34 i)))))))) => fun (r : Pen q16 (q4 (ieval q8 (ieval q12 (ieval q21 (ieval q25 (ieval q30 (ieval q34 i)))))))) => fun (ok : q9 (ieval q12 (ieval q21 (ieval q25
                                                                   (ieval q30 (ieval q34 i))))) → Settings.Has q17 (q4 (ieval q8 (ieval q12 (ieval q21 (ieval q25 (ieval q30 (ieval q34 i))))))) → Fits (q13 (ieval q21 (ieval q25 (ieval q30
                                                                   (ieval q34 i))))) (q26 (ieval q30 (ieval q34 i))) (q31 (ieval q34 i)) ∧ Model (q22 (ieval q25 (ieval q30 (ieval q34 i)))) (q35 i) Q) => @dite (Hom (Stage.obj (q13 (ieval q21
                                                                   (ieval q25 (ieval q30 (ieval q34 i)))))) (Stage.obj (q22 (ieval q25 (ieval q30 (ieval q34 i)))))) (q9 (ieval q12 (ieval q21 (ieval q25 (ieval q30
                                                                   (ieval q34 i))))) ∧ Settings.Has q17 (q4 (ieval q8 (ieval q12 (ieval q21 (ieval q25 (ieval q30 (ieval q34 i))))))) ∧ Rod.Sends r (q26 (ieval q30 (ieval q34 i)))
                                                                   (q35 i) ∧ Rod.Sends r (q31 (ieval q34 i)) Q) (@instDecidableAnd (q9 (ieval q12 (ieval q21 (ieval q25 (ieval q30 (ieval q34 i)))))) (Settings.Has q17 (q4 (ieval q8 (ieval q12
                                                                   (ieval q21 (ieval q25 (ieval q30 (ieval q34 i))))))) ∧ Rod.Sends r (q26 (ieval q30 (ieval q34 i))) (q35 i) ∧ Rod.Sends r (q31 (ieval q34 i)) Q) (Classical.propDecidable (q9
                                                                   (ieval q12 (ieval q21 (ieval q25 (ieval q30 (ieval q34 i))))))) (@instDecidableAnd (Settings.Has q17 (q4 (ieval q8 (ieval q12 (ieval q21 (ieval q25 (ieval q30
                                                                   (ieval q34 i)))))))) (Rod.Sends r (q26 (ieval q30 (ieval q34 i))) (q35 i) ∧ Rod.Sends r (q31 (ieval q34 i)) Q) (Classical.propDecidable (Settings.Has q17 (q4 (ieval q8
                                                                   (ieval q12 (ieval q21 (ieval q25 (ieval q30 (ieval q34 i))))))))) (@instDecidableAnd (Rod.Sends r (q26 (ieval q30 (ieval q34 i))) (q35 i)) (Rod.Sends r (q31
                                                                   (ieval q34 i)) Q) (Classical.propDecidable (Rod.Sends r (q26 (ieval q30 (ieval q34 i))) (q35 i))) (Classical.propDecidable (Rod.Sends r (q31 (ieval q34 i)) Q))))) (fun h =>
                                                                   CanDraw.draw (q161 i Q r ok h)) (fun h => 0)) q152 :) :); have q173 := (fun (q165 : NSA.Obj.El q29.obj) (q166 : soil q16 (q4 (ieval q8 (ieval q12 (ieval q21 (ieval q25
                                                                   (ieval q30 q165))))))) (q167 : soil q16 (q4 (ieval q8 (ieval q12 (ieval q21 (ieval q25 (ieval q30 q165))))))) (q168 : Pen q16 (q4 (ieval q8 (ieval q12 (ieval q21 (ieval q25
                                                                   (ieval q30 q165))))))) (q169 : q9 (ieval q12 (ieval q21 (ieval q25 (ieval q30 q165)))) → Settings.Has q17 (q4 (ieval q8 (ieval q12 (ieval q21 (ieval q25
                                                                   (ieval q30 q165)))))) → Fits (q13 (ieval q21 (ieval q25 (ieval q30 q165)))) (q26 (ieval q30 q165)) (q31 q165) ∧ Model (q22 (ieval q25 (ieval q30 q165))) q166 q167)
                                                                   (q170 : q9 (ieval q12 (ieval q21 (ieval q25 (ieval q30 q165)))) ∧ Settings.Has q17 (q4 (ieval q8 (ieval q12 (ieval q21 (ieval q25 (ieval q30 q165)))))) ∧ Rod.Sends q168 (q26
                                                                   (ieval q30 q165)) q166 ∧ Rod.Sends q168 (q31 q165) q167) => have q171 := (q169 (@And.left _ _ q170) (@And.left _ _ (@And.right _ _ q170)) :);
                                                                   (@CanDraw.mk qi1 _ _ _ _ _ _ _ _ _ (And.left q171) (@And.right _ _ q171) (And.left (@And.right _ _ (@And.right _ _ q170))) (And.right (@And.right _ _
                                                                   (@And.right _ _ q170))) :) :); (@plot_fun q29 (fun i => soil q16 (q4 (ieval q8 (ieval q12 (ieval q21 (ieval q25 (ieval q30 i))))))) (fun i x => (Q : soil q16 (q4 (ieval q8
                                                                   (ieval q12 (ieval q21 (ieval q25 (ieval q30 i))))))) → Pen q16 (q4 (ieval q8 (ieval q12 (ieval q21 (ieval q25 (ieval q30 i)))))) → (q9 (ieval q12 (ieval q21 (ieval q25
                                                                   (ieval q30 i)))) → Settings.Has q17 (q4 (ieval q8 (ieval q12 (ieval q21 (ieval q25 (ieval q30 i)))))) → Fits (q13 (ieval q21 (ieval q25 (ieval q30 i)))) (q26 (ieval q30 i))
                                                                   (q31 i) ∧ Model (q22 (ieval q25 (ieval q30 i))) x Q) → Hom (Stage.obj (q13 (ieval q21 (ieval q25 (ieval q30 i))))) (Stage.obj (q22 (ieval q25 (ieval q30 i))))) q6 q164
                                                                   (fun i => instLawElInternalSpaceDyn (parcel q16 (q4 (ieval q8 (ieval q12 (ieval q21 (ieval q25 (ieval q30 i)))))) q28)) (fun i x => instLawForallHom) (fun
                                                                   (i : NSA.Obj.El q29.obj) => fun (P : soil q16 (q4 (ieval q8 (ieval q12 (ieval q21 (ieval q25 (ieval q30 i))))))) => fun (Q : soil q16 (q4 (ieval q8 (ieval q12 (ieval q21
                                                                   (ieval q25 (ieval q30 i))))))) => fun (r : Pen q16 (q4 (ieval q8 (ieval q12 (ieval q21 (ieval q25 (ieval q30 i))))))) => fun (ok : q9 (ieval q12 (ieval q21 (ieval q25
                                                                   (ieval q30 i)))) → Settings.Has q17 (q4 (ieval q8 (ieval q12 (ieval q21 (ieval q25 (ieval q30 i)))))) → Fits (q13 (ieval q21 (ieval q25 (ieval q30 i)))) (q26 (ieval q30 i))
                                                                   (q31 i) ∧ Model (q22 (ieval q25 (ieval q30 i))) P Q) => @dite (Hom (Stage.obj (q13 (ieval q21 (ieval q25 (ieval q30 i))))) (Stage.obj (q22 (ieval q25 (ieval q30 i))))) (q9
                                                                   (ieval q12 (ieval q21 (ieval q25 (ieval q30 i)))) ∧ Settings.Has q17 (q4 (ieval q8 (ieval q12 (ieval q21 (ieval q25 (ieval q30 i)))))) ∧ Rod.Sends r (q26
                                                                   (ieval q30 i)) P ∧ Rod.Sends r (q31 i) Q) (@instDecidableAnd (q9 (ieval q12 (ieval q21 (ieval q25 (ieval q30 i))))) (Settings.Has q17 (q4 (ieval q8 (ieval q12 (ieval q21
                                                                   (ieval q25 (ieval q30 i)))))) ∧ Rod.Sends r (q26 (ieval q30 i)) P ∧ Rod.Sends r (q31 i) Q) (Classical.propDecidable (q9 (ieval q12 (ieval q21 (ieval q25 (ieval q30 i))))))
                                                                   (@instDecidableAnd (Settings.Has q17 (q4 (ieval q8 (ieval q12 (ieval q21 (ieval q25 (ieval q30 i))))))) (Rod.Sends r (q26 (ieval q30 i)) P ∧ Rod.Sends r (q31 i) Q)
                                                                   (Classical.propDecidable (Settings.Has q17 (q4 (ieval q8 (ieval q12 (ieval q21 (ieval q25 (ieval q30 i)))))))) (@instDecidableAnd (Rod.Sends r (q26 (ieval q30 i)) P)
                                                                   (Rod.Sends r (q31 i) Q) (Classical.propDecidable (Rod.Sends r (q26 (ieval q30 i)) P)) (Classical.propDecidable (Rod.Sends r (q31 i) Q))))) (fun h => CanDraw.draw
                                                                   (q173 i P Q r ok h)) (fun h => 0)) q163 :) :); have q186 := (fun (q177 : NSA.Obj.El q24.obj) (q178 : soil q16 (q4 (ieval q8 (ieval q12 (ieval q21 (ieval q25 q177))))))
                                                                   (q179 : soil q16 (q4 (ieval q8 (ieval q12 (ieval q21 (ieval q25 q177)))))) (q180 : soil q16 (q4 (ieval q8 (ieval q12 (ieval q21 (ieval q25 q177)))))) (q181 : Pen q16 (q4
                                                                   (ieval q8 (ieval q12 (ieval q21 (ieval q25 q177)))))) (q182 : q9 (ieval q12 (ieval q21 (ieval q25 q177))) → Settings.Has q17 (q4 (ieval q8 (ieval q12 (ieval q21
                                                                   (ieval q25 q177))))) → Fits (q13 (ieval q21 (ieval q25 q177))) (q26 q177) q178 ∧ Model (q22 (ieval q25 q177)) q179 q180) (q183 : q9 (ieval q12 (ieval q21
                                                                   (ieval q25 q177))) ∧ Settings.Has q17 (q4 (ieval q8 (ieval q12 (ieval q21 (ieval q25 q177))))) ∧ Rod.Sends q181 (q26 q177) q179 ∧ Rod.Sends q181 q178 q180) =>
                                                                   have q184 := (q182 (@And.left _ _ q183) (@And.left _ _ (@And.right _ _ q183)) :); (@CanDraw.mk qi1 _ _ _ _ _ _ _ _ _ (And.left q184) (And.right q184) (And.left
                                                                   (@And.right _ _ (@And.right _ _ q183))) (And.right (@And.right _ _ (@And.right _ _ q183))) :) :); (@plot_fun q24 (fun i => soil q16 (q4 (ieval q8 (ieval q12 (ieval q21
                                                                   (ieval q25 i)))))) (fun i x => (P Q : soil q16 (q4 (ieval q8 (ieval q12 (ieval q21 (ieval q25 i)))))) → Pen q16 (q4 (ieval q8 (ieval q12 (ieval q21 (ieval q25 i))))) → (q9
                                                                   (ieval q12 (ieval q21 (ieval q25 i))) → Settings.Has q17 (q4 (ieval q8 (ieval q12 (ieval q21 (ieval q25 i))))) → Fits (q13 (ieval q21 (ieval q25 i))) (q26 i) x ∧ Model (q22
                                                                   (ieval q25 i)) P Q) → Hom (Stage.obj (q13 (ieval q21 (ieval q25 i)))) (Stage.obj (q22 (ieval q25 i)))) q6 q176 (fun i => instLawElInternalSpaceDyn (parcel q16 (q4 (ieval q8
                                                                   (ieval q12 (ieval q21 (ieval q25 i))))) q28)) (fun i x => instLawForallHom) (fun (i : NSA.Obj.El q24.obj) => fun (L : soil q16 (q4 (ieval q8 (ieval q12 (ieval q21
                                                                   (ieval q25 i)))))) => fun (P : soil q16 (q4 (ieval q8 (ieval q12 (ieval q21 (ieval q25 i)))))) => fun (Q : soil q16 (q4 (ieval q8 (ieval q12 (ieval q21 (ieval q25 i)))))) =>
                                                                   fun (r : Pen q16 (q4 (ieval q8 (ieval q12 (ieval q21 (ieval q25 i)))))) => fun (ok : q9 (ieval q12 (ieval q21 (ieval q25 i))) → Settings.Has q17 (q4 (ieval q8 (ieval q12
                                                                   (ieval q21 (ieval q25 i))))) → Fits (q13 (ieval q21 (ieval q25 i))) (q26 i) L ∧ Model (q22 (ieval q25 i)) P Q) => @dite (Hom (Stage.obj (q13 (ieval q21 (ieval q25 i))))
                                                                   (Stage.obj (q22 (ieval q25 i)))) (q9 (ieval q12 (ieval q21 (ieval q25 i))) ∧ Settings.Has q17 (q4 (ieval q8 (ieval q12 (ieval q21 (ieval q25 i))))) ∧ Rod.Sends r
                                                                   (q26 i) P ∧ Rod.Sends r L Q) (@instDecidableAnd (q9 (ieval q12 (ieval q21 (ieval q25 i)))) (Settings.Has q17 (q4 (ieval q8 (ieval q12 (ieval q21
                                                                   (ieval q25 i))))) ∧ Rod.Sends r (q26 i) P ∧ Rod.Sends r L Q) (Classical.propDecidable (q9 (ieval q12 (ieval q21 (ieval q25 i))))) (@instDecidableAnd (Settings.Has q17 (q4
                                                                   (ieval q8 (ieval q12 (ieval q21 (ieval q25 i)))))) (Rod.Sends r (q26 i) P ∧ Rod.Sends r L Q) (Classical.propDecidable (Settings.Has q17 (q4 (ieval q8 (ieval q12 (ieval q21
                                                                   (ieval q25 i))))))) (@instDecidableAnd (Rod.Sends r (q26 i) P) (Rod.Sends r L Q) (Classical.propDecidable (Rod.Sends r (q26 i) P)) (Classical.propDecidable
                                                                   (Rod.Sends r L Q))))) (fun h => CanDraw.draw (q186 i L P Q r ok h)) (fun h => 0)) q175 :) :); have q200 := (fun (q190 : NSA.Obj.El q20.obj) (q191 : soil q16 (q4 (ieval q8
                                                                   (ieval q12 (ieval q21 q190))))) (q192 : soil q16 (q4 (ieval q8 (ieval q12 (ieval q21 q190))))) (q193 : soil q16 (q4 (ieval q8 (ieval q12 (ieval q21 q190)))))
                                                                   (q194 : soil q16 (q4 (ieval q8 (ieval q12 (ieval q21 q190))))) (q195 : Pen q16 (q4 (ieval q8 (ieval q12 (ieval q21 q190))))) (q196 : q9 (ieval q12
                                                                   (ieval q21 q190)) → Settings.Has q17 (q4 (ieval q8 (ieval q12 (ieval q21 q190)))) → Fits (q13 (ieval q21 q190)) q191 q192 ∧ Model (q22 q190) q193 q194) (q197 : q9 (ieval q12
                                                                   (ieval q21 q190)) ∧ Settings.Has q17 (q4 (ieval q8 (ieval q12 (ieval q21 q190)))) ∧ Rod.Sends q195 q191 q193 ∧ Rod.Sends q195 q192 q194) => have q198 := (q196
                                                                   (@And.left _ _ q197) (@And.left _ _ (@And.right _ _ q197)) :); (@CanDraw.mk qi1 _ _ _ _ _ _ _ _ _ (And.left q198) (And.right q198) (And.left (@And.right _ _
                                                                   (@And.right _ _ q197))) (And.right (@And.right _ _ (@And.right _ _ q197))) :) :); (@plot_fun q20 (fun i => soil q16 (q4 (ieval q8 (ieval q12 (ieval q21 i))))) (fun i x =>
                                                                   (L P Q : soil q16 (q4 (ieval q8 (ieval q12 (ieval q21 i))))) → Pen q16 (q4 (ieval q8 (ieval q12 (ieval q21 i)))) → (q9 (ieval q12 (ieval q21 i)) → Settings.Has q17 (q4
                                                                   (ieval q8 (ieval q12 (ieval q21 i)))) → Fits (q13 (ieval q21 i)) x L ∧ Model (q22 i) P Q) → Hom (Stage.obj (q13 (ieval q21 i))) (Stage.obj (q22 i))) q6 q189 (fun i =>
                                                                   instLawElInternalSpaceDyn (parcel q16 (q4 (ieval q8 (ieval q12 (ieval q21 i)))) q28)) (fun i x => instLawForallHom) (fun (i : NSA.Obj.El q20.obj) => fun (K : soil q16 (q4
                                                                   (ieval q8 (ieval q12 (ieval q21 i))))) => fun (L : soil q16 (q4 (ieval q8 (ieval q12 (ieval q21 i))))) => fun (P : soil q16 (q4 (ieval q8 (ieval q12 (ieval q21 i))))) => fun
                                                                   (Q : soil q16 (q4 (ieval q8 (ieval q12 (ieval q21 i))))) => fun (r : Pen q16 (q4 (ieval q8 (ieval q12 (ieval q21 i))))) => fun (ok : q9 (ieval q12
                                                                   (ieval q21 i)) → Settings.Has q17 (q4 (ieval q8 (ieval q12 (ieval q21 i)))) → Fits (q13 (ieval q21 i)) K L ∧ Model (q22 i) P Q) => @dite (Hom (Stage.obj (q13 (ieval q21 i)))
                                                                   (Stage.obj (q22 i))) (q9 (ieval q12 (ieval q21 i)) ∧ Settings.Has q17 (q4 (ieval q8 (ieval q12 (ieval q21 i)))) ∧ Rod.Sends r K P ∧ Rod.Sends r L Q) (@instDecidableAnd (q9
                                                                   (ieval q12 (ieval q21 i))) (Settings.Has q17 (q4 (ieval q8 (ieval q12 (ieval q21 i)))) ∧ Rod.Sends r K P ∧ Rod.Sends r L Q) (Classical.propDecidable (q9 (ieval q12
                                                                   (ieval q21 i)))) (@instDecidableAnd (Settings.Has q17 (q4 (ieval q8 (ieval q12 (ieval q21 i))))) (Rod.Sends r K P ∧ Rod.Sends r L Q) (Classical.propDecidable
                                                                   (Settings.Has q17 (q4 (ieval q8 (ieval q12 (ieval q21 i)))))) (@instDecidableAnd (Rod.Sends r K P) (Rod.Sends r L Q) (Classical.propDecidable (Rod.Sends r K P))
                                                                   (Classical.propDecidable (Rod.Sends r L Q))))) (fun h => CanDraw.draw (q200 i K L P Q r ok h)) (fun h => 0)) q188 :) :); have q215 := (fun (q204 : NSA.Obj.El q11.obj)
                                                                   (q205 : Stage z) (q206 : soil q16 (q4 (ieval q8 (ieval q12 q204)))) (q207 : soil q16 (q4 (ieval q8 (ieval q12 q204)))) (q208 : soil q16 (q4 (ieval q8 (ieval q12 q204))))
                                                                   (q209 : soil q16 (q4 (ieval q8 (ieval q12 q204)))) (q210 : Pen q16 (q4 (ieval q8 (ieval q12 q204)))) (q211 : q9 (ieval q12 q204) → Settings.Has q17 (q4 (ieval q8
                                                                   (ieval q12 q204))) → Fits (q13 q204) q206 q207 ∧ Model q205 q208 q209) (q212 : q9 (ieval q12 q204) ∧ Settings.Has q17 (q4 (ieval q8
                                                                   (ieval q12 q204))) ∧ Rod.Sends q210 q206 q208 ∧ Rod.Sends q210 q207 q209) => have q213 := (q211 (@And.left _ _ q212) (@And.left _ _ (@And.right _ _ q212)) :);
                                                                   (@CanDraw.mk qi1 _ _ _ _ _ _ _ _ _ (And.left q213) (And.right q213) (And.left (@And.right _ _ (@And.right _ _ q212))) (And.right (@And.right _ _
                                                                   (@And.right _ _ q212))) :) :); (@plot_fun q11 (fun i => Stage z) (fun i x => (K L P Q : soil q16 (q4 (ieval q8 (ieval q12 i)))) → Pen q16 (q4 (ieval q8 (ieval q12 i))) → (q9
                                                                   (ieval q12 i) → Settings.Has q17 (q4 (ieval q8 (ieval q12 i))) → Fits (q13 i) K L ∧ Model x P Q) → Hom (Stage.obj (q13 i)) (Stage.obj x)) q19 q203 (fun i =>
                                                                   Stage.instLawProdZoneSpaceH) (fun i x => instLawForallHom) (fun (i : NSA.Obj.El q11.obj) => fun (Y : Stage z) => fun (K : soil q16 (q4 (ieval q8 (ieval q12 i)))) => fun
                                                                   (L : soil q16 (q4 (ieval q8 (ieval q12 i)))) => fun (P : soil q16 (q4 (ieval q8 (ieval q12 i)))) => fun (Q : soil q16 (q4 (ieval q8 (ieval q12 i)))) => fun (r : Pen q16 (q4
                                                                   (ieval q8 (ieval q12 i)))) => fun (ok : q9 (ieval q12 i) → Settings.Has q17 (q4 (ieval q8 (ieval q12 i))) → Fits (q13 i) K L ∧ Model Y P Q) => @dite (Hom (Stage.obj (q13 i))
                                                                   (Stage.obj Y)) (q9 (ieval q12 i) ∧ Settings.Has q17 (q4 (ieval q8 (ieval q12 i))) ∧ Rod.Sends r K P ∧ Rod.Sends r L Q) (@instDecidableAnd (q9 (ieval q12 i))
                                                                   (Settings.Has q17 (q4 (ieval q8 (ieval q12 i))) ∧ Rod.Sends r K P ∧ Rod.Sends r L Q) (Classical.propDecidable (q9 (ieval q12 i))) (@instDecidableAnd (Settings.Has q17 (q4
                                                                   (ieval q8 (ieval q12 i)))) (Rod.Sends r K P ∧ Rod.Sends r L Q) (Classical.propDecidable (Settings.Has q17 (q4 (ieval q8 (ieval q12 i))))) (@instDecidableAnd
                                                                   (Rod.Sends r K P) (Rod.Sends r L Q) (Classical.propDecidable (Rod.Sends r K P)) (Classical.propDecidable (Rod.Sends r L Q))))) (fun h => CanDraw.draw
                                                                   (q215 i Y K L P Q r ok h)) (fun h => 0)) q202 :) :); have q231 := (fun (q219 : NSA.Obj.El q7.obj) (q220 : Stage z) (q221 : Stage z) (q222 : soil q16 (q4 (ieval q8 q219)))
                                                                   (q223 : soil q16 (q4 (ieval q8 q219))) (q224 : soil q16 (q4 (ieval q8 q219))) (q225 : soil q16 (q4 (ieval q8 q219))) (q226 : Pen q16 (q4 (ieval q8 q219)))
                                                                   (q227 : q9 q219 → Settings.Has q17 (q4 (ieval q8 q219)) → Fits q220 q222 q223 ∧ Model q221 q224 q225) (q228 : q9 q219 ∧ Settings.Has q17 (q4
                                                                   (ieval q8 q219)) ∧ Rod.Sends q226 q222 q224 ∧ Rod.Sends q226 q223 q225) => have q229 := (q227 (@And.left _ _ q228) (@And.left _ _ (@And.right _ _ q228)) :);
                                                                   (@CanDraw.mk qi1 _ _ _ _ _ _ _ _ _ (And.left q229) (And.right q229) (And.left (@And.right _ _ (@And.right _ _ q228))) (And.right (@And.right _ _
                                                                   (@And.right _ _ q228))) :) :); (@plot_fun q7 (fun i => Stage z) (fun i x => (Y : Stage z) → (K L P Q : soil q16 (q4 (ieval q8 i))) → Pen q16 (q4
                                                                   (ieval q8 i)) → (q9 i → Settings.Has q17 (q4 (ieval q8 i)) → Fits x K L ∧ Model Y P Q) → Hom (Stage.obj x) (Stage.obj Y)) q19 q218 (fun i => Stage.instLawProdZoneSpaceH)
                                                                   (fun i x => instLawForallHom) (fun (i : NSA.Obj.El q7.obj) => fun (X : Stage z) => fun (Y : Stage z) => fun (K : soil q16 (q4 (ieval q8 i))) => fun (L : soil q16 (q4
                                                                   (ieval q8 i))) => fun (P : soil q16 (q4 (ieval q8 i))) => fun (Q : soil q16 (q4 (ieval q8 i))) => fun (r : Pen q16 (q4 (ieval q8 i))) => fun (ok : q9 i → Settings.Has q17
                                                                   (q4 (ieval q8 i)) → Fits X K L ∧ Model Y P Q) => @dite (Hom (Stage.obj X) (Stage.obj Y)) (q9 i ∧ Settings.Has q17 (q4 (ieval q8 i)) ∧ Rod.Sends r K P ∧ Rod.Sends r L Q)
                                                                   (@instDecidableAnd (q9 i) (Settings.Has q17 (q4 (ieval q8 i)) ∧ Rod.Sends r K P ∧ Rod.Sends r L Q) (Classical.propDecidable (q9 i)) (@instDecidableAnd (Settings.Has q17 (q4
                                                                   (ieval q8 i))) (Rod.Sends r K P ∧ Rod.Sends r L Q) (Classical.propDecidable (Settings.Has q17 (q4 (ieval q8 i)))) (@instDecidableAnd (Rod.Sends r K P) (Rod.Sends r L Q)
                                                                   (Classical.propDecidable (Rod.Sends r K P)) (Classical.propDecidable (Rod.Sends r L Q))))) (fun h => CanDraw.draw (q231 i X Y K L P Q r ok h)) (fun h => 0)) q217 :) :);
                                                                   (@plot_fun q2 (fun i => Prop) (fun i x => (X Y : Stage z) → (K L P Q : soil q16 (q4 i)) → Pen q16 (q4 i) → (x → Settings.Has q17 (q4 i) → Fits X K L ∧ Model Y P Q) → Hom
                                                                   (Stage.obj X) (Stage.obj Y)) (internalSpace (fixed Prop)) q234 (fun i => instLawPropInternalSpaceFixed) (fun i x => instLawForallHom) (fun (i : NSA.Obj.El q2.obj) => fun
                                                                   (flag : Prop) => fun (X : Stage z) => fun (Y : Stage z) => fun (K : soil q16 (q4 i)) => fun (L : soil q16 (q4 i)) => fun (P : soil q16 (q4 i)) => fun (Q : soil q16
                                                                   (q4 i)) => fun (r : Pen q16 (q4 i)) => fun (ok : flag → Settings.Has q17 (q4 i) → Fits X K L ∧ Model Y P Q) => @dite (Hom (Stage.obj X) (Stage.obj Y))
                                                                   (flag ∧ Settings.Has q17 (q4 i) ∧ Rod.Sends r K P ∧ Rod.Sends r L Q) (@instDecidableAnd flag (Settings.Has q17 (q4 i) ∧ Rod.Sends r K P ∧ Rod.Sends r L Q)
                                                                   (Classical.propDecidable flag) (@instDecidableAnd (Settings.Has q17 (q4 i)) (Rod.Sends r K P ∧ Rod.Sends r L Q) (Classical.propDecidable (Settings.Has q17 (q4 i)))
                                                                   (@instDecidableAnd (Rod.Sends r K P) (Rod.Sends r L Q) (Classical.propDecidable (Rod.Sends r K P)) (Classical.propDecidable (Rod.Sends r L Q))))) (fun h => CanDraw.draw
                                                                   (q114 flag X Y K L P Q r ok h)) (fun h => 0)) q233 :) :);
                                                                   (@plot_fun q1 (fun i => HPrime) (fun i x =>
                                                                      (flag : Prop) → (X Y : Stage z) → (K L P Q : soil q16 x) → Pen q16 x → (flag → Settings.Has q17 x → Fits X K L ∧ Model Y P Q) → Hom (Stage.obj X) (Stage.obj Y)) q6
                                                                      (Space.hom (internalSpace (fixed Prop)) q234) (fun i => instLawElInternalSpaceDyn hPrimes) (fun i x => instLawForallHom) (fun (i : NSA.Obj.El q1.obj) =>
                                                                      fun {p : HPrime} => fun (flag : Prop) => fun (X : Stage z) => fun (Y : Stage z) => fun (K : soil q16 p) => fun (L : soil q16 p) => fun (P : soil q16 p) => fun
                                                                      (Q : soil q16 p) => fun (r : Pen q16 p) => fun (ok : flag → Settings.Has q17 p → Fits X K L ∧ Model Y P Q) => @dite (Hom (Stage.obj X) (Stage.obj Y))
                                                                      (flag ∧ Settings.Has q17 p ∧ Rod.Sends r K P ∧ Rod.Sends r L Q) (@instDecidableAnd flag (Settings.Has q17 p ∧ Rod.Sends r K P ∧ Rod.Sends r L Q)
                                                                      (Classical.propDecidable flag) (@instDecidableAnd (Settings.Has q17 p) (Rod.Sends r K P ∧ Rod.Sends r L Q) (Classical.propDecidable (Settings.Has q17 p))
                                                                      (@instDecidableAnd (Rod.Sends r K P) (Rod.Sends r L Q) (Classical.propDecidable (Rod.Sends r K P)) (Classical.propDecidable (Rod.Sends r L Q))))) (fun h => CanDraw.draw
                                                                      (q114 flag X Y K L P Q r ok h)) (fun h => 0)) q236 :))

lemma paints_render {flag : Prop} {ok}
    (on : flag) (hp : z.Has p) (low : r.Sends K P) (high : r.Sends L Q) :
    Paints X Y (render flag X Y K L P Q r ok) P r := by
  classical
  rw [render,dif_pos ⟨on,hp,low,high⟩]; exact CanDraw.paints _

end Boat
end OAI.NumberTheory.RankCircuits.Square
