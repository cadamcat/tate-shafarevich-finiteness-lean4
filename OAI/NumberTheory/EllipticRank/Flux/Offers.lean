-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Flux.Offer
public import OAI.NumberTheory.EllipticRank.Flux.Invoice
public import OAI.NumberTheory.RankCircuits.NSA.RSumMore

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open ScaleSeq
variable [Regime z] {m : Mill z}
namespace Job
variable {p : Job m} {I J : NSA.Obj.{0}} [z.G.Small I] [z.G.Small J]

open HX.Obj Harp
variable {T : NSA.Obj.{0}} {α : Type*}

def canvas (p : Job m) : Canvas p.pool p.V := p.ok.plain_V.canvas.some

abbrev MoldV (p : Job m) (u : α → p.V.Sub) : Mold m α := ⟨p.V,u⟩

/-- Use identity graph to charge travel (up to additive constant, per slot pair). -/
theorem edge_offer (I : NSA.Obj.{0}) [z.G.Small I] (u v : α → p.V.Sub) :
    Offer p.pool (((p.MoldV u).pow I).prod ((p.MoldV v).pow I))
      (fun (_ : T) x => z.G.res (hcard I) * (u x).travel (v x)) := by
  apply Offer.const ((p.canvas.pow I).graph (p.canvas.pow I) (.id _)) (p.V.pow I).dim
  intro x
  change (((u x).pow I).prod ((v x).pow I)).travel _ = _
  rw [travel_graph_epi (f := Hom.id _) (by intro _ y; exact ⟨y,by simp⟩),
      Hom.id_preimage, travel_pow]

abbrev Repeat := HFin (EjN 20)
instance : z.G.Small Repeat := Scale.small_hFin (by (set_option backward.isDefEq.respectTransparency false in
                                                     rename_i qi1 _ _
                                                     let q2 : (Hy ℝ) := hnatCast (EjN 20)
                                                     have q3 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 20) 50 rfl)
                                                     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                     let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                     let q6 := Tropic.Step.one q5
                                                     have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 20) (Ej 50) q6) (@Iff.refl _) q3
                                                     have q8 := Tropic.Step.cmp_link q5 (Scale.v z.G) (Ej 50) q6 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q7)
                                                     have q9 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 20) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 20))
                                                       (Tropic.fork q5 3 (fun h => Ej 50) fun h => q2)) }) 2 (Tropic.Step.cost q5 (Ej 20)) 9 rfl rfl
                                                     have q10 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Ej 0) (Ej 20)) (Scale.v z.G))
                                                     have q11 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q10)
                                                     have q12 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 20 rfl)
                                                     have q13 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 0) (Ej 20) q6) (@Iff.refl _) q12
                                                     let q14 := Tropic.Step.two q5
                                                     have q15 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 20) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 20))
                                                       (Tropic.fork q5 3 (fun h => Ej 50) fun h => q2)) }) 1 (Ej 20) 9 rfl rfl
                                                     have q16 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Ej 0) (Ej 20)) (Scale.v z.G))
                                                     have q17 := Tropic.Mag.weak _ _ _ q14 _ _ q15 _ _ q9 (Tropic.Step.cost_lb q5 (Ej 20)) (Tropic.Step.cmp_z _ _ _ _ q13) q16
                                                     have q18 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q9 q11) _ q17
                                                     have q19 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q6 9 rfl rfl))) _ q18
                                                     have q20 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 20) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 20))
                                                       (Tropic.fork q5 3 (fun h => Ej 50) fun h => q2)) }) 0 q6 9 rfl rfl
                                                     have q21 := Tropic.checked q5 ({ base := 9, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 20) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 20))
                                                       (Tropic.fork q5 3 (fun h => Ej 50) fun h => q2)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))
                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2))
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
                                                     have q22 := Tropic.Mag.forceOut _ _ _ _ _ _ q20 _ _ q15 q13 q8 _ q19 q21
                                                     have q23 := Tropic.Mag.joinOut _ _ _ _ q22 (@Tropic.Mag.forceOut q5 _ _ _ q6 _ q20 _ _ (@Tropic.spot_intro q5 _ 3 _ 9 rfl rfl) q7 q8 _ (@Tropic.Mag.weak q5 _ _ _ _ _
                                                       (@Tropic.spot_intro q5 _ 3 _ 9 rfl rfl) q6 _ q20 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q7) (@Tropic.Mag.rightMark q5 _ _ _ q10)) (@Tropic.checked q5 _ _ 9 rfl rfl))
                                                     have q25 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Ej 20) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩)
                                                       (⟨1, 0, 0⟩) rfl
                                                     have q26 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 (nat_lit 1)
                                                       (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                                                     have q27 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q25 q26
                                                     have q28 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q2 (Ej 20)) (Tropic.X.NF.atom q5 q2) (Tropic.X.NF.atom q5 (Ej 20)) q27
                                                     have q29 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 _) (@EjN_cast _))
                                                     have q30 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5))
                                                     have q31 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩)
                                                       (⟨0, 1, 0⟩) rfl
                                                     have q32 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q31 q25 q30
                                                     have q33 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q2 _ _ _ q28 q29) q32
                                                     have q34 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Ej 20) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩)
                                                       (⟨0, 1, 0⟩) rfl
                                                     have q36 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 (nat_lit 1)
                                                       (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                                                     have q37 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q25 q36
                                                     have q38 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩)
                                                       (⟨1, 0, 0⟩) rfl
                                                     have q47 := fun (q1 : ¬Scale.Mod z.G q2) => have q41 := (fun (q24 : ¬Tropic.Promo q5 true q2 (Ej 20)) => have q35 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack q5 q2 _ _ _
                                                       (Tropic.X.NF.atom q5 (Ej 20)) q24) q34 :); have q39 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q35 q33 q37) (Tropic.X.NF.atom q5 q2) q38 :);
                                                       have q40 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (EjN 20)) q39 :); (Tropic.Step.cmp_z q5 (Scale.v z.G) q2 q6 q1 q40 :) :); have q42 := (Tropic.Step.promo_cmp _ _ _ _
                                                       (Classical.byContradiction q41) :); have q43 := (Tropic.Mag.weak _ _ _ q14 _ _ (@Tropic.spot_intro q5 _ 4 q2 9 rfl rfl) _ _ q15 q42 (Tropic.Step.cmp_z q5 (Scale.v z.G) q2 q6 q1) q16 :);
                                                       have q44 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q20)) _ (Tropic.Mag.marked _ _ _ _ _ q9 q11)) _
                                                       (Tropic.Mag.plus _ _ _ _ q17 _ q43) :); have q45 := (Tropic.Mag.forceOut _ _ _ _ _ _ q20 _ _ (@Tropic.spot_intro q5 _ 4 q2 9 rfl rfl) q1 q8 _ q44 (@Tropic.checked q5 _ _ 9 rfl rfl) :);
                                                       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q23 q45) :)
                                                     exact Classical.byContradiction q47))

abbrev Links (p : Job m) := Repeat ×ᵢ p.guards
/-- Guard-layout slots: two slots for each guard repetition. -/
abbrev Eyes (p : Job m) := UnionObj p.Links p.Links

/-- Guard graph layout charges twice spill per link. -/
theorem guard_offer (u : α → p.V.Sub) :
    Offer p.pool ((p.MoldV u).pow p.Eyes)
      (fun (_ : T) x => 2 * tier z 20 * p.base.leaks (u x)) := by
  refine Offer.via ?_ (.split _ _ _) (p.canvas.pow _)
  let f : p.Links → p.V ⟶ₕ p.V := fun i => p.guardMap (isnd i)
  have hf : Legal f := by unfold f; exact fun I => plot_fun fun J r x a => Plot.app (legal_guard p J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2)
    (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty Repeat) p.guards) J) a))
  obtain ⟨d,hd,w⟩ := p.ok.plain_guard
  let cv := p.canvas.pow p.Links
  refine Offer.const (Shade.block (hA := by exact fun I => plot_fun fun J r x a => legal_auto p.V J) (hB := by exact fun I => plot_fun fun J r x a => legal_auto p.V J) (hf := by exact fun I => hf I)
    (hd := by exact fun I => plot_fun fun J r x a => @plot_subtype_mk J (fun i => Pool.Paint p.pool (prod p.V p.V).wire) (Space.prod (internalSpace Dyn) (Space.prod (internalSpace Dyn) (Space.prod (internalSpace Dyn) (Space.prod
                (internalSpace Dyn) (internalSpace Dyn))))) (fun i => Pool.Paint.instLawProdInternalSpaceDyn) (fun i d => Pool.Paint.read d m = (f (x i)).graph.zone) (fun i => d (isnd (x i))) (fun i => w (isnd (x i))) (Plot.app (hd J)
    (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push
    ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Repeat) p.guards) J) a)))) (f := f) (fun i => ⟨_,w (isnd i)⟩) (cv.prod cv))
    (p.V.pow p.Links).dim ?_
  intro x
  change (((u x).pow p.Links).prod ((u x).pow p.Links)).travel _ = _
  rw [travel_graph_guard,spill_block (hA := by exact fun I => plot_fun fun J r x a => legal_auto p.V J) (hf := by exact fun I => hf I) (hu := by exact fun I => plot_fun fun J r x_1 a => legal_auto (u x) J) f (fun _ => u x)]
  unfold f
  rw [Scale.sum_prod (by exact fun I => plot_fun fun J r x_1 a => Plot.app (Plot.app (Plot.app (legal_spill J) (legal_auto p.V J)) (Plot.app (legal_guard p J) (Transfer.Prog.plot_read
                           ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push
                           ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Repeat) p.guards) J) a)))) (legal_auto (u x) J))]
  simp only [isnd_ipair]
  rw [Scale.sum_const,mul_assoc,hcard_hFin]
  rfl

namespace Menu
variable (d : Menu p)

/-- Stacked tube carrier. -/
abbrev Bin := Πₕ i, p.src (d i)

/-- Product of the tube test cuts for this menu. -/
def probe (V : p.V.Sub) : d.Bin.Sub :=
  Sub.pi (fun i => p.base.test (d i) V)

theorem charge_probe (V : p.V.Sub) :
    charge m (d.probe V) = d.testCost p.base V :=
  charge_pi (hA := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Seat.legal_src p J) (legal_auto (base p) J)) (Plot.app (legal_ieval_const d J) a))
    (hU := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Seat.legal_test J) (legal_auto (base p) J)) (Plot.app (legal_ieval_const d J) a)) (legal_auto V J)) (fun i => p.base.test (d i) V)

theorem bareBin : Bare d.Bin :=
  Bare.pi (hA := by exact fun I => plot_fun fun J r x a => Plot.app (legal_src p J) (Plot.app (legal_ieval_const d J) a)) (fun i => p.ok.bare_src (d i))

set_option maxRecDepth 100000 in
theorem has_canvas : Nonempty (Canvas p.pool d.Bin) := by
  obtain ⟨a,ha,ga⟩ := p.ok.plain_tube
  obtain ⟨b,hb,gb⟩ := p.ok.plain_den
  exact ⟨Canvas.pi (hA := by exact fun I => plot_fun fun J r x a => Plot.app (legal_src p J) (Plot.app (legal_ieval_const d J) a)) (hc := by 
        (set_option backward.isDefEq.respectTransparency false in
         rename_i qi1
         let q6 := p.toRequest
         have q9 := Input.instLightGMarks z
         have q10 := @Request.small z m q6
         let q11 := pow q6.V q6.K
         let q16 := Space.prod (internalSpace Dyn) (Space.prod (internalSpace Dyn) (Space.prod (internalSpace Dyn) (Space.prod (internalSpace Dyn) (internalSpace Dyn))))
         exact fun (q1 : Probe) => have q21 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El Page) (q5 : Plot q4) => have q7 := (Plot.app (@legal_ieval_const Page q6.tests d q2) q5 :);
           have q8 := (Plot.app (@Canvas.legal_source z m p.pool q2) (Plot.app (@legal_src _ qi1 m p q2) q7) :); have q12 := (@legal_auto _ _ _ (@Obj.instAllLegal z.G (Input.sig z) m.C) q11 q2 :); have q13 := (Plot.app (Plot.app q8 q12)
           (Plot.app (@legal_tube _ qi1 m p q2) q7) :); have q15 := (fun (q14 : NSA.Obj.El q2.obj) => ga (ieval d (q4 q14)) :); have q17 := (@plot_subtype_mk _ (fun i => Pool.Paint p.pool (prod (q6.src (ieval d (q4 i))) q11).wire) q16
           (fun i => Pool.Paint.instLawProdInternalSpaceDyn) (fun i d_1 => Pool.Paint.read d_1 m = (q6.tube (ieval d (q4 i))).graph.zone) (fun i => a (ieval d (q4 i))) q15 (Plot.app (ha q2) q7) :); have q19 := (fun
           (q18 : NSA.Obj.El q2.obj) => gb (ieval d (q4 q18)) :); have q20 := (@plot_subtype_mk _ (fun i => Pool.Paint p.pool (q6.src (ieval d (q4 i))).wire) q16 (fun i => Pool.Paint.instLawProdInternalSpaceDyn) (fun (i : NSA.Obj.El q2.obj)
           (d_1 : Pool.Paint p.pool (q6.src (ieval d (q4 i))).wire) => Pool.Paint.read d_1 m = Sub.zone ⊥) (fun i => b (ieval d (q4 i))) q19 (Plot.app (hb q2) q7) :); (Plot.app (Plot.app q13 q17) q20 :) :);
           (@plot_fun q1 (fun i => NSA.Obj.El Page) (fun i x => Canvas p.pool (q6.src (ieval d x))) (internalSpace Dyn) (Space.prod q16 q16) (fun i => instLawElInternalSpaceDyn Page) (fun i x => instLawProdProd) (fun i i_1 => Canvas.source
              ⟨a (ieval d i_1), ga (ieval d i_1)⟩ ⟨b (ieval d i_1), gb (ieval d i_1)⟩) q21 :))) (fun i => Canvas.source
    (f := p.tube (d i)) ⟨_,ga (d i)⟩ ⟨_,gb (d i)⟩)⟩

/-- Slots for tube outputs. -/
abbrev Cells (p : Job m) := Page ×ᵢ p.K

abbrev moldBin (z : α → d.Bin.Sub) : Mold m α := ⟨_,z⟩

/-- Joint graph charges travel to probe. -/
theorem tube_offer (v : α → p.V.Sub) (w : α → d.Bin.Sub) :
    Offer p.pool (((p.MoldV v).pow (Cells p)).prod (d.moldBin w))
      (fun (_ : T) x => (w x).travel (d.probe (v x))) := by
  obtain ⟨cb⟩ := d.has_canvas
  refine Offer.via ?_ ((Mold.Folds.flip _ _).trans
    (.prod (.refl _) (.block _ _ _))) ((p.canvas.pow _).prod cb)
  obtain ⟨a,ha,ga⟩ := p.ok.plain_tube
  let f : ∀ i, p.src (d i) ⟶ₕ p.V.pow p.K := fun i => p.tube (d i)
  have hf : Legal f := by unfold f; exact fun I => plot_fun fun J r x a => Plot.app (legal_tube p J) (Plot.app (legal_ieval_const d J) a)
  let Y := (p.V.pow p.K).pow Page
  refine Offer.const (Shade.block (hA := by exact fun I => plot_fun fun J r x a => Plot.app (legal_src p J) (Plot.app (legal_ieval_const d J) a)) (hB := by exact fun I => plot_fun fun J r x a => legal_auto (pow p.V p.K) J)
    (hf := by exact fun I => hf I) (hd := by exact fun I => plot_fun fun J r x a_1 => @plot_subtype_mk J (fun i => Pool.Paint p.pool (prod (p.src (ieval d (x i))) (pow p.V p.K)).wire) (Space.prod (internalSpace Dyn) (Space.prod
                                               (internalSpace Dyn) (Space.prod (internalSpace Dyn) (Space.prod (internalSpace Dyn) (internalSpace Dyn))))) (fun i => Pool.Paint.instLawProdInternalSpaceDyn) (fun i d_1 =>
                                               Pool.Paint.read d_1 m = (f (x i)).graph.zone) (fun i => a (ieval d (x i))) (fun i => ga (ieval d (x i))) (Plot.app (ha J) (Plot.app (legal_ieval_const d J) a_1))) (f := f) (fun i => ⟨_,ga
    (d i)⟩)
    (cb.prod ((p.canvas.pow p.K).pow Page))) Y.dim ?_
  have epi : (Hom.block f).Surjective := by
    rw [← Hom.range_eq_top_iff, Hom.range_block (hA := by exact fun I => plot_fun fun J r x a => Plot.app (legal_src p J) (Plot.app (legal_ieval_const d J) a)) (hB := by exact fun I => plot_fun fun J r x a => legal_auto (pow p.V p.K) J)
      (hg := by exact fun I => hf I)]
    exact of_eq_true
            (Eq.trans
              (congrFun'
                (congrArg Eq
                  (Eq.trans
                    (congrArg Sub.pi
                      (funext fun i =>
                        (fun x_0 => (fun x_0 => Hom.Surjective.range (p.ok.epi x_0)) x_0) (ieval d i)))
                    (Sub.pi_top (id fun I => plot_fun fun J r x a => legal_auto (pow p.V p.K) J))))
                ⊤)
              (eq_self ⊤))
  intro x
  change ((w x).prod (((v x).pow p.K).pow Page)).travel _ = _
  rw [travel_graph_epi epi, Hom.preimage_block_pi (hA := by exact fun I => plot_fun fun J r x a => Plot.app (legal_src p J) (Plot.app (legal_ieval_const d J) a)) (hB := by exact fun I => plot_fun fun J r x a => legal_auto (pow p.V p.K) J)
    (hg := by exact fun I => hf I) (hV := by exact fun I => plot_fun fun J r x_1 a => legal_auto (Sub.pow (v x) p.K) J)]
  rfl
