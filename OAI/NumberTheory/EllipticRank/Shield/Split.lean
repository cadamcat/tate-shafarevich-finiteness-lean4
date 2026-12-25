-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.EllipticRank.Shield.Balance
public import OAI.NumberTheory.EllipticRank.Down.SoundScan

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Shield
open NSA Growth HX Pas
set_option synthInstance.maxSize 4096

namespace Split
variable {z : Plates true} [Rooted z] [HIdx z.L] {r : Rolling z} {b : Span z}

local instance (r : Rolling z) (b : Span z) : HIdx (r.trial b).L :=
  inferInstanceAs (HIdx z.L)

variable (t : Deck (r.trial b).toPlates)

def side (c : Span z) : Deck (r.trial c).toPlates := { t with }

def root : Deck z :=
  { t with
    charge := by
      have le : z.sharp ≤ (r.trial b).sharp := by
        rw [Rooted.sharp]
        exact (r.trial b).sharp_ge
      have g := t.charge
      change (r.trial b).fare t.p _ ≺ₐ[z.sharp.v] 1
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1 qi2
       let q2 := Scale.v z.sharp
       let q3 := (Rolling.trial r b).toParams
       have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
       let q7 := Tropic.Step.one q6
       let q8 := q3.toSettings
       have q10 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q8.h) (Scale.v q8.G) q7) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q8))
       let q11 := Scale.v q8.sharp
       have q12 := Tropic.Step.cmp_link q6 q11 (Scale.v q8.G) q7 (@And.right _ _ (@And.right _ _ (@Settings.on_G q8))) (Tropic.Step.cmp_z _ _ _ _ q10)
       have q14 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.cost q6 q2) fun h => q7) (Tropic.fork q6 2 (fun h => q2) fun h => hintCast (hnatCast
         (Plates.hdigit t.p t.w)) * HPrime.log t.p / hnatCast q8.n) }) 1 q7 7 rfl rfl
       have q15 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q14)
       let q17 := Tropic.Step.two q6
       have q18 := @Iff.mp _ (¬Tropic.Cmp q6 q17 q2 q7) (@Iff.refl _) (@And.left _ _ (@Settings.on_sharp _))
       have q19 := Tropic.Step.cmp_link _ q17 _ _ (Tropic.Step.cost_lb q6 q2) (Tropic.Step.cmp_z _ _ _ _ q18)
       have q23 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.cost q6 q2) fun h => q7) (Tropic.fork q6 2 (fun h => q2) fun h => hintCast (hnatCast
         (Plates.hdigit t.p t.w)) * HPrime.log t.p / hnatCast q8.n) }) 0 (Tropic.Step.cost q6 q2) 7 rfl rfl
       have q26 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.cost q6 q2) fun h => q7) (Tropic.fork q6 2 (fun h => q2) fun h => hintCast (hnatCast
         (Plates.hdigit t.p t.w)) * HPrime.log t.p / hnatCast q8.n) }) 2 q2 7 rfl rfl
       have q27 := Tropic.checked q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.cost q6 q2) fun h => q7) (Tropic.fork q6 2 (fun h => q2) fun h => hintCast (hnatCast
         (Plates.hdigit t.p t.w)) * HPrime.log t.p / hnatCast q8.n) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
         (Nat.pow 7 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))))) 7 rfl rfl
       have q29 := fun (q16 : Tropic.Cmp q6 q17 (Tropic.Step.cost q6 q2) q7) => have q20 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 0 _ 7 rfl rfl) _ _ q14 q16 q19 (Tropic.Mag.rootMark q6 q17) :);
         have q21 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q17 _ q15) _ q20 :); have q22 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 0 _ 7 rfl rfl) _ q21 (@Tropic.checked q6 _ _ 7 rfl rfl) :);
         have q24 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q23 q22) _ (@Tropic.Mag.weak q6 _ q17 q17 q2 _ (@Tropic.spot_intro q6 _ 2 q2 7 rfl rfl) _ _ q23 (Tropic.Step.cost_lb q6 q2) (Tropic.Step.cmp_z _ _ _ _ q18)
         (Tropic.Mag.rootMark q6 q17)) :); have q25 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q17 _ (Tropic.Mag.ofOne _ _ _ q14)) _ q24 :); have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ q26 q18 q12 _ q25 q27 :);
         (Tropic.Mag.finish _ _ q28 :)
       have q30 := Tropic.Mag.weak _ _ _ q17 _ _ q23 _ _ q26 (Tropic.Step.cost_ub _ _ q29) q19 (Tropic.Mag.twoMark q6 q11)
       have q31 := Tropic.Mag.plus _ _ _ _ q30 _ (@Tropic.Mag.weak q6 _ q11 q11 q2 _ q26 q7 _ q14 le (Tropic.Step.cmp_z _ _ _ _ q18) (@Tropic.Mag.rootMark q6 q11))
       have q32 := Tropic.Mag.ofUnit q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.cost q6 q2) fun h => q7) (Tropic.fork q6 2 (fun h => q2) fun h => hintCast (hnatCast
         (Plates.hdigit t.p t.w)) * HPrime.log t.p / hnatCast q8.n) }) q11 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) q15
       have q33 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 0 _ 7 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q32 _ q31) (@Tropic.checked q6 _ _ 7 rfl rfl)
       have q34 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.cost q6 q2) fun h => q7) (Tropic.fork q6 2 (fun h => q2) fun h => hintCast (hnatCast
         (Plates.hdigit t.p t.w)) * HPrime.log t.p / hnatCast q8.n) }) 3 (hintCast (hnatCast (Plates.hdigit t.p t.w)) * HPrime.log t.p / hnatCast q8.n) 7 rfl rfl
       have q36 := @Iff.mp _ (¬Tropic.Cmp q6 q11 q7 (hintCast (hnatCast (Plates.hdigit t.p t.w)) * HPrime.log t.p / hnatCast q8.n)) (@Iff.refl _) g
       have q37 := Tropic.checked q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.cost q6 q2) fun h => q7) (Tropic.fork q6 2 (fun h => q2) fun h => hintCast (hnatCast
         (Plates.hdigit t.p t.w)) * HPrime.log t.p / hnatCast q8.n) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3)))) (Tropic.Pack.plus (Tropic.Pack.spot
         (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
       have q39 := fun (q1 : ¬Much q2 (Params.fare q3 t.p (hnatCast (Plates.hdigit t.p t.w))) 1) => have q9 := (fun (q4 : ¬Tropic.Cmp q6 q2 q7 (hintCast (hnatCast (Plates.hdigit t.p t.w)) * HPrime.log t.p / hnatCast q8.n)) => q1
         (@Iff.mpr _ _ (@Iff.refl _) q4) :); have q13 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q9) q12 :); have q35 := (Tropic.Mag.weak _ _ _ _ _ _ q14 _ _ q34 (Classical.byContradiction q9) q12 q33 :);
         have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ q14 q36 q13 _ q35 q37 :); (Tropic.Mag.finish _ _ q38 :)
       exact Classical.byContradiction q39) }

variable (a : Stencil) [z.G.Small a.I]

local instance (r : Rolling z) (b : Span z) (I : NSA.Obj.{0}) [z.G.Small I] :
    (r.trial b).G.Small I := inferInstanceAs (z.G.Small I)

omit [HIdx z.L] in
lemma thin (hz : Thin z) (r : Rolling z) (c : Span z) : Thin (r.trial c).toPlates :=
  ⟨hz.mod,hz.test⟩

abbrev tri (G : Scale) (x y z : G.R) := x+y+z

lemma cost_split (hz : Thin z) (c d : Span z)
    (eq : z.unit = b.amount + c.amount + d.amount) :
    tri z.G (t.cost a) ((side t c).cost a) ((side t d).cost a) =
      (root t).cost a := by
  rw [t.cost_formula _ (thin hz ..), (side t c).cost_formula _ (thin hz ..),
    (side t d).cost_formula _ (thin hz ..), (root t).cost_formula _ hz, eq,
    add_mul, add_mul]
  rfl

lemma fee_split (split : r.SoundScan) :
    ∃ c d : Span z, z.unit = b.amount + c.amount + d.amount ∧
      tri z.G (t.fee a) ((side t c).fee a) ((side t d).fee a) ≤ (root t).fee a := by
  obtain ⟨c,d,h,k⟩ := split b
  refine ⟨c,d,h,?_⟩
  rw [t.fee_fluency, (side t c).fee_fluency, (side t d).fee_fluency, (root t).fee_fluency]
  exact k t.s t.live t.live t.p t.has a.I ((root t).out a) ((root t).path a)
    (by exact fun I => Deck.legal_out (root t) a I) (by exact fun I => Deck.legal_path (root t) a I) (fun i => t.cut_le _) ((root t).path_flies _)
    (fun e => (side t e).path_flies _)

private lemma peel {G : Scale} {P Q x y z l m n ε : G.R}
    (u : tri G x y z ≤ P) (v : tri G l m n = Q)
    (h : m ≤ y) (k : n ≤ z) (w : P - Q ≤ ε) :
    x ≤ l + ε := by
  unfold tri at *
  linarith

lemma bridge (gz : Gauges z) (hz : Thin z) (split : r.SoundScan)
    (l u : Stencil) [z.G.Small l.I] [z.G.Small u.I]
    (p : Profile t.span)
    (below : ∀ k, l.depth k ≤ p.target k)
    (above : ∀ k, p.target k ≤ u.depth k)
    {ε : (r.trial b).G.R} (w : (root t).vol u - (root t).vol l ≤ ε) :
    t.fee u ≤ t.cost l + ε := by
  obtain ⟨c,d,h,k⟩ := fee_split t u split
  have sib (e : Span z) : (side t e).cost l ≤ (side t e).fee u :=
    ((side t e).scan_mono l (fun i => (below i).trans (above i)) _).trans ((side t e).fee_lower u)
  exact peel (G := z.G) k (cost_split t l hz c d h) (sib c) (sib d)
    (((root t).gauge_bound gz l u (fun i j => (below i).trans
      ((p.slope i j).trans (by have v := above j; (suffices q0 : ∀ (capture : ℕ → ℕ), ∀ (x28 : ℕ), ∀ (x29 : ℕ → ℕ), ∀ (x30 : ℕ → ℕ), (capture x28 ≤ x29 (x30 x28)) → ∀ (x32 : ℕ), @LE.le ℕ Nat.instPreorder.toLE (capture x28 + (x32 - x28))
                                                     (x29 (x30 x28) + (x32 - x28)) from (by
                                                      set_option backward.isDefEq.respectTransparency false in
                                                      rename_i qi1 qi2 _ _
                                                      let q14 := ieval p.target j
                                                      have q16 := @ieval._proof_1 (fixed ℕ) (fixed ℕ) u.time (ieval u.bucket j)
                                                      let q26 := i - j
                                                      have q39 := @instAddHy._proof_1 ℕ instAddNat (Stencil.depth u j) q26
                                                      have q61 := fun (q1 : ShelfModel.Stage) => have q2 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q1)
                                                        (@Transfer.tr_std q1 Type ℕ) :); have q3 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q2 (@Transfer.tr_std q1 Type ℕ) :);
                                                        have q4 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q3 :); have q59 := (fun (q5 : ShelfModel.Sample → ℕ → ℕ) (q6 : Rep q1 p.target q5) => have q57 := (fun
                                                        (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q1 j q7) => have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ) (fixed ℕ) p.target j) _
                                                        (@Transfer.Prog.models_push q1 _ _ _ _ j _ q7 (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q5 q3 q6) q8) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14 _
                                                        (fun i => q5 i (q7 i)) (@Transfer.Prog.models_empty q1) q13 :); have q55 := (fun (q9 : ShelfModel.Sample → ℕ → ℕ) (q10 : Rep q1 u.time q9) => have q18 := (Transfer.Prog.models_push _
                                                        (fun ρ => ρ.1.2 → ρ.2) (Arr (fixed ℕ) (fixed ℕ)) _ u.time _ q9 q3 q10 :); have q53 := (fun (q11 : ShelfModel.Sample → ℕ → ℕ) (q12 : Rep q1 u.bucket q11) =>
                                                        have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ) (fixed ℕ) u.bucket j) _ (@Transfer.Prog.models_push q1 _ _ _ _ j _ q7
                                                        (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q11 q3 q12) q8) :); have q19 := (@Transfer.Prog.models_push q1 ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2)
                                                        (fixed ℕ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (fixed ℕ) (fixed ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
                                                        (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℕ)) (fixed ℕ)) u.time) (ieval u.bucket j) (fun i =>
                                                        ⟨⟨⟨PUnit.unit, ℕ⟩, ℕ⟩, q9 i⟩) (fun i => q11 i (q7 i)) q18 q17 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Stencil.depth u j) _ (fun i => q9 i (q11 i
                                                        (q7 i))) q15 (Transfer.Prog.rep_read _ _ _ _ _ q16 _ q19) :); have q21 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q20 :); have q52 := (fun (q22 : Reidx q1)
                                                        (q23 : ∀ (i : ShelfModel.Sample), q5 (q22.run i) (q7 (q22.run i)) ≤ q9 (q22.run i) (q11 (q22.run i) (q7 (q22.run i)))) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                        (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q22.stage) (@Transfer.tr_std q22.stage Type ℕ) :); have q28 := (Transfer.Prog.models_push _ (fun ρ =>
                                                        Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q27 (@Transfer.tr_std q22.stage Type ℕ) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (fixed ℕ)
                                                        (fixed ℕ)) _ p.target _ (fun i => q5 (q22.run i)) q28 (Rep.reidx q6 q22) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed ℕ) _ j _ (fun i => q7 (q22.run i)) q29
                                                        (Rep.reidx q8 q22) :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ) (fixed ℕ) p.target j) _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                        (fixed ℕ) _ q14 _ (fun i => q5 (q22.run i) (q7 (q22.run i))) (@Transfer.Prog.models_empty q22.stage) q31 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ)
                                                        (fixed ℕ) u.bucket j) _ (@Transfer.Prog.models_push _ _ _ _ _ j _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q28 (@Rep.reidx q1 _ _ u.bucket q11 q12 q22)) (Rep.reidx q8 q22)) :);
                                                        have q41 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (fixed ℕ) (fixed ℕ)) _ u.time _ (fun i => q9 (q22.run i)) q28 (Rep.reidx q10 q22) :);
                                                        have q42 := (@Transfer.Prog.models_push q22.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) (fixed ℕ) (Transfer.Prog.push
                                                        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (fixed ℕ) (fixed ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                                                        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℕ)) (fixed ℕ)) u.time) (ieval u.bucket j) (fun i => ⟨⟨⟨PUnit.unit, ℕ⟩, ℕ⟩, q9
                                                        (q22.run i)⟩) (fun i => q11 (q22.run i) (q7 (q22.run i))) q41 q40 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Stencil.depth u j) _ (fun i => q9 (q22.run i)
                                                        (q11 (q22.run i) (q7 (q22.run i)))) (@Transfer.Prog.models_empty q22.stage) (Transfer.Prog.rep_read _ _ _ _ _ q16 _ q42) :); have q50 := (fun (q24 : ShelfModel.Sample → ℕ)
                                                        (q25 : Rep q22.stage i q24) => have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q24 (@Transfer.Prog.models_empty q22.stage) q25 :);
                                                        have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ (fun i => q7 (q22.run i)) q33 (Rep.reidx q8 q22) :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _
                                                        (@instSubHy._proof_1 ℕ instSubNat i j) _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q26 _ (fun i => q24 i - q7 (q22.run i)) q32 q35 :);
                                                        have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q14 q26) _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q14 + q26) _
                                                        (fun i => q5 (q22.run i) (q7 (q22.run i)) + (q24 i - q7 (q22.run i))) (@Transfer.Prog.models_empty q22.stage) q37 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                        (fixed ℕ) _ q26 _ (fun i => q24 i - q7 (q22.run i)) q43 q35 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Stencil.depth u j + q26) _ (fun i => q9 (q22.run i)
                                                        (q11 (q22.run i) (q7 (q22.run i))) + (q24 i - q7 (q22.run i))) q38 (Transfer.Prog.rep_read _ _ _ _ _ q39 _ q44) :); have q46 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                                        ρ.1.2 ≤ ρ.2) _ _ q45 :); have q48 := (fun (q47 : ShelfModel.Sample) => q0 _ _ _ _ (q23 q47) (q24 q47) :); (Transfer.doneBase q22.stage _ (Transfer.finish _ _ q46 q48) :) :);
                                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22.stage Type ℕ) q50 :) :); (Transfer.dischargeProof _ _ _ v _ q21 q52 :) :); (Transfer.dischargeFixed _ _ (Line
                                                        (fixed ℕ)) _ _ q4 q53 :) :); (Transfer.dischargeFixed _ _ (Line (fixed ℕ)) _ _ q4 q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q57 :) :);
                                                        (Transfer.dischargeFixed _ _ (Line (fixed ℕ)) _ _ q4 q59 :)
                                                      exact Transfer.doneClose _ _ q61); clear i j v; intro capture j capture capture v i); omega)))).trans w)

lemma balance (gz : Gauges z) (hz : Thin z) (split : r.SoundScan) :
    t.Balance := by
  intro p l u _ _ below above
  apply le_of_forall_pos_le_add
  intro ε h
  obtain ⟨m,n,_,_,low,high,w⟩ := (root t).fine p hz h
  exact (t.scan_mono l (fun i => (below i).trans (high i)) _).trans
    ((bridge t gz hz split m n p low high w).trans
      (add_le_add (t.scan_mono m (fun i => (low i).trans (above i)) _) le_rfl))
