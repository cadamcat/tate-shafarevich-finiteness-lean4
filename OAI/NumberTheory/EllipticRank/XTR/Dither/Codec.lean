-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Dither.Fix

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Dither
open NSA Growth Tally HX HX.Obj Classical
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

variable {t : Tilt G}

variable {Ω : NSA.Obj.{0}}

/-- Transport from random sectors in V to a fixed amplified sector,
as a natural transformation on raw V cuts. -/
structure Codec (t : Tilt G) [HFinite Ω] [Nonempty Ω]
    (S : Ω → V.Sector) (δ : G.R) where
  out : (t.Deck V).Sector
  push : (Ω → V.Sub) → t.Hand Ω → out.obj.Sub
  legal_push : Legal push
  mono {X Y} (lX : Legal X) (lY : Legal Y) (h : ∀ o, X o ≤ Y o) (x) : push X x ≤ push Y x
  natural (X : Ω → V.Sub) (g : Ω → Ω) (x y : t.Hand Ω)
      (h : ∀ i, g (x i) = y i) : push (fun o => X (g o)) x = push X y
  n : G.R
  many : t.M ≤ n
  few : n ≤ 2*t.M
  size :
    |out.obj.dim - n * ravg (fun o => (S o).obj.dim)| ≤ δ
  upper {X Y} (lX : Legal X) (lY : Legal Y) :
    ravg (fun x => (push X x).leak (push Y x)) ≤ n * ravg (fun o => (X o).leak (Y o))
  lower {X Y} (lX : Legal X) (lY : Legal Y)
      (bX : ∀ o, (S o).lo ≤ X o ∧ X o ≤ (S o).hi)
      (bY : ∀ o, (S o).lo ≤ Y o ∧ Y o ≤ (S o).hi) :
    n * ravg (fun o => (X o).leak (Y o)) ≤ ravg (fun x => (push X x).leak (push Y x)) + δ

variable {S P : Ω → V.Sector} (lP : Legal P) (y : t.Key Ω)
variable {X Y : Ω → V.Sub}

/-- The output sector: pad columns get P sector;
bottom on source columns. -/
def pad (lP : Legal P) (y : t.Key Ω) : (t.Deck V).Sector where
  lo := Sub.pi fun i => if src (y i) then ⊥ else lo P (isnd (y i))
  hi := Sub.pi fun i => if src (y i) then ⊥ else hi P (isnd (y i))
  le := Sub.pi_mono (hA := by exact fun I => plot_fun fun J r x a => legal_auto V J) (hV := by exact fun I => plot_fun fun J r x a => plot_ite (Plot.app (legal_src J) (Plot.app (legal_ieval_const y J) a)) (legal_auto ⊥ J) (Plot.app
    (Plot.app (legal_hi J) (lP J)) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2)
    (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Coin) Ω) J) (Plot.app
    (legal_ieval_const y J) a))))) (by intro; split_ifs; exact le_rfl; exact Sector.le _)

theorem pad_le (lX : Legal X) (x : t.Hand Ω) :
    (pad lP y).lo ≤ joinDeal y X (lo P) x :=
  Sub.pi_mono (hA := by exact fun I => plot_fun fun J r x a => legal_auto V J) (hV := by exact fun I => plot_fun fun J r x_1 a => plot_ite (Plot.app (legal_src J) (Plot.app (legal_ieval_const y J) a)) (Plot.app (lX J) (Plot.app
                                                                                           (legal_ieval_const x J) a)) (Plot.app (Plot.app (legal_lo J) (lP J)) (Transfer.Prog.plot_read
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
    (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Coin) Ω) J) (Plot.app (legal_ieval_const y J) a))))) (by intro; split_ifs; exact bot_le; exact le_rfl)

theorem pad_sup (lX : Legal X) (x : t.Hand Ω) :
    joinDeal y X (lo P) x ⊔ (pad lP y).hi = joinDeal y X (hi P) x := by
  unfold joinDeal pad; dsimp
  rw [← Sub.pi_sup (hA := by exact fun I => plot_fun fun J r x a => legal_auto V J) (hU := by exact fun I => plot_fun fun J r x_1 a => plot_ite (Plot.app (legal_src J) (Plot.app (legal_ieval_const y J) a)) (Plot.app (lX J) (Plot.app
                                                                                                (legal_ieval_const x J) a)) (Plot.app (Plot.app (legal_lo J) (lP J)) (Transfer.Prog.plot_read
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
    (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Coin) Ω) J) (Plot.app (legal_ieval_const y J) a)))))
    (hV := by exact fun I => plot_fun fun J r x a => plot_ite (Plot.app (legal_src J) (Plot.app (legal_ieval_const y J) a)) (legal_auto ⊥ J) (Plot.app (Plot.app (legal_hi J) (lP J)) (Transfer.Prog.plot_read
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
    (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Coin) Ω) J) (Plot.app (legal_ieval_const y J) a)))))]
  congr 1; funext i
  split_ifs
  · simp
  · exact sup_eq_right.mpr (Sector.le _)

theorem pad_dim (lX : Legal X) (x : t.Hand Ω) :
    (pad lP y).obj.dim =
      (joinDeal y X (hi P) x).dim - (joinDeal y X (lo P) x).dim := by
  rw [Sector.dim_obj]
  unfold joinDeal pad; dsimp
  refine Eq.mpr
           (id
             (congr
               (congrArg Eq
                 (congr
                   (congrArg HSub.hSub
                     (Sub.dim_pi (fun i => if src (ieval y i) then ⊥ else hi P (isnd (ieval y i)))
                       (id fun I => plot_fun fun J r x a => legal_auto V J)
                       (id fun I =>
                         plot_fun fun J r x a =>
                           plot_ite (Plot.app (legal_src J) (Plot.app (legal_ieval_const y J) a))
                             (legal_auto ⊥ J)
                             (Plot.app (Plot.app (legal_hi J) (lP J))
                               (Transfer.Prog.plot_read
                                 ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2)
                                 (fun ρ => ρ.2.2)
                                 (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type)
                                   (fun ρ => ρ.1.2 × ρ.2)
                                   (legal_auto
                                     (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
                                       (GermKit.U.standard Type)
                                       (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                         (GermKit.U.standard Type) Transfer.Prog.empty Coin)
                                       Ω)
                                     J)
                                   (Plot.app (legal_ieval_const y J) a)))))))
                   (Sub.dim_pi (fun i => if src (ieval y i) then ⊥ else lo P (isnd (ieval y i)))
                     (id fun I => plot_fun fun J r x a => legal_auto V J)
                     (id fun I =>
                       plot_fun fun J r x a =>
                         plot_ite (Plot.app (legal_src J) (Plot.app (legal_ieval_const y J) a))
                           (legal_auto ⊥ J)
                           (Plot.app (Plot.app (legal_lo J) (lP J))
                             (Transfer.Prog.plot_read
                               ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2)
                               (fun ρ => ρ.2.2)
                               (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type)
                                 (fun ρ => ρ.1.2 × ρ.2)
                                 (legal_auto
                                   (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
                                     (GermKit.U.standard Type)
                                     (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type)
                                       Transfer.Prog.empty Coin)
                                     Ω)
                                   J)
                                 (Plot.app (legal_ieval_const y J) a))))))))
               (congr
                 (congrArg HSub.hSub
                   (Sub.dim_pi (fun i => if src (ieval y i) then X (ieval x i) else hi P (isnd (ieval y i)))
                     (id fun I => plot_fun fun J r x a => legal_auto V J)
                     (id fun I =>
                       plot_fun fun J r x_1 a =>
                         plot_ite (Plot.app (legal_src J) (Plot.app (legal_ieval_const y J) a))
                           (Plot.app (lX J) (Plot.app (legal_ieval_const x J) a))
                           (Plot.app (Plot.app (legal_hi J) (lP J))
                             (Transfer.Prog.plot_read
                               ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2)
                               (fun ρ => ρ.2.2)
                               (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type)
                                 (fun ρ => ρ.1.2 × ρ.2)
                                 (legal_auto
                                   (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
                                     (GermKit.U.standard Type)
                                     (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type)
                                       Transfer.Prog.empty Coin)
                                     Ω)
                                   J)
                                 (Plot.app (legal_ieval_const y J) a)))))))
                 (Sub.dim_pi (fun i => if src (ieval y i) then X (ieval x i) else lo P (isnd (ieval y i)))
                   (id fun I => plot_fun fun J r x a => legal_auto V J)
                   (id fun I =>
                     plot_fun fun J r x_1 a =>
                       plot_ite (Plot.app (legal_src J) (Plot.app (legal_ieval_const y J) a))
                         (Plot.app (lX J) (Plot.app (legal_ieval_const x J) a))
                         (Plot.app (Plot.app (legal_lo J) (lP J))
                           (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2)
                             (fun ρ => ρ.1.2) (fun ρ => ρ.2.2)
                             (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type)
                               (fun ρ => ρ.1.2 × ρ.2)
                               (legal_auto
                                 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
                                   (GermKit.U.standard Type)
                                   (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type)
                                     Transfer.Prog.empty Coin)
                                   Ω)
                                 J)
                               (Plot.app (legal_ieval_const y J) a)))))))))
           (?_ :
             ((Scale.sum fun i => Sub.dim (if src (ieval y i) then ⊥ else hi P (isnd (ieval y i)))) -
                 Scale.sum fun i => Sub.dim (if src (ieval y i) then ⊥ else lo P (isnd (ieval y i)))) =
               (Scale.sum fun i =>
                   Sub.dim (if src (ieval y i) then X (ieval x i) else hi P (isnd (ieval y i)))) -
                 Scale.sum fun i =>
                   Sub.dim (if src (ieval y i) then X (ieval x i) else lo P (isnd (ieval y i))))
  (suffices q0 : ∀ (i : NSA.Obj.El (Tilt.Col t)), Sub.dim (if src (ieval y i) then ⊥ else hi P (isnd (ieval y i))) - Sub.dim (if src (ieval y i) then ⊥ else lo P (isnd (ieval y i))) = Sub.dim (if src (ieval y i) then X (ieval x i) else hi P
     (isnd (ieval y i))) - Sub.dim (if src (ieval y i) then X (ieval x i) else lo P (isnd (ieval y i))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 : (Space.{1}) := internalSpace Dyn
      have q10 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
      let q11 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Coin) Ω
      have q15 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El (Tilt.Col t)) (q3 : Plot q2) => have q5 := (Plot.app (@Sub.legal_dim G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :); have q6 := (Plot.app
        (@legal_ieval_const (Tilt.Col t) (Half Ω) y q1) q3 :); have q7 := (@legal_auto _ _ _ (@Sub.instAllLegal G κ C V) ⊥ q1 :); have q9 := (fun (q8 : NSA.Obj.El q1.obj) => @isnd._proof_1 Coin Ω (ieval y (q2 q8)) :);
        have q12 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2 × ρ.2) (@legal_auto _ _ _ q10 q11 q1) q6 :); have q13 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_hi G κ C V Ω q1) (lP q1)) (fun i => isnd (ieval y (q2 i)))
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q9 q12) :); (Plot.app q5 (plot_ite (Plot.app (@legal_src Ω q1) q6) q7 q13) :)
      let q16 := Space.witness q4
      have q17 := @legal_fun (NSA.Obj.El (Tilt.Col t)) (fun x => Scale.R G) q4 q16 (instLawElInternalSpaceDyn (Tilt.Col t)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Sub.dim (if src (ieval y i) then ⊥ else hi P (isnd
        (ieval y i)))) q15
      have q18 := @Tilt.instSmallCol G t
      have q19 := @Scale.small_hFinite _ _ q18
      let q20 := HMeasure.count (HFinset.univ (Tilt.Col t))
      have q21 := @testable_sub _ (HFinset.pred (HFinset.univ (Tilt.Col t))) (@Scale.Small.testable _ _ q18)
      have q22 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q21
      have q23 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ q18)
      have q24 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Tilt.Col t)) Scale.sum (instSummatorRElReval q20) (fun i => Sub.dim (if src (ieval y i) then ⊥ else hi P (isnd (ieval y i)))) q17
      have q37 := fun (q25 : Probe) (q26 : NSA.Obj.El q25.obj → NSA.Obj.El (Tilt.Col t)) (q27 : Plot q26) => have q28 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q25 :); have q29 := (Plot.app (@legal_ieval_const (Tilt.Col t)
        (Half Ω) y q25) q27 :); have q30 := (@legal_auto _ _ _ (@Sub.instAllLegal G κ C V) ⊥ q25 :); have q32 := (fun (q31 : NSA.Obj.El q25.obj) => @isnd._proof_1 Coin Ω (ieval y (q26 q31)) :); have q33 := (Transfer.Prog.plot_push _
        (fun ρ => ρ.1.2 × ρ.2) (@legal_auto _ _ _ q10 q11 q25) q29 :); have q34 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_lo G κ C V Ω q25) (lP q25)) (fun i => isnd (ieval y (q26 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q32 q33) :);
        have q35 := (plot_ite (Plot.app (@legal_src Ω q25) q29) q30 q34 :); (Plot.app (Plot.app (@Sub.legal_dim G κ C q25) q28) q35 :)
      have q38 := @legal_fun (NSA.Obj.El (Tilt.Col t)) (fun x => Scale.R G) q4 q16 (instLawElInternalSpaceDyn (Tilt.Col t)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Sub.dim (if src (ieval y i) then ⊥ else lo P (isnd
        (ieval y i)))) q37
      have q39 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Tilt.Col t)) Scale.sum (instSummatorRElReval q20) (fun i => Sub.dim (if src (ieval y i) then ⊥ else lo P (isnd (ieval y i)))) q38
      have q52 := fun (q40 : Probe) (q41 : NSA.Obj.El q40.obj → NSA.Obj.El (Tilt.Col t)) (q42 : Plot q41) => have q43 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q40 :); have q44 := (Plot.app (@legal_ieval_const (Tilt.Col t)
        (Half Ω) y q40) q42 :); have q45 := (Plot.app (@legal_ieval_const (Tilt.Col t) Ω x q40) q42 :); have q47 := (fun (q46 : NSA.Obj.El q40.obj) => @isnd._proof_1 Coin Ω (ieval y (q41 q46)) :); have q48 := (Transfer.Prog.plot_push _
        (fun ρ => ρ.1.2 × ρ.2) (@legal_auto _ _ _ q10 q11 q40) q44 :); have q49 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_hi G κ C V Ω q40) (lP q40)) (fun i => isnd (ieval y (q41 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q47 q48) :);
        have q50 := (plot_ite (Plot.app (@legal_src Ω q40) q44) (Plot.app (lX q40) q45) q49 :); (Plot.app (Plot.app (@Sub.legal_dim G κ C q40) q43) q50 :)
      have q53 := @legal_fun (NSA.Obj.El (Tilt.Col t)) (fun x => Scale.R G) q4 q16 (instLawElInternalSpaceDyn (Tilt.Col t)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Sub.dim (if src (ieval y i) then X
        (ieval x i) else hi P (isnd (ieval y i)))) q52
      have q54 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Tilt.Col t)) Scale.sum (instSummatorRElReval q20) (fun i => Sub.dim (if src (ieval y i) then X (ieval x i) else hi P (isnd (ieval y i)))) q53
      have q67 := fun (q55 : Probe) (q56 : NSA.Obj.El q55.obj → NSA.Obj.El (Tilt.Col t)) (q57 : Plot q56) => have q58 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q55 :); have q59 := (Plot.app (@legal_ieval_const (Tilt.Col t)
        (Half Ω) y q55) q57 :); have q60 := (Plot.app (@legal_ieval_const (Tilt.Col t) Ω x q55) q57 :); have q62 := (fun (q61 : NSA.Obj.El q55.obj) => @isnd._proof_1 Coin Ω (ieval y (q56 q61)) :); have q63 := (Transfer.Prog.plot_push _
        (fun ρ => ρ.1.2 × ρ.2) (@legal_auto _ _ _ q10 q11 q55) q59 :); have q64 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_lo G κ C V Ω q55) (lP q55)) (fun i => isnd (ieval y (q56 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q62 q63) :);
        have q65 := (plot_ite (Plot.app (@legal_src Ω q55) q59) (Plot.app (lX q55) q60) q64 :); (Plot.app (Plot.app (@Sub.legal_dim G κ C q55) q58) q65 :)
      have q68 := @legal_fun (NSA.Obj.El (Tilt.Col t)) (fun x => Scale.R G) q4 q16 (instLawElInternalSpaceDyn (Tilt.Col t)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Sub.dim (if src (ieval y i) then X
        (ieval x i) else lo P (isnd (ieval y i)))) q67
      have q69 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Tilt.Col t)) Scale.sum (instSummatorRElReval q20) (fun i => Sub.dim (if src (ieval y i) then X (ieval x i) else lo P (isnd (ieval y i)))) q68
      have q70 := @instSupportCount (Tilt.Col t) (HFinset.univ (Tilt.Col t))
      have q71 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q22 q23 _ q70
      have q72 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq Scale.sum false) _ _ _ _ (Sums.sub _ q24 q39) (Sums.sub _ q54 q69) True.intro q0)); intro; split_ifs
  · simp
  · rfl

include lP

theorem join_mono (lY : Legal Y) (h : ∀ o, X o ≤ Y o) (x : t.Hand Ω) :
    joinDeal y X (lo P) x ≤ joinDeal y Y (lo P) x :=
  Sub.pi_mono (hA := by exact fun I => plot_fun fun J r x a => legal_auto V J) (hV := by exact fun I => plot_fun fun J r x_1 a => plot_ite (Plot.app (legal_src J) (Plot.app (legal_ieval_const y J) a)) (Plot.app (lY J) (Plot.app
                                                                                           (legal_ieval_const x J) a)) (Plot.app (Plot.app (legal_lo J) (lP J)) (Transfer.Prog.plot_read
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
    (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Coin) Ω) J) (Plot.app (legal_ieval_const y J) a))))) (by intro; split_ifs; exact h _; exact le_rfl)

variable [HFinite Ω] [Testable Ω] [Nonempty Ω] [Testable (t.Hand Ω)]

theorem join_leak (lX : Legal X) (lY : Legal Y) :
    ravg (fun x => (joinDeal y X (lo P) x).leak (joinDeal y Y (lo P) x)) =
      copies y * ravg (fun o => (X o).leak (Y o)) := by
  unfold joinDeal copies
  refine Eq.mpr
           (id
             (congrFun'
               (congrArg Eq
                 (ravg.congr_simp
                   (fun x =>
                     Sub.leak
                       (Sub.pi fun i => if src (ieval y i) then X (ieval x i) else lo P (isnd (ieval y i)))
                       (Sub.pi fun i => if src (ieval y i) then Y (ieval x i) else lo P (isnd (ieval y i))))
                   (fun x =>
                     Scale.sum fun i =>
                       Sub.leak (if src (ieval y i) then X (ieval x i) else lo P (isnd (ieval y i)))
                         (if src (ieval y i) then Y (ieval x i) else lo P (isnd (ieval y i))))
                   (funext fun x =>
                     Sub.leak_pi
                       (fun i => if src (ieval y i) then X (ieval x i) else lo P (isnd (ieval y i)))
                       (fun i => if src (ieval y i) then Y (ieval x i) else lo P (isnd (ieval y i)))
                       (id fun I => plot_fun fun J r x a => legal_auto V J)
                       (id fun I =>
                         plot_fun fun J r x_1 a =>
                           plot_ite (Plot.app (legal_src J) (Plot.app (legal_ieval_const y J) a))
                             (Plot.app (lX J) (Plot.app (legal_ieval_const x J) a))
                             (Plot.app (Plot.app (legal_lo J) (lP J))
                               (Transfer.Prog.plot_read
                                 ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2)
                                 (fun ρ => ρ.2.2)
                                 (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type)
                                   (fun ρ => ρ.1.2 × ρ.2)
                                   (legal_auto
                                     (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
                                       (GermKit.U.standard Type)
                                       (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                         (GermKit.U.standard Type) Transfer.Prog.empty Coin)
                                       Ω)
                                     J)
                                   (Plot.app (legal_ieval_const y J) a)))))
                       (id fun I =>
                         plot_fun fun J r x_1 a =>
                           plot_ite (Plot.app (legal_src J) (Plot.app (legal_ieval_const y J) a))
                             (Plot.app (lY J) (Plot.app (legal_ieval_const x J) a))
                             (Plot.app (Plot.app (legal_lo J) (lP J))
                               (Transfer.Prog.plot_read
                                 ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2)
                                 (fun ρ => ρ.2.2)
                                 (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type)
                                   (fun ρ => ρ.1.2 × ρ.2)
                                   (legal_auto
                                     (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
                                       (GermKit.U.standard Type)
                                       (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                         (GermKit.U.standard Type) Transfer.Prog.empty Coin)
                                       Ω)
                                     J)
                                   (Plot.app (legal_ieval_const y J) a))))))))
               ((Scale.sum fun i => if src (ieval y i) then 1 else 0) * ravg fun o => Sub.leak (X o) (Y o))))
           (?_ :
             (ravg fun x =>
                 Scale.sum fun i =>
                   Sub.leak (if src (ieval y i) then X (ieval x i) else lo P (isnd (ieval y i)))
                     (if src (ieval y i) then Y (ieval x i) else lo P (isnd (ieval y i)))) =
               (Scale.sum fun i => if src (ieval y i) then 1 else 0) * ravg fun o => Sub.leak (X o) (Y o))
  (suffices q0 : ∀ (i : NSA.Obj.El (Tilt.Col t)), (ravg fun i_1 => Sub.leak (if src (ieval y i) then X (ieval i_1 i) else lo P (isnd (ieval y i))) (if src (ieval y i) then Y (ieval i_1 i) else lo P (isnd (ieval y i)))) = (if src
     (ieval y i) then 1 else 0) * ravg fun o => Sub.leak (X o) (Y o) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 _ qi2 qi3
      let q2 := Tilt.Hand t Ω
      let q6 : (Space.{1}) := internalSpace Dyn
      have q12 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
      let q13 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Coin) Ω
      let q19 := Space.witness q6
      have q21 := @Tilt.instSmallCol G t
      have q22 := @Scale.small_hFinite _ _ q21
      let q23 := HMeasure.count (HFinset.univ (Tilt.Col t))
      have q24 := @testable_sub _ (HFinset.pred (HFinset.univ (Tilt.Col t))) (@Scale.Small.testable _ _ q21)
      have q25 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q24
      have q26 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ q21)
      have q28 := fun (q1 : NSA.Obj.El q2) => have q18 := (fun (q3 : Probe) (q4 : NSA.Obj.El q3.obj → NSA.Obj.El (Tilt.Col t)) (q5 : Plot q4) => have q7 := (Plot.app (@Sub.legal_leak G κ C q3) (@legal_auto _ _ _
        (@Obj.instAllLegal G κ C) V q3) :); have q8 := (Plot.app (@legal_ieval_const (Tilt.Col t) (Half Ω) y q3) q5 :); have q9 := (Plot.app (@legal_ieval_const (Tilt.Col t) Ω q1 q3) q5 :); have q11 := (fun (q10 : NSA.Obj.El q3.obj) =>
        @isnd._proof_1 Coin Ω (ieval y (q4 q10)) :); have q14 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2 × ρ.2) (@legal_auto _ _ _ q12 q13 q3) q8 :); have q15 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_lo G κ C V Ω q3) (lP q3))
        (fun i => isnd (ieval y (q4 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q11 q14) :); have q16 := (plot_ite (Plot.app (@legal_src Ω q3) q8) (Plot.app (lX q3) q9) q15 :); have q17 := (plot_ite (Plot.app (@legal_src Ω q3) q8) (Plot.app
        (lY q3) q9) q15 :); (Plot.app (Plot.app q7 q16) q17 :) :); have q20 := (@legal_fun (NSA.Obj.El (Tilt.Col t)) (fun x => Scale.R G) q6 q19 (instLawElInternalSpaceDyn (Tilt.Col t)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G)
        (fun i => Sub.leak (if src (ieval y i) then X (ieval q1 i) else lo P (isnd (ieval y i))) (if src (ieval y i) then Y (ieval q1 i) else lo P (isnd (ieval y i)))) q18 :);
        (@Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Tilt.Col t)) Scale.sum (instSummatorRElReval q23) (fun i => Sub.leak (if src (ieval y i) then X (ieval q1 i) else lo P (isnd (ieval y i))) (if src (ieval y i) then Y
           (ieval q1 i) else lo P (isnd (ieval y i)))) q20 :)
      have q52 := fun (q29 : Probe) (q30 : NSA.Obj.El q29.obj → NSA.Obj.El q2) (q31 : Plot q30) => have q50 := (fun (q32 : Probe) (q33 : NSA.Obj.El (Arr q32.obj q29.obj)) (q34 : NSA.Obj.El q32.obj → NSA.Obj.El (Tilt.Col t))
        (q35 : Plot q34) => have q36 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q32 :); have q37 := (Plot.app (@legal_ieval_const (Tilt.Col t) (Half Ω) y q32) q35 :); have q38 := (@legal_auto _ _ _ (NSA.instAllLegalEl
        (GermKit.U.standard Type)) (Tilt.Col t) q32 :); have q39 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Ω q32 :); have q40 := (Plot.app (Plot.app (@legal_ieval.{0, 0} q32) q38) q39 :); have q41 := (Plot.app
        (@legal_ieval_const q32.obj q29.obj q33 q32) (plot_id q32) :); have q42 := (Plot.app q40 (Plot.app (Plot.asLegal q31 q32) q41) :); have q44 := (fun (q43 : NSA.Obj.El q32.obj) => @isnd._proof_1 Coin Ω (ieval y (q34 q43)) :);
        have q45 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2 × ρ.2) (@legal_auto _ _ _ q12 q13 q32) q37 :); have q46 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_lo G κ C V Ω q32) (lP q32)) (fun i => isnd (ieval y (q34 i)))
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q44 q45) :); have q47 := (plot_ite (Plot.app (@legal_src Ω q32) q37) (Plot.app (lX q32) (Plot.app q42 q35)) q46 :); have q48 := (Plot.app (Plot.app (@Sub.legal_leak G κ C q32) q36) q47 :);
        have q49 := (plot_ite (Plot.app (@legal_src Ω q32) q37) (Plot.app (lY q32) (Plot.app q42 q35)) q46 :); (Plot.app q48 q49 :) :);
        (@plot_fun q29 (fun i => NSA.Obj.El (Tilt.Col t)) (fun i x => Scale.R G) q6 q19 (fun i => instLawElInternalSpaceDyn (Tilt.Col t)) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => Sub.leak (if src
           (ieval y i_1) then X (ieval (q30 i) i_1) else lo P (isnd (ieval y i_1))) (if src (ieval y i_1) then Y (ieval (q30 i) i_1) else lo P (isnd (ieval y i_1)))) q50 :)
      have q53 := @legal_fun (NSA.Obj.El q2) (fun x => NSA.Obj.El (Tilt.Col t) → Scale.R G) q6 (Space.hom q6 q19) (instLawElInternalSpaceDyn q2) (fun x => instLawForallHom) (fun i i_1 => Sub.leak (if src (ieval y i_1) then X
        (ieval i i_1) else lo P (isnd (ieval y i_1))) (if src (ieval y i_1) then Y (ieval i i_1) else lo P (isnd (ieval y i_1)))) q52
      have q54 := @instHFiniteArr _ _ (instHFiniteHFin (2 * Tilt.m t)) qi1
      have q55 := @instNonemptyElArr (Tilt.Col t) _ qi2
      have q56 := @HMeasure.slim_of_testable _ (HDist.measure (HDist.unif q2)) qi3
      have q57 := @instModMassMeasure q2 G (HDist.unif q2)
      have q58 := @Sums.exchange _ _ _ _ _ _ ravg (instExchangeRElRevalOfSlimSupport q23 (HDist.measure (HDist.unif q2))) _ _ q28 q53
      have q64 := fun (q59 : Probe) (q60 : NSA.Obj.El q59.obj → NSA.Obj.El (Tilt.Col t)) (q61 : Plot q60) => have q62 := (Plot.app (@legal_ieval_const (Tilt.Col t) (Half Ω) y q59) q61 :);
        (plot_ite (Plot.app (@legal_src Ω q59) q62) (@legal_auto _ _ _ (Scale.instAllLegalR G) 1 q59) (@legal_auto _ _ _ (Scale.instAllLegalR G) 0 q59) :)
      have q65 := @legal_fun (NSA.Obj.El (Tilt.Col t)) (fun x => Scale.R G) q6 q19 (instLawElInternalSpaceDyn (Tilt.Col t)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => if src (ieval y i) then 1 else 0) q64
      have q66 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Tilt.Col t)) Scale.sum (instSummatorRElReval q23) (fun i => if src (ieval y i) then 1 else 0) q65
      have q67 := Sums.mul_right _ (ravg fun o => Sub.leak (X o) (Y o)) q66
      have q68 := @instSupportCount (Tilt.Col t) (HFinset.univ (Tilt.Col t))
      have q69 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q25 q26 _ q68
      have q70 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq Scale.sum false) _ _ _ _ q58 q67 True.intro q0))
  intro i
  by_cases h : src (y i)
  · simpa [h] using ravg_coord i (fun o => (X o).leak (Y o)) (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Sub.legal_leak J) (legal_auto V J)) (Plot.app (lX J) a)) (Plot.app (lY J) a))
  · simp [h]

theorem encode (lS : Legal S) (A : t.Mat) (many : t.M ≤ copies y)
    (δ) (h : ravg (damage S P A y) ≤ δ) :
    Nonempty (Codec t S δ) := by
  let f := fold V A
  let s := pad lP y
  have ll : Legal (lo S) := by exact fun I => Plot.app (legal_lo I) (lS I)
  have lh : Legal (hi S) := by exact fun I => Plot.app (legal_hi I) (lS I)
  refine ⟨⟨s, fun X x => send f s (joinDeal y X (lo P) x), by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_send J_1) (legal_auto (Tilt.Deck t V) J_1))
                                                                (legal_auto (Tilt.Goal t V) J_1)) (legal_auto f J_1)) (legal_auto s J_1)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_join J_1) (legal_auto y J_1)) (Plot.app
                                                                (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (Plot.app (legal_lo J_1) (lP J_1))) a_1), ?_, ?_,
    copies y, many, copies_bound y, ?_, ?_, ?_⟩⟩
  · intro X Y lX lY g x; exact send_mono _ _ (join_mono lP y lY g x)
  · intro X g x z e; simp [joinDeal,e]
  · apply le_trans _ h
    have e (o) : (S o).obj.dim = (hi S o).leak (lo S o) := by
      rw [Sub.leak,inf_eq_right.mpr (S o).le,Sector.dim_obj]
    simp_rw [e]
    rw [← join_leak lP y lh ll]
    have g (x) : |s.obj.dim - (joinDeal y (hi S) (lo P) x).leak (joinDeal y (lo S) (lo P) x)|
        ≤ damage S P A y x := by
      have l := join_mono lP y (X := lo S) lh (fun o => (S o).le) x
      unfold s damage
      rw [pad_dim lP y ll x, Sub.leak, inf_eq_right.mpr l]
      (set_option backward.isDefEq.respectTransparency false in
       let q2 := joinDeal y (lo S) (hi P) x
       let q3 := Sub.dim (joinDeal y (lo S) (lo P) x)
       let q4 := joinDeal y (hi S) (lo P) x
       let q5 := Sub.dim q4
       let q6 := q5 - q3
       let q7 := Sub.dim q2 - q3 - q6
       let q8 := |q7|
       let q9 := cost (fold V A) q4
       let q10 := cost (fold V A) q2
       let q11 := q9 + q10
       have q12 := @Scale.instIsStrictOrderedRingR G
       let q13 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q12 }
       let q14 := Tropic.Op.sub q13 q8 q11
       let q15 := Tropic.Step.zero q13
       let q16 : (Tropic.Basis q13) := { base := 49, env := Tropic.fork q13 13 (Tropic.fork q13 6 (Tropic.fork q13 2 (Tropic.fork q13 0 (fun h => Sub.dim q2 - q3) (Tropic.fork q13 1 (fun h => q3) fun h => Sub.dim q2)) (Tropic.fork q13 4
                                           (Tropic.fork q13 3 (fun h => q6) fun h => q5) (Tropic.fork q13 5 (fun h => q7) fun h => Tropic.Op.sub q13 q8 q7))) (Tropic.fork q13 9 (Tropic.fork q13 7 (fun h => q8) (Tropic.fork q13 8 (fun h =>
                                           q9) fun h => q10)) (Tropic.fork q13 11 (Tropic.fork q13 10 (fun h => q11) fun h => q14) (Tropic.fork q13 12 (fun h => Sub.dim q2 - dim (Tilt.Goal t V)) fun h => dim (Tilt.Goal t V)))))
                                           (Tropic.fork q13 20 (Tropic.fork q13 16 (Tropic.fork q13 14 (fun h => Tropic.Op.sub q13 |Sub.dim q2 - dim (Tilt.Goal t V)| (Sub.dim q2 - dim (Tilt.Goal t V))) (Tropic.fork q13 15 (fun h =>
         |Sub.dim q2 - dim (Tilt.Goal t V)|) fun h => Tropic.Op.sub q13 |Sub.dim q2 - dim (Tilt.Goal t V)| q10)) (Tropic.fork q13 18 (Tropic.fork q13 17 (fun h => q5 - dim (Tilt.Goal t V)) fun h => Tropic.Op.neg q13 (q5 - dim
         (Tilt.Goal t V))) (Tropic.fork q13 19 (fun h => q15) fun h => Tropic.Op.sub q13 |q5 - dim (Tilt.Goal t V)| (Tropic.Op.neg q13 (q5 - dim (Tilt.Goal t V)))))) (Tropic.fork q13 23 (Tropic.fork q13 21 (fun h => |q5 - dim
         (Tilt.Goal t V)|) (Tropic.fork q13 22 (fun h => Tropic.Op.sub q13 |q5 - dim (Tilt.Goal t V)| q9) fun h => Tropic.Op.neg q13 q7)) (Tropic.fork q13 25 (Tropic.fork q13 24 (fun h => Tropic.Op.sub q13 q8 (Tropic.Op.neg q13 q7))
         fun h => Tropic.Op.neg q13 (Sub.dim q2 - dim (Tilt.Goal t V))) (Tropic.fork q13 26 (fun h => Tropic.Op.sub q13 |Sub.dim q2 - dim (Tilt.Goal t V)| (Tropic.Op.neg q13 (Sub.dim q2 - dim (Tilt.Goal t V)))) fun h =>
         Tropic.Op.sub q13 |q5 - dim (Tilt.Goal t V)| (q5 - dim (Tilt.Goal t V)))))) }
       have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q13 q16 3 q6 49 rfl rfl) _ _ (Tropic.spot_intro q13 q16 1 q3 49 rfl rfl) _ _ (Tropic.spot_intro q13 q16 4 q5 49 rfl rfl) (Tropic.Op.subRow q13 q5 q3)
       have q18 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q13 q16 q7 _ (@Tropic.spot_intro q13 q16 5 q7 49 rfl rfl) q6 _ (Tropic.spot_intro q13 q16 3 q6 49 rfl rfl) _ _ (@Tropic.spot_intro q13 q16 0 _ 49 rfl rfl)
         (@Tropic.Op.subRow q13 _ q6))
       have q19 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q13 q16 _ _ (@Tropic.spot_intro q13 q16 0 _ 49 rfl rfl) q3 _ (Tropic.spot_intro q13 q16 1 q3 49 rfl rfl) _ _ (@Tropic.spot_intro q13 q16 2 _ 49 rfl rfl)
         (@Tropic.Op.subRow q13 _ q3))
       have q20 := Tropic.Lin.rzPlus _ _ _ q19 _ (Tropic.Lin.rzPlus _ _ _ q17 _ q18)
       have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q13 q16 _ (@Tropic.Lin.radd q13 q16 q9 _ (@Tropic.spot_intro q13 q16 8 q9 49 rfl rfl) q10 _ (@Tropic.spot_intro q13 q16 9 q10 49 rfl rfl) q11 _
         (@Tropic.spot_intro q13 q16 10 q11 49 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q13 q16 _ (@Tropic.Lin.radd q13 q16 q14 _ (@Tropic.spot_intro q13 q16 11 q14 49 rfl rfl) q11 _ (@Tropic.spot_intro q13 q16 10 q11 49 rfl rfl) q8 _
         (@Tropic.spot_intro q13 q16 7 q8 49 rfl rfl) (@Tropic.Op.subRow q13 q8 q11)))
       have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q13 q16 _ _ (@Tropic.spot_intro q13 q16 6 _ 49 rfl rfl) q7 _ (@Tropic.spot_intro q13 q16 5 q7 49 rfl rfl) q8 _ (@Tropic.spot_intro q13 q16 7 q8 49 rfl rfl)
         (@Tropic.Op.subRow q13 q8 q7)) _ q21
       have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q13 q16 _ (@Tropic.Lin.radd q13 q16 _ _ (@Tropic.spot_intro q13 q16 14 _ 49 rfl rfl) _ _ (@Tropic.spot_intro q13 q16 12 _ 49 rfl rfl) _ _
         (@Tropic.spot_intro q13 q16 15 _ 49 rfl rfl) (@Tropic.Op.subRow q13 _ _))) _ (@Tropic.Lin.radd q13 q16 _ _ (@Tropic.spot_intro q13 q16 16 _ 49 rfl rfl) q10 _ (@Tropic.spot_intro q13 q16 9 q10 49 rfl rfl) _ _
         (@Tropic.spot_intro q13 q16 15 _ 49 rfl rfl) (@Tropic.Op.subRow q13 _ q10))
       have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q13 q16 _ _ (@Tropic.spot_intro q13 q16 12 _ 49 rfl rfl) _ _ (@Tropic.spot_intro q13 q16 13 _ 49 rfl rfl) _ _ (@Tropic.spot_intro q13 q16 2 _ 49 rfl rfl)
         (@Tropic.Op.subRow q13 _ _)) _ q23
       have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q13 q16 _ (@Tropic.Lin.radd q13 q16 _ _ (@Tropic.spot_intro q13 q16 17 _ 49 rfl rfl) _ _ (@Tropic.spot_intro q13 q16 13 _ 49 rfl rfl) q5 _
         (Tropic.spot_intro q13 q16 4 q5 49 rfl rfl) (@Tropic.Op.subRow q13 q5 _))) _ (@Tropic.Lin.radd q13 q16 _ _ (@Tropic.spot_intro q13 q16 18 _ 49 rfl rfl) _ _ (@Tropic.spot_intro q13 q16 17 _ 49 rfl rfl) q15 _
         (@Tropic.spot_intro q13 q16 19 q15 49 rfl rfl) (@Tropic.Op.negRow q13 _))
       have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q13 q16 _ (@Tropic.Lin.radd q13 q16 _ _ (@Tropic.spot_intro q13 q16 20 _ 49 rfl rfl) _ _ (@Tropic.spot_intro q13 q16 18 _ 49 rfl rfl) _ _
         (@Tropic.spot_intro q13 q16 21 _ 49 rfl rfl) (@Tropic.Op.subRow q13 _ _))) _ (@Tropic.Lin.radd q13 q16 _ _ (@Tropic.spot_intro q13 q16 22 _ 49 rfl rfl) q9 _ (@Tropic.spot_intro q13 q16 8 q9 49 rfl rfl) _ _
         (@Tropic.spot_intro q13 q16 21 _ 49 rfl rfl) (@Tropic.Op.subRow q13 _ q9))
       have q27 := Tropic.Lin.rzPlus _ _ _ q24 _ (Tropic.Lin.rzPlus _ _ _ q25 _ q26)
       have q28 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q20 _ q22) _ q27
       have q29 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) q15)
       have q30 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q13 q16 19 q15 49 rfl rfl) q29
       have q33 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q13 q16 _ _ (@Tropic.spot_intro q13 q16 0 _ 49 rfl rfl) q3 _ (Tropic.spot_intro q13 q16 1 q3 49 rfl rfl) _ _ (@Tropic.spot_intro q13 q16 2 _ 49 rfl rfl)
         (@Tropic.Op.subRow q13 _ q3)) _ (@Tropic.Lin.rzPlus q13 q16 _ (@Tropic.Lin.rzNeg q13 q16 _ q17) _ (@Tropic.Lin.radd q13 q16 q7 _ (@Tropic.spot_intro q13 q16 5 q7 49 rfl rfl) q6 _ (Tropic.spot_intro q13 q16 3 q6 49 rfl rfl) _ _
         (@Tropic.spot_intro q13 q16 0 _ 49 rfl rfl) (@Tropic.Op.subRow q13 _ q6)))
       have q34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q13 q16 _ (@Tropic.Lin.radd q13 q16 _ _ (@Tropic.spot_intro q13 q16 23 _ 49 rfl rfl) q7 _ (@Tropic.spot_intro q13 q16 5 q7 49 rfl rfl) q15 _
         (Tropic.spot_intro q13 q16 19 q15 49 rfl rfl) (@Tropic.Op.negRow q13 q7))) _ (@Tropic.Lin.radd q13 q16 _ _ (@Tropic.spot_intro q13 q16 24 _ 49 rfl rfl) _ _ (@Tropic.spot_intro q13 q16 23 _ 49 rfl rfl) q8 _
         (@Tropic.spot_intro q13 q16 7 q8 49 rfl rfl) (@Tropic.Op.subRow q13 q8 _))
       have q35 := Tropic.Lin.rzPlus _ _ _ q33 _ (Tropic.Lin.rzPlus _ _ _ q34 _ q21)
       have q36 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q13 q16 _ _ (@Tropic.spot_intro q13 q16 25 _ 49 rfl rfl) _ _ (@Tropic.spot_intro q13 q16 12 _ 49 rfl rfl) q15 _ (Tropic.spot_intro q13 q16 19 q15 49 rfl rfl)
         (@Tropic.Op.negRow q13 _)) _ (@Tropic.Lin.rzNeg q13 q16 _ (@Tropic.Lin.radd q13 q16 _ _ (@Tropic.spot_intro q13 q16 26 _ 49 rfl rfl) _ _ (@Tropic.spot_intro q13 q16 25 _ 49 rfl rfl) _ _ (@Tropic.spot_intro q13 q16 15 _ 49 rfl rfl)
         (@Tropic.Op.subRow q13 _ _)))
       have q37 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q13 q16 _ (@Tropic.Lin.radd q13 q16 _ _ (@Tropic.spot_intro q13 q16 12 _ 49 rfl rfl) _ _ (@Tropic.spot_intro q13 q16 13 _ 49 rfl rfl) _ _
         (@Tropic.spot_intro q13 q16 2 _ 49 rfl rfl) (@Tropic.Op.subRow q13 _ _))) _ q36
       have q38 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q13 q16 _ (@Tropic.Lin.radd q13 q16 _ _ (@Tropic.spot_intro q13 q16 27 _ 49 rfl rfl) _ _ (@Tropic.spot_intro q13 q16 17 _ 49 rfl rfl) _ _
         (@Tropic.spot_intro q13 q16 21 _ 49 rfl rfl) (@Tropic.Op.subRow q13 _ _))) _ (@Tropic.Lin.radd q13 q16 _ _ (@Tropic.spot_intro q13 q16 22 _ 49 rfl rfl) q9 _ (@Tropic.spot_intro q13 q16 8 q9 49 rfl rfl) _ _
         (@Tropic.spot_intro q13 q16 21 _ 49 rfl rfl) (@Tropic.Op.subRow q13 _ q9))
       have q39 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q13 q16 _ (@Tropic.Lin.radd q13 q16 _ _ (@Tropic.spot_intro q13 q16 16 _ 49 rfl rfl) q10 _ (@Tropic.spot_intro q13 q16 9 q10 49 rfl rfl) _ _
         (@Tropic.spot_intro q13 q16 15 _ 49 rfl rfl) (@Tropic.Op.subRow q13 _ q10)) _ (@Tropic.Lin.radd q13 q16 _ _ (@Tropic.spot_intro q13 q16 17 _ 49 rfl rfl) _ _ (@Tropic.spot_intro q13 q16 13 _ 49 rfl rfl) q5 _
         (Tropic.spot_intro q13 q16 4 q5 49 rfl rfl) (@Tropic.Op.subRow q13 q5 _))) _ q38
       have q40 := Tropic.Lin.rzPlus _ _ _ q35 _ (Tropic.Lin.rzPlus _ _ _ q37 _ q39)
       have q42 := Tropic.Lin.ofGood _ _ true q14 false _ _ (@Tropic.spot_intro q13 q16 26 _ 49 rfl rfl) (@Tropic.Op.maxY q13 _ _)
       have q45 := @Iff.mp _ (Tropic.Good q13 true true (Tropic.Op.sub q13 |Sub.dim q2 - dim (Tilt.Goal t V)| q10)) (@Tropic.Op.leSub q13 _ q10) (@And.right _ _ (@And.right _ _ (@cost_bounds G κ C _ _ _ q2)))
       have q46 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro q13 q16 16 _ 49 rfl rfl) q45
       have q47 := @Iff.mp _ (Tropic.Good q13 true true (Tropic.Op.sub q13 |q5 - dim (Tilt.Goal t V)| q9)) (@Tropic.Op.leSub q13 _ q9) (@And.right _ _ (@And.right _ _ (@cost_bounds G κ C _ _ _ q4)))
       have q48 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro q13 q16 22 _ 49 rfl rfl) q47
       have q49 := Tropic.Lin.ofGood _ _ true q14 false _ _ (@Tropic.spot_intro q13 q16 27 _ 49 rfl rfl) (@Tropic.Op.maxX q13 _ _)
       have q50 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 49 27)) q49 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 22))) q48
       have q51 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 16))) q46 _ q50
       have q66 := Tropic.Lin.ofGood _ _ true q14 false _ _ (@Tropic.spot_intro q13 q16 14 _ 49 rfl rfl) (@Tropic.Op.maxX q13 _ _)
       have q67 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 49 14)) q66 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 16))) q46
       have q68 := Tropic.Lin.ofGood _ _ true q14 false _ _ (@Tropic.spot_intro q13 q16 20 _ 49 rfl rfl) (@Tropic.Op.maxY q13 _ _)
       have q69 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 49 20)) q68 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 22))) q48
       have q72 := fun (q1 : ¬q8 ≤ q11) => have q54 := (fun (q52 : Tropic.Good q13 true true q14) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q13 q8 q11) q52) :); have q56 := (fun (q32 : ¬Tropic.Cmp q13 (Tropic.Step.two q13) q14
         (Tropic.Op.sub q13 q8 (Tropic.Op.neg q13 q7))) => have q41 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q13 q16 24 _ 49 rfl rfl) q32 :); have q43 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 49 24))) q41 (Tropic.Pack.spot (Nat.pow 49 26)) q42 :); have q44 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q40) _ q43 :); (Tropic.Lin.finish q13 q16 true q14 true (Tropic.Pack.spot (Nat.pow 49 11))
         (Tropic.spot_intro q13 q16 11 q14 49 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 0)) (Tropic.Pack.spot
         (Nat.pow 49 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 3)) (Tropic.Pack.spot (Nat.pow 49 1))) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 49 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 5)) (Tropic.Pack.spot (Nat.pow 49 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 0)))))) (Tropic.Pack.plus
         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 23)) (Tropic.Pack.spot (Nat.pow 49 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 19))))) (Tropic.Pack.plus
         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 24)) (Tropic.Pack.spot (Nat.pow 49 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.spot (Nat.pow 49 8)) (Tropic.Pack.spot (Nat.pow 49 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 10))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 11)) (Tropic.Pack.spot
         (Nat.pow 49 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 7)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 12)) (Tropic.Pack.spot
         (Nat.pow 49 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 25)) (Tropic.Pack.spot (Nat.pow 49 12))) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 49 19)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 26)) (Tropic.Pack.spot (Nat.pow 49 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 15)))))))
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 16)) (Tropic.Pack.spot (Nat.pow 49 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 15)))) (Tropic.Pack.plus
         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 17)) (Tropic.Pack.spot (Nat.pow 49 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.spot (Nat.pow 49 27)) (Tropic.Pack.spot (Nat.pow 49 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 21))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 22)) (Tropic.Pack.spot
         (Nat.pow 49 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 21)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 24))) (Tropic.Pack.spot (Nat.pow 49 26)))) (Tropic.Pack.plus (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 49 16))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 27)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 22)))))) (Tropic.Lin.plus _ _ _ _ _ q44 _ q51) 0
         (@Tropic.checked q13 q16 _ 49 rfl rfl) q54 :) :); have q59 := (fun (q57 : Tropic.Good q13 false false q14) => have q58 := (@Iff.mpr _ (Tropic.Good q13 true true q14) (Tropic.Op.leSub q13 q8 q11)
         (Tropic.Step.of_zero _ _ true q57) :); (q1 q58 :) :); have q61 := (fun (q31 : ¬Tropic.Good q13 false false (Tropic.Op.sub q13 q8 q7)) => Tropic.Step.cmp_link _ _ _ _ (byContradiction q56) q59 (@Tropic.Op.maxComp q13 q7 _ q31) :);
         have q62 := (Tropic.Step.of_zero _ _ true (byContradiction q61) :); have q63 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro q13 q16 6 _ 49 rfl rfl) q62 :); have q64 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
         (Nat.pow 49 19)) q30 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 6))) q63 :); have q65 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q28) _ q64 :); have q70 := (Tropic.Lin.plus _ _ _ _ _ q65 _
         (Tropic.Lin.plus _ _ _ _ _ q67 _ q69) :); (Tropic.Lin.finish q13 q16 true q14 true (Tropic.Pack.spot (Nat.pow 49 11)) (@Tropic.spot_intro _ _ 11 _ 49 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 0)) (Tropic.Pack.spot (Nat.pow 49 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 49 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 3)) (Tropic.Pack.spot (Nat.pow 49 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 49 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 5)) (Tropic.Pack.spot (Nat.pow 49 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 49 0))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 6)) (Tropic.Pack.spot (Nat.pow 49 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 49 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 8)) (Tropic.Pack.spot (Nat.pow 49 9))) (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 49 10))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 11)) (Tropic.Pack.spot (Nat.pow 49 10))) (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 49 7)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 12)) (Tropic.Pack.spot (Nat.pow 49 13)))
                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 14)) (Tropic.Pack.spot
                                                      (Nat.pow 49 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 16)) (Tropic.Pack.spot (Nat.pow 49 9)))
                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 15)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 17))
                                                      (Tropic.Pack.spot (Nat.pow 49 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 18)) (Tropic.Pack.spot
                                                      (Nat.pow 49 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 19))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 20))
                                                      (Tropic.Pack.spot (Nat.pow 49 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 21))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 22)) (Tropic.Pack.spot
                                                      (Nat.pow 49 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 21)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 19)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 6)))))
                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 16)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 20))
                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 22)))))) q70 0 (@Tropic.checked q13 q16 _ 49 rfl rfl) q54 :)
       exact byContradiction q72)
    rw [abs_le]
    constructor
    · (suffices q0 : ∀ (i : NSA.Obj.El (Tilt.Hand t Ω)), -damage S P A y i ≤ dim (Sector.obj s) - Sub.leak (joinDeal y (hi S) (lo P) i) (joinDeal y (lo S) (lo P) i) from (by
          set_option backward.isDefEq.respectTransparency false in
          rename_i qi1 _ qi2 qi3
          let q3 := Tilt.Hand t Ω
          have q8 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => have q5 := (Plot.app (Plot.app (@legal_damage G κ C V t Ω q1) (lS q1)) (lP q1) :); have q6 := (@legal_auto _ _ _ (NSA.instAllLegalEl
            (Tilt.Mat t)) A q1 :); have q7 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Tilt.Key t Ω)) y q1 :); (Plot.app (Plot.app (Plot.app q5 q6) q7) q4 :)
          have q9 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => damage S P A y i) q8
          have q10 := @instHFiniteArr _ _ (instHFiniteHFin (2 * Tilt.m t)) qi1
          have q11 := @instNonemptyElArr (Tilt.Col t) _ qi2
          let q12 := HDist.measure (HDist.unif q3)
          have q13 := @HMeasure.slim_of_testable _ q12 qi3
          have q14 := @instModMassMeasure q3 G (HDist.unif q3)
          have q15 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q12) (fun i => damage S P A y i) q9
          have q16 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q13) (dim (Sector.obj s)) rfl
          have q27 := fun (q17 : Probe) (q18 : NSA.Obj.El q17.obj → NSA.Obj.El q3) (q19 : Plot q18) => have q20 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) (Tilt.Deck t V) q17 :); have q21 := (@legal_auto _ _ _ (NSA.instAllLegalEl
            (Tilt.Key t Ω)) y q17 :); have q22 := (Plot.app (Plot.app (@legal_join G κ C V t Ω q17) q21) (lh q17) :); have q23 := (Plot.app q22 (Plot.app (@legal_lo G κ C V Ω q17) (lP q17)) :); have q24 := (Plot.app (Plot.app
            (@Sub.legal_leak G κ C q17) q20) (Plot.app q23 q19) :); have q25 := (Plot.app (Plot.app (@legal_join G κ C V t Ω q17) q21) (ll q17) :); have q26 := (Plot.app q25 (Plot.app (@legal_lo G κ C V Ω q17) (lP q17)) :);
            (Plot.app q24 (Plot.app q26 q19) :)
          have q28 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Sub.leak (joinDeal y
            (hi S) (lo P) i) (joinDeal y (lo S) (lo P) i)) q27
          have q29 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q12) (fun i => Sub.leak (joinDeal y (hi S) (lo P) i) (joinDeal y (lo S) (lo P) i)) q28
          have q30 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q13 q14 _ (@instSupportSupp q3 q12)
          have q31 := @Scale.instIsStrictOrderedRingR G
          exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ (Sums.neg _ q15) (Sums.sub _ q16 q29) True.intro q0)); exact fun x => (abs_le.mp (g x)).1
    · (suffices q0 : ∀ (i : NSA.Obj.El (Tilt.Hand t Ω)), dim (Sector.obj s) - Sub.leak (joinDeal y (hi S) (lo P) i) (joinDeal y (lo S) (lo P) i) ≤ damage S P A y i from (by
          set_option backward.isDefEq.respectTransparency false in
          rename_i qi1 _ qi2 qi3
          let q1 := Tilt.Hand t Ω
          have q2 := @instHFiniteArr _ _ (instHFiniteHFin (2 * Tilt.m t)) qi1
          have q3 := @instNonemptyElArr (Tilt.Col t) _ qi2
          let q4 := HDist.measure (HDist.unif q1)
          have q5 := @instDisplayRElRexpectOfNat _ G _ (@HMeasure.slim_of_testable _ q4 qi3)
          have q6 := @Display.probability _ _ _ _ _ _ q5 (dim (Sector.obj s)) rfl
          have q17 := fun (q7 : Probe) (q8 : NSA.Obj.El q7.obj → NSA.Obj.El q1) (q9 : Plot q8) => have q10 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) (Tilt.Deck t V) q7 :); have q11 := (@legal_auto _ _ _ (NSA.instAllLegalEl
            (Tilt.Key t Ω)) y q7 :); have q12 := (Plot.app (Plot.app (@legal_join G κ C V t Ω q7) q11) (lh q7) :); have q13 := (Plot.app q12 (Plot.app (@legal_lo G κ C V Ω q7) (lP q7)) :); have q14 := (Plot.app (Plot.app
            (@Sub.legal_leak G κ C q7) q10) (Plot.app q13 q9) :); have q15 := (Plot.app (Plot.app (@legal_join G κ C V t Ω q7) q11) (ll q7) :); have q16 := (Plot.app q15 (Plot.app (@legal_lo G κ C V Ω q7) (lP q7)) :);
            (Plot.app q14 (Plot.app q16 q9) :)
          have q18 := @legal_fun (NSA.Obj.El q1) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q1) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Sub.leak (joinDeal y
            (hi S) (lo P) i) (joinDeal y (lo S) (lo P) i)) q17
          have q19 := @HMeasure.slim_of_testable _ q4 qi3
          have q20 := @instModMassMeasure q1 G (HDist.unif q1)
          have q21 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q1) ravg (instSummatorRElReval q4) (fun i => Sub.leak (joinDeal y (hi S) (lo P) i) (joinDeal y (lo S) (lo P) i)) q18
          have q29 := fun (q22 : Probe) (q23 : NSA.Obj.El q22.obj → NSA.Obj.El q1) (q24 : Plot q23) => have q25 := (Plot.app (@legal_damage G κ C V t Ω q22) (lS q22) :); have q26 := (@legal_auto _ _ _ (NSA.instAllLegalEl
            (Tilt.Mat t)) A q22 :); have q27 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Tilt.Key t Ω)) y q22 :); have q28 := (Plot.app (Plot.app (Plot.app q25 (lP q22)) q26) q27 :); (Plot.app q28 q24 :)
          have q30 := @legal_fun (NSA.Obj.El q1) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q1) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => damage S P A y i) q29
          have q31 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q1) ravg (instSummatorRElReval q4) (fun i => damage S P A y i) q30
          have q32 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q19 q20 _ (@instSupportSupp q1 q4)
          have q33 := @Scale.instIsStrictOrderedRingR G
          exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ (Sums.sub _ q6 q21) q31 True.intro q0)); exact fun x => (abs_le.mp (g x)).2
  · intro X Y lX lY
    rw [← join_leak lP y lX lY]
    (suffices q0 : ∀ (i : NSA.Obj.El (Tilt.Hand t Ω)), Sub.leak (send f s (joinDeal y X (lo P) i)) (send f s (joinDeal y Y (lo P) i)) ≤ Sub.leak (joinDeal y X (lo P) i) (joinDeal y Y (lo P) i) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 _ qi2 qi3
        let q3 := Tilt.Hand t Ω
        have q8 := @Hom.instAllLegal G κ C (Tilt.Deck t V) (Tilt.Goal t V)
        have q18 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => have q5 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) (Sector.obj s) q1 :); have q6 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C)
          (Tilt.Deck t V) q1 :); have q7 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) (Tilt.Goal t V) q1 :); have q9 := (Plot.app (Plot.app (Plot.app (@legal_send G κ C q1) q6) q7) (@legal_auto _ _ _ q8 f q1) :);
          have q10 := (@legal_auto _ _ _ (@Sector.instAllLegal G κ C (Tilt.Deck t V)) s q1 :); have q11 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Tilt.Key t Ω)) y q1 :); have q12 := (Plot.app (Plot.app (@legal_join G κ C V t Ω q1) q11)
          (lX q1) :); have q13 := (Plot.app q12 (Plot.app (@legal_lo G κ C V Ω q1) (lP q1)) :); have q14 := (Plot.app (Plot.app (@Sub.legal_leak G κ C q1) q5) (Plot.app (Plot.app q9 q10) (Plot.app q13 q4)) :); have q15 := (Plot.app
          (Plot.app (@legal_join G κ C V t Ω q1) q11) (lY q1) :); have q16 := (Plot.app q15 (Plot.app (@legal_lo G κ C V Ω q1) (lP q1)) :); (Plot.app q14 (Plot.app (Plot.app q9 q10) (Plot.app q16 q4)) :)
        have q19 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Sub.leak (send f s
          (joinDeal y X (lo P) i)) (send f s (joinDeal y Y (lo P) i))) q18
        have q20 := @instHFiniteArr _ _ (instHFiniteHFin (2 * Tilt.m t)) qi1
        have q21 := @instNonemptyElArr (Tilt.Col t) _ qi2
        let q22 := HDist.measure (HDist.unif q3)
        have q23 := @HMeasure.slim_of_testable _ q22 qi3
        have q24 := @instModMassMeasure q3 G (HDist.unif q3)
        have q25 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q22) (fun i => Sub.leak (send f s (joinDeal y X (lo P) i)) (send f s (joinDeal y Y (lo P) i))) q19
        have q36 := fun (q26 : Probe) (q27 : NSA.Obj.El q26.obj → NSA.Obj.El q3) (q28 : Plot q27) => have q29 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) (Tilt.Deck t V) q26 :); have q30 := (@legal_auto _ _ _ (NSA.instAllLegalEl
          (Tilt.Key t Ω)) y q26 :); have q31 := (Plot.app (Plot.app (@legal_join G κ C V t Ω q26) q30) (lX q26) :); have q32 := (Plot.app q31 (Plot.app (@legal_lo G κ C V Ω q26) (lP q26)) :); have q33 := (Plot.app (Plot.app
          (@Sub.legal_leak G κ C q26) q29) (Plot.app q32 q28) :); have q34 := (Plot.app (Plot.app (@legal_join G κ C V t Ω q26) q30) (lY q26) :); have q35 := (Plot.app q34 (Plot.app (@legal_lo G κ C V Ω q26) (lP q26)) :);
          (Plot.app q33 (Plot.app q35 q28) :)
        have q37 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Sub.leak (joinDeal y X
          (lo P) i) (joinDeal y Y (lo P) i)) q36
        have q38 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q22) (fun i => Sub.leak (joinDeal y X (lo P) i) (joinDeal y Y (lo P) i)) q37
        have q39 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q23 q24 _ (@instSupportSupp q3 q22)
        have q40 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q25 q38 True.intro q0))
    exact fun x => leak_send ..
  · intro X Y lX lY bx by'
    rw [← join_leak lP y lX lY]
    refine le_trans ?_ (add_le_add le_rfl h)
    (suffices q0 : ∀ (i : NSA.Obj.El (Tilt.Hand t Ω)), Sub.leak (joinDeal y X (lo P) i) (joinDeal y Y (lo P) i) ≤ Sub.leak (send f s (joinDeal y X (lo P) i)) (send f s (joinDeal y Y (lo P) i)) + damage S P A y i from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 _ qi2 qi3
        let q3 := Tilt.Hand t Ω
        have q12 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => have q5 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) (Tilt.Deck t V) q1 :); have q6 := (@legal_auto _ _ _ (NSA.instAllLegalEl
          (Tilt.Key t Ω)) y q1 :); have q7 := (Plot.app (Plot.app (@legal_join G κ C V t Ω q1) q6) (lX q1) :); have q8 := (Plot.app q7 (Plot.app (@legal_lo G κ C V Ω q1) (lP q1)) :); have q9 := (Plot.app (Plot.app
          (@Sub.legal_leak G κ C q1) q5) (Plot.app q8 q4) :); have q10 := (Plot.app (Plot.app (@legal_join G κ C V t Ω q1) q6) (lY q1) :); have q11 := (Plot.app q10 (Plot.app (@legal_lo G κ C V Ω q1) (lP q1)) :);
          (Plot.app q9 (Plot.app q11 q4) :)
        let q13 : (Space.{1}) := Space.witness (internalSpace Dyn)
        have q14 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q13 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Sub.leak (joinDeal y X (lo P) i) (joinDeal y Y
          (lo P) i)) q12
        have q15 := @instHFiniteArr _ _ (instHFiniteHFin (2 * Tilt.m t)) qi1
        have q16 := @instNonemptyElArr (Tilt.Col t) _ qi2
        let q17 := HDist.measure (HDist.unif q3)
        have q18 := @HMeasure.slim_of_testable _ q17 qi3
        have q19 := @instModMassMeasure q3 G (HDist.unif q3)
        have q20 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q17) (fun i => Sub.leak (joinDeal y X (lo P) i) (joinDeal y Y (lo P) i)) q14
        have q28 := @Hom.instAllLegal G κ C (Tilt.Deck t V) (Tilt.Goal t V)
        have q37 := fun (q21 : Probe) (q22 : NSA.Obj.El q21.obj → NSA.Obj.El q3) (q23 : Plot q22) => have q24 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) (Sector.obj s) q21 :); have q25 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C)
          (Tilt.Deck t V) q21 :); have q26 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) (Tilt.Goal t V) q21 :); have q27 := (Plot.app (Plot.app (@legal_send G κ C q21) q25) q26 :); have q29 := (@legal_auto _ _ _
          (@Sector.instAllLegal G κ C (Tilt.Deck t V)) s q21 :); have q30 := (Plot.app (Plot.app q27 (@legal_auto _ _ _ q28 f q21)) q29 :); have q31 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Tilt.Key t Ω)) y q21 :); have q32 := (Plot.app
          (Plot.app (@legal_join G κ C V t Ω q21) q31) (lX q21) :); have q33 := (Plot.app q32 (Plot.app (@legal_lo G κ C V Ω q21) (lP q21)) :); have q34 := (Plot.app (Plot.app (@Sub.legal_leak G κ C q21) q24) (Plot.app q30
          (Plot.app q33 q23)) :); have q35 := (Plot.app (Plot.app (@legal_join G κ C V t Ω q21) q31) (lY q21) :); have q36 := (Plot.app q35 (Plot.app (@legal_lo G κ C V Ω q21) (lP q21)) :); (Plot.app q34 (Plot.app q30 (Plot.app q36 q23)) :)
        have q38 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q13 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Sub.leak (send f s (joinDeal y X (lo P) i)) (send f s
          (joinDeal y Y (lo P) i))) q37
        have q39 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q17) (fun i => Sub.leak (send f s (joinDeal y X (lo P) i)) (send f s (joinDeal y Y (lo P) i))) q38
        have q47 := fun (q40 : Probe) (q41 : NSA.Obj.El q40.obj → NSA.Obj.El q3) (q42 : Plot q41) => have q43 := (Plot.app (@legal_damage G κ C V t Ω q40) (lS q40) :); have q44 := (@legal_auto _ _ _ (NSA.instAllLegalEl
          (Tilt.Mat t)) A q40 :); have q45 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Tilt.Key t Ω)) y q40 :); have q46 := (Plot.app (Plot.app (Plot.app q43 (lP q40)) q44) q45 :); (Plot.app q46 q42 :)
        have q48 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q13 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => damage S P A y i) q47
        have q49 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q17) (fun i => damage S P A y i) q48
        have q50 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q18 q19 _ (@instSupportSupp q3 q17)
        have q51 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q20 (Sums.add _ q39 q49) True.intro q0)); intro x
    unfold damage
    rw [← pad_sup lP y ll]
    exact leak_send_lower f s
      (join_mono lP y lh (fun o => (bx o).2) x)
      (join_mono lP y lh (fun o => (by' o).2) x)
      (join_mono lP y lX (fun o => (bx o).1) x)
      (join_mono lP y lY (fun o => (by' o).1) x)
      (pad_le lP y ll x)

theorem codec [Testable (t.Key Ω)] [Testable (t.Hand (Draw Ω))] [Testable t.Mat]
    (lS : Legal S) (ε)
    (s : Stable (deal (hi S) (lo P)) ε)
    (p : Stable (deal (lo S) (hi P)) ε) :
    Nonempty (Codec t S (4*(8*t.B*V.dim + 10*t.M*ε))) := by
  obtain ⟨A,y,m,h⟩ := freeze (t := t) S P lS lP s p
  exact encode lP y lS A m _ h

end OAI.NumberTheory.RankCircuits.XTR.Dither
