-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.FW.Board
public import OAI.NumberTheory.EllipticRank.Geo.Tuning
public import OAI.NumberTheory.RankCircuits.HX.Image

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FW
open OAI.NumberTheory.RankCircuits Growth NSA HX HX.Obj Geo Hue
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

abbrev Scene (p : (fixed Stage)) : Type := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Board (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)
abbrev Color := fixed Hue

variable {p : (fixed Stage)}

def Scene.push (s : Scene p) (i : Color) (k : ℕˢ) : Scene p := Transfer.Prog.read ((_ : (_ : (ρ : (_ : PUnit.{1}) × Stage) × Board (delta% ρ.2)) × Hue) × ℕ) (fun ρ => Board (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (fun ρ => Board.push
  (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((_ : (ρ : (_ : PUnit.{1}) × Stage) × Board (delta% ρ.2)) × Hue) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
  ((ρ : (_ : PUnit.{1}) × Stage) × Board (delta% ρ.2)) (fun ρ => Hue) Color (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Board (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Board (delta% ρ.2))
  (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) s) i) k) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ =>
  Board (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (by
                                                                   (set_option backward.isDefEq.respectTransparency false in
                                                                    have q25 := fun (q1 : ShelfModel.Stage) => have q23 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q20 := (fun (q4 : Reidx q1)
                                                                      (q5 : (i : ShelfModel.Sample) → Board (q2 (q4.run i))) (q6 : Rep q4.stage s q5) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i =>
                                                                      q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Board ρ.2) (Transfer.Prog.readType
                                                                      ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) _ s _ q5 q11 q6 :); have q18 := (fun
                                                                      (q7 : ShelfModel.Sample → Hue) (q8 : Rep q4.stage i q7) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Hue) Color _ i _ q7 q12 q8 :); have q16 := (fun
                                                                      (q9 : ShelfModel.Sample → ℕ) (q10 : Rep q4.stage k q9) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q9 q13 q10 :);
                                                                      have q15 := (Transfer.Prog.fits _ (fun ρ => Board ρ.1.1.1.2) (fun ρ => Board.push ρ.1.1.2 ρ.1.2 ρ.2) _ (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ =>
                                                                      Board ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) _ q14 (@Transfer.Prog.rep_readType _ _ _ _ _ q11) :);
                                                                      (Transfer.doneBase q4.stage _ q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage Type ℕ) q16 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                      (@Transfer.tr_std q4.stage Type Hue) q18 :) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                                                      have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Board ρ.2) _ _ q21 :); (Transfer.discharge _ _ _ _ _ q22 q20 :) :);
                                                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q23 :)
                                                                    exact Transfer.doneClose _ _ q25))

def Scene.Pending (s : Scene p) (i : Color) : Prop := Transfer.Prog.readProp ((_ : (ρ : (_ : PUnit.{1}) × Stage) × Board (delta% ρ.2)) × Hue) (fun ρ => (delta% (delta% ρ.1).2).n (delta% ρ.2) < Stage.full (delta% (delta% (delta% ρ.1).1).2)
  (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Board (delta% ρ.2)) (fun ρ => Hue) Color (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Board (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage)
  (fun ρ => Board (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) s) i)

def pop (p : (fixed Stage)) (G : Scale) : G.R := G.res (Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => ℝ) (fun ρ => Stage.N (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (fixed ℝ)
  (by
                                                           (set_option backward.isDefEq.respectTransparency false in
                                                            have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                                                              (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Stage.N ρ.2) _ (fixed ℝ) _ q4
                                                              (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q6 :)
                                                            exact Transfer.doneClose _ _ q8)))

structure Skeleton (p : (fixed Stage)) (V : C.Obj) where
  store : Scene p → V.Sub
  edge : Scene p → Color → V ⟶ₕ V
  unit : G.R
  signal : G.R

/-- red-blue leakage pack at s; toss i k is at scene s.push blue k. -/
structure Pack (a : Skeleton p V) (s : Scene p) where
  toss : HFin (Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => ℕ) (fun ρ => (delta% ρ.2).n ^ 130) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (fixed ℕ) (by
                  (set_option backward.isDefEq.respectTransparency false in
                   have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
                     (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) ((fun ρ => ρ.2.n ^ 130 : ((_ : PUnit.{1}) × Stage → ℕ)) :) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :);
                     (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q6 :)
                   exact Transfer.doneClose _ _ q8))) → ℕˢ → (V ⟶ₕ V)
  read : HFin (Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => ℕ) (fun ρ => (delta% ρ.2).n ^ 130) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (fixed ℕ) (by
                  (set_option backward.isDefEq.respectTransparency false in
                   have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
                     (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) ((fun ρ => ρ.2.n ^ 130 : ((_ : PUnit.{1}) × Stage → ℕ)) :) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :);
                     (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q6 :)
                   exact Transfer.doneClose _ _ q8))) → (V ⟶ₕ V)
  clip : V ⟶ₕ V
  legal_toss : Legal toss
  keeps (i) : (toss i 0).image (a.store s) ≤ a.store s
  recover (i) : (read i).comp (toss i 0) = clip
  separates (i j) : i ≠ j → (read i).comp (toss j 0) = 0
  miss : (a.store s ⊓ (a.edge s (std red)).ker ⊓ clip.ker).dim ≤ a.signal / pop p G ^ 200
  natural (i k) : k < (Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => ℕ) (fun ρ => Stage.full (delta% ρ.2) blue) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (fixed ℕ) (by
                          (set_option backward.isDefEq.respectTransparency false in
                           have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
                             (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Stage.full ρ.2 blue) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q5 :) :);
                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q6 :)
                           exact Transfer.doneClose _ _ q8))) →
    let f := a.edge (s.push (std blue) k) (std blue)
    f.comp (toss i k) = (toss i (k+1)).comp f

/-- Obstruction contract. Hyperfinite compatible cube diagram at growing
moderate `N` in an HX with 2 injective here. State spaces `store s`
carried to each other by commuting edges with small cokernel.
Their dimensions are near a common `unit` when fog empty;
when fog full there is a deficiency proportional to `count` at scale
`signal`. Packing available on certain red steps; we don't require
global kernel bounds. -/
structure Cube (p : (fixed Stage)) (V : C.Obj) extends Skeleton p V where
  mod_n : G.Mod (Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => ℝ) (fun ρ => Stage.N (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (fixed ℝ) (by
                    (set_option backward.isDefEq.respectTransparency false in
                     have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
                       (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Stage.N ρ.2) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :);
                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q6 :)
                     exact Transfer.doneClose _ _ q8)))
  big : 1 ≺ (Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => ℝ) (fun ρ => Stage.N (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (fixed ℝ) (by
                (set_option backward.isDefEq.respectTransparency false in
                 have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
                   (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Stage.N ρ.2) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :);
                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q6 :)
                 exact Transfer.doneClose _ _ q8)))
  sep : (Hom.id V + Hom.id V).ker = ⊥
  signal_pos : 0 < signal
  legal_store : Legal store
  legal_edge : Legal edge
  fixed (s i) : ¬s.Pending i → edge s i = Hom.id V
  sends (s i) : s.Pending i → (edge s i).image (store s) ≤ store (s.push i 1)
  square (s i j) : i ≠ j → s.Pending i → s.Pending j →
    (edge (s.push i 1) j).comp (edge s i) = (edge (s.push j 1) i).comp (edge s j)
  short (s i) : s.Pending i →
    (store (s.push i 1)).dim - ((edge s i).image (store s)).dim ≤ signal / pop p G ^ 200
  rough (s) : |(store s).dim - unit| ≤ signal * pop p G ^ 2
  clear (s : Scene p) : (Transfer.Prog.readProp ((ρ : (_ : PUnit.{1}) × Stage) × Board (delta% ρ.2)) (fun ρ => (delta% ρ.2).n fog = 0) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Board (delta% ρ.2)) (Transfer.Prog.readType
    ((_ : PUnit.{1}) × Stage) (fun ρ => Board (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (NSA.fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
    (NSA.fixed Stage) Transfer.Prog.empty p) s)) →
    |(store s).dim - unit| ≤ signal / pop p G
  mist (s : Scene p) : (Transfer.Prog.readProp ((ρ : (_ : PUnit.{1}) × Stage) × Board (delta% ρ.2)) (fun ρ => (delta% ρ.2).n fog = Stage.spec (delta% (delta% ρ.1).2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Board
    (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Board (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (NSA.fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
    (NSA.fixed Stage) Transfer.Prog.empty p) s)) →
    |(store s).dim - (unit - signal * G.res (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Board (delta% ρ.2)) (fun ρ => ℝ) (fun ρ => Shape.count (delta% ρ.2).toShape) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Board (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Board (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (NSA.fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (NSA.fixed Stage) Transfer.Prog.empty p) s) (NSA.fixed ℝ) (by
                                                (set_option backward.isDefEq.respectTransparency false in
                                                 have q15 := fun (q1 : ShelfModel.Stage) => have q13 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q10 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Board (q2
                                                   (q4.run i))) (q6 : Rep q4.stage s q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Stage) (NSA.fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                                   (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Board ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2)
                                                   (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (NSA.fixed Stage) Transfer.Prog.empty p)) _ s _ q5 q7 q6 :); have q9 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ =>
                                                   Shape.count ρ.2.toShape) _ (NSA.fixed ℝ) _ q8 (@Transfer.tr_std q4.stage Type ℝ) :); (Transfer.doneBase q4.stage _ q9 :) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                                                   (NSA.fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Board ρ.2) _ _ q11 :); (Transfer.discharge _ _ _ _ _ q12 q10 :) :);
                                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q13 :)
                                                 exact Transfer.doneClose _ _ q15))))| ≤ signal / pop p G
  pack (s : Scene p) : s.Pending (std red) → (Transfer.Prog.readProp ((ρ : (_ : PUnit.{1}) × Stage) × Board (delta% ρ.2)) (fun ρ => (delta% ρ.2).n blue = 0) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Board (delta% ρ.2))
    (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Board (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (NSA.fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
    (NSA.fixed Stage) Transfer.Prog.empty p) s)) → 
                                                            (Transfer.Prog.readProp ((ρ : (_ : PUnit.{1}) × Stage) × Board (delta% ρ.2)) (fun ρ => (delta% ρ.2).n fog = Stage.spec (delta% (delta% ρ.1).2)) (Transfer.Prog.push
                                                              ((_ : PUnit.{1}) × Stage) (fun ρ => Board (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Board (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                              Stage) (NSA.fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (NSA.fixed Stage) Transfer.Prog.empty p) s)) →
    Nonempty (Pack toSkeleton s)

end OAI.NumberTheory.EllipticRank.FW
