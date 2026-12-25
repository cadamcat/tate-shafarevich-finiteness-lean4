-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Low.Cabinet

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

open OAI.NumberTheory.RankCircuits.Square
open Obj Cable

namespace Ask
variable {z : Plates false} {r : Scope z.toParams} (a : Ask z r)

set_option maxHeartbeats 1000000 in
abbrev ink : Printing a.sheets where
  permit := z.permit
  Y s p m := (a.gem s p m).obj
  Y₂ s p := (a.first s p).obj
  Lens s t p := (a.face s t p).obj
  tray s p q m := (a.first s p).into (z.tray s p q m)
  cost := a.tab
  vx x y A := a.carry (z.vx x y A) (a.funds.vx x y A)
  ev s x := a.carry (z.ev s x) (a.funds.ev s x)
  br s A := a.carry (z.br s A) (a.funds.br s A)
  res s t := a.carry (z.res s t) (a.funds.res s t)
  rad s u := a.carry (z.rad s u) (a.funds.rad s u)
  vy p x y A := (a.middle x p).down (a.middle y p) (z.vy p x y A)
  vy₂ p x y A := (a.glaze x p).down (a.glaze y p) (z.vy₂ p x y A)
  ey s p x := (a.middle x p).down (a.gem s p .canon) (z.ey s p x)
  resY s t p m := (a.gem s p m).down (a.gem t p m) (z.resY s t p m)
  radY s p m u := (a.gem s p m).down (a.gem s p m) (z.radY s p m u)
  fly s p m n A := (a.gem s p m).down (a.gem s p n) (z.fly s p m n A)
  ey₂ s p x := (a.glaze x p).down (a.first s p) (z.ey₂ s p x)
  ver₂ s p A := (a.first s p).down (a.first s p) (z.ver₂ s p A)
  res₂ s t p := (a.first s p).down (a.first t p) (z.res₂ s t p)
  pour s p q m := ((a.first s p).sub (z.tray s p q m)).down (a.gem s p m) (z.pour s p q m)
  lo s t p := (a.gem s p .canon).down (a.face s t p) (z.lo s t p)
  hi s t p := (a.gem t p .canon).down (a.face s t p) (z.hi s t p)
  focus s t u v p := (a.face s t p).down (a.face u v p) (z.focus s t u v p)
  beam s t p A B := (a.face s t p).down (a.face s t p) (z.beam s t p A B)
  cut p x y := (a.middle x p).down (a.middle y p) (z.cut p x y)
  arc p x u v := (a.middle x p).down (a.middle x p) (z.arc p x u v)
  legal_Y := by exact fun I => plot_fun fun J r_1 x a_1 => plot_fun fun J_1 r_2 x_1 a_2 => plot_fun fun J_2 r_3 x_2 a_3 => Plot.app (Plot.app (Plot.app (Plot.app (Booth.Facet.legal_obj J_2) (legal_auto (tinwire a) J_2)) (Plot.app
                  (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2)))) (Plot.app (Plot.app (Plot.app (Plates.legal_Y z J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r_2 J_2)
                  (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2)))) ‹Plot x_2›)) (Plot.app (Plot.app (Plot.app (legal_gem a J_2) (Plot.app
    (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r_2 J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2)))) ‹Plot x_2›)
  legal_Y₂ := by exact fun I => plot_fun fun J r_1 x a_1 => plot_fun fun J_1 r_2 x_1 a_2 => Plot.app (Plot.app (Plot.app (Plot.app (Booth.Facet.legal_obj J_1) (legal_auto (tinwire a) J_1)) ‹Plot x_1›) (Plot.app (Plot.app
                   (Plates.legal_Y₂ z J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1)))) ‹Plot x_1›)) (Plot.app (Plot.app (legal_first a J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app
    (legal_ieval_const r_2 J_1) (plot_id J_1)))) ‹Plot x_1›)
  legal_Lens := by exact fun I => plot_fun fun J r_1 x a_1 => plot_fun fun J_1 r_2 x_1 a_2 => plot_fun fun J_2 r_3 x_2 a_3 => Plot.app (Plot.app (Plot.app (Plot.app (Booth.Facet.legal_obj J_2) (legal_auto (tinwire a) J_2)) ‹Plot x_2›)
                     (Plot.app (Plot.app (Plot.app (Plates.legal_Lens z J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r_2 J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2))))) (Plot.app
                     (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2)))) ‹Plot x_2›)) (Plot.app (Plot.app (Plot.app (legal_face a J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app
    (legal_ieval_const r_2 J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2)))) ‹Plot x_2›)
  legal_tray := by exact fun I => plot_fun fun J r_1 x a_1 => plot_fun fun J_1 r_2 x_1 a_2 => plot_fun fun J_2 r_3 x_2 a_3 => plot_fun fun J_3 r_4 x_3 a_4 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Booth.Facet.legal_into J_3)
                     (legal_auto (tinwire a) J_3)) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3))))) (Plot.app (Plot.app (Plates.legal_Y₂ z J_3) (Plot.app
                     (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r_2 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app
                     (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))))) (Plot.app (Plot.app (legal_first a J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r_2 J_3) (Plot.app
                     (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3))))))
                     (Plot.app (Plot.app (Plot.app (Plot.app (Plates.legal_tray z J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r_2 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3)
    (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_4 J_3)
    (plot_id J_3)))) ‹Plot x_3›)
  legal_cost := by exact fun I => legal_tab a I
  legal_vx := by exact fun I => plot_fun fun J r_1 x a_1 => plot_fun fun J_1 r_2 x_1 a_2 => plot_fun fun J_2 r_3 x_2 a_3 => Plot.app (Plot.app (Plot.app (Plot.app (legal_carry a J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app
                   (legal_ieval_const r_2 J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2)))) (Plot.app (Plot.app (Plot.app
                   (Plates.legal_vx z J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r_2 J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app
                   (legal_ieval_const r_3 J_2) (plot_id J_2)))) ‹Plot x_2›)) (plot_proof fun i => (funds a).vx (x (ieval r_2 (ieval r_3 i))) (x_1 (ieval r_3 i)) (x_2 i))
  legal_ev := by exact fun I => plot_fun fun J r_1 x a_1 => plot_fun fun J_1 r_2 x_1 a_2 => Plot.app (Plot.app (Plot.app (Plot.app (legal_carry a J_1) ‹Plot x_1›) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ)
                   (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp)
                   (fun ρ => ℝ) (fun ρ => ρ.2.t) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1))))))
                   (Transfer.Prog.plot_read ((_ : PUnit.{1}) × RankCircuits.Band) (fun ρ => ℝ) (fun ρ => Band.ell ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => RankCircuits.Band) (legal_auto Transfer.Prog.empty J_1)
                   (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => RankCircuits.Band) (fun ρ => ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J_1) (Plot.app
                   (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1)))))))))) (Plot.app (Plot.app (Plates.legal_ev z J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r_2 J_1)
                   (plot_id J_1)))) ‹Plot x_1›)) (plot_proof fun i => (funds a).ev (x (ieval r_2 i)) (x_1 i))
  legal_br := by exact fun I => plot_fun fun J r_1 x a_1 => plot_fun fun J_1 r_2 x_1 a_2 => Plot.app (Plot.app (Plot.app (Plot.app (legal_carry a J_1) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ =>
                   ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => ℝ)
                   (fun ρ => ρ.2.t) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1))))))
                   (Transfer.Prog.plot_read ((_ : PUnit.{1}) × RankCircuits.Band) (fun ρ => ℝ) (fun ρ => Band.ell ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => RankCircuits.Band) (legal_auto Transfer.Prog.empty J_1)
                   (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => RankCircuits.Band) (fun ρ => ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J_1) (Plot.app
                   (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1)))))))))) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push
                   ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => ℝ) (fun ρ => ρ.2.t)
                   (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1)))))) (Transfer.Prog.plot_read
                   ((_ : PUnit.{1}) × RankCircuits.Band) (fun ρ => ℝ) (fun ρ => Band.ell ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => RankCircuits.Band) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read
                   ((_ : PUnit.{1}) × Stamp) (fun ρ => RankCircuits.Band) (fun ρ => ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app
                   (legal_ieval_const r_2 J_1) (plot_id J_1)))))))))) (Plot.app (Plot.app (Plates.legal_br z J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1)))) ‹Plot x_1›)) (plot_proof fun i =>
    (funds a).br (x (ieval r_2 i)) (x_1 i))
  legal_res := by exact fun I => plot_fun fun J r_1 x a_1 => plot_fun fun J_1 r_2 x_1 a_2 => Plot.app (Plot.app (Plot.app (Plot.app (legal_carry a J_1) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ =>
                    ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ =>
                    ℝ) (fun ρ => ρ.2.t) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1))))))
                    (Transfer.Prog.plot_read ((_ : PUnit.{1}) × RankCircuits.Band) (fun ρ => ℝ) (fun ρ => Band.ell ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => RankCircuits.Band) (legal_auto Transfer.Prog.empty J_1)
                    (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => RankCircuits.Band) (fun ρ => ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J_1) (Plot.app
                    (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1)))))))))) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push
                    ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => ℝ) (fun ρ => ρ.2.t)
                    (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J_1) ‹Plot x_1›))) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × RankCircuits.Band) (fun ρ => ℝ) (fun ρ => Band.ell ρ.2)
                    (Transfer.Prog.plot_push PUnit.{1} (fun ρ => RankCircuits.Band) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => RankCircuits.Band) (fun ρ => ρ.2.toBand)
                    (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J_1) ‹Plot x_1›))))))) (Plot.app (Plot.app (Plates.legal_res z J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app
                    (legal_ieval_const r_2 J_1) (plot_id J_1)))) ‹Plot x_1›)) (plot_proof fun i => (funds a).res (x (ieval r_2 i)) (x_1 i))
  legal_rad := by exact fun I => plot_fun fun J r_1 x a_1 => plot_fun fun J_1 r_2 x_1 a_2 => Plot.app (Plot.app (Plot.app (Plot.app (legal_carry a J_1) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ =>
                    ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ =>
                    ℝ) (fun ρ => ρ.2.t) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1))))))
                    (Transfer.Prog.plot_read ((_ : PUnit.{1}) × RankCircuits.Band) (fun ρ => ℝ) (fun ρ => Band.ell ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => RankCircuits.Band) (legal_auto Transfer.Prog.empty J_1)
                    (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => RankCircuits.Band) (fun ρ => ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J_1) (Plot.app
                    (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1)))))))))) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push
                    ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => ℝ) (fun ρ => ρ.2.t)
                    (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1)))))) (Transfer.Prog.plot_read
                    ((_ : PUnit.{1}) × RankCircuits.Band) (fun ρ => ℝ) (fun ρ => Band.ell ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => RankCircuits.Band) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read
                    ((_ : PUnit.{1}) × Stamp) (fun ρ => RankCircuits.Band) (fun ρ => ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app
                    (legal_ieval_const r_2 J_1) (plot_id J_1)))))))))) (Plot.app (Plot.app (Plates.legal_rad z J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1)))) ‹Plot x_1›)) (plot_proof
    fun i => (funds a).rad (x (ieval r_2 i)) (x_1 i))
  legal_vy := by exact fun I => plot_fun fun J r_1 x a_1 => plot_fun fun J_1 r_2 x_1 a_2 => plot_fun fun J_2 r_3 x_2 a_3 => plot_fun fun J_3 r_4 x_3 a_4 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app
                   (Booth.Facet.legal_down J_3) (legal_auto (tinwire a) J_3)) (legal_auto (tinwire a) J_3)) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r_2 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app
                   (legal_ieval_const r_4 J_3) (plot_id J_3)))))) (Plot.app (Plot.app (Sheets.legal_Vy z.toSheets J_3) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3)
                   (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r_2 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3))))))) (Plot.app (Plot.app
                   (Sheets.legal_Vy z.toSheets J_3) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r_2 J_3) (Plot.app
                   (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3))))))) (Plot.app (Plot.app (legal_middle a J_3) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app
                   (legal_ieval_const r_4 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r_2 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))))))
                   (Plot.app (Plot.app (legal_middle a J_3) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r_2 J_3) (Plot.app
                   (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3))))))) (Plot.app (Plot.app (Plot.app (Plot.app (Plates.legal_vy z J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app
    (legal_ieval_const r_2 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app
    (legal_ieval_const r_4 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))) ‹Plot x_3›)
  legal_vy₂ := by exact fun I => plot_fun fun J r_1 x a_1 => plot_fun fun J_1 r_2 x_1 a_2 => plot_fun fun J_2 r_3 x_2 a_3 => plot_fun fun J_3 r_4 x_3 a_4 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app
                    (Booth.Facet.legal_down J_3) (legal_auto (tinwire a) J_3)) (legal_auto (tinwire a) J_3)) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r_2 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app
                    (legal_ieval_const r_4 J_3) (plot_id J_3)))))) (Plot.app (Plot.app (Sheets.legal_V₂ z.toSheets J_3) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3)
                    (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r_2 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3))))))) (Plot.app (Plot.app
                    (Sheets.legal_V₂ z.toSheets J_3) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r_2 J_3) (Plot.app
                    (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3))))))) (Plot.app (Plot.app (legal_glaze a J_3) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app
                    (legal_ieval_const r_4 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r_2 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))))))
                    (Plot.app (Plot.app (legal_glaze a J_3) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r_2 J_3) (Plot.app
                    (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3))))))) (Plot.app (Plot.app (Plot.app (Plot.app (Plates.legal_vy₂ z J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app
    (legal_ieval_const r_2 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app
    (legal_ieval_const r_4 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))) ‹Plot x_3›)
  legal_ey := by exact fun I => plot_fun fun J r_1 x a_1 => plot_fun fun J_1 r_2 x_1 a_2 => plot_fun fun J_2 r_3 x_2 a_3 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Booth.Facet.legal_down J_2)
                   (legal_auto (tinwire a) J_2)) (legal_auto (tinwire a) J_2)) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2)))) (Plot.app (Plot.app (Sheets.legal_Vy z.toSheets J_2) ‹Plot x_2›)
                   (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2))))) (Plot.app (Plot.app (Plot.app (Plates.legal_Y z J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app
                   (legal_ieval_const r_2 J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2)))) (legal_auto Mode.canon J_2))) (Plot.app
                   (Plot.app (legal_middle a J_2) ‹Plot x_2›) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2))))) (Plot.app (Plot.app (Plot.app (legal_gem a J_2) (Plot.app
                   (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r_2 J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2))))
                   (legal_auto Mode.canon J_2))) (Plot.app (Plot.app (Plot.app (Plates.legal_ey z J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r_2 J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2)))))
    (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2)))) ‹Plot x_2›)
  legal_resY := by exact fun I => plot_fun fun J r_1 x a_1 => plot_fun fun J_1 r_2 x_1 a_2 => plot_fun fun J_2 r_3 x_2 a_3 => plot_fun fun J_3 r_4 x_3 a_4 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app
                     (Booth.Facet.legal_down J_3) (legal_auto (tinwire a) J_3)) (legal_auto (tinwire a) J_3)) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))) (Plot.app (Plot.app (Plot.app
                     (Plates.legal_Y z J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r_2 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))))) (Plot.app
                     (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))) ‹Plot x_3›)) (Plot.app (Plot.app (Plot.app (Plates.legal_Y z J_3) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app
                     (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))) ‹Plot x_3›)) (Plot.app (Plot.app
                     (Plot.app (legal_gem a J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r_2 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))))) (Plot.app
                     (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))) ‹Plot x_3›)) (Plot.app (Plot.app (Plot.app (legal_gem a J_3) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app
                     (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))) ‹Plot x_3›)) (Plot.app (Plot.app
    (Plot.app (Plot.app (Plates.legal_resY z J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r_2 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))))) (Plot.app
    (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))) ‹Plot x_3›)
  legal_radY := by exact fun I => plot_fun fun J r_1 x a_1 => plot_fun fun J_1 r_2 x_1 a_2 => plot_fun fun J_2 r_3 x_2 a_3 => plot_fun fun J_3 r_4 x_3 a_4 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app
                     (Booth.Facet.legal_down J_3) (legal_auto (tinwire a) J_3)) (legal_auto (tinwire a) J_3)) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3)
                     (plot_id J_3))))) (Plot.app (Plot.app (Plot.app (Plates.legal_Y z J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r_2 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app
                     (legal_ieval_const r_4 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3))))) (Plot.app
                     (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3))))) (Plot.app (Plot.app (Plot.app (Plates.legal_Y z J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r_2 J_3)
                     (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3)
                     (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3))))) (Plot.app (Plot.app (Plot.app (legal_gem a J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app
                     (legal_ieval_const r_2 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app
                     (legal_ieval_const r_4 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3))))) (Plot.app (Plot.app (Plot.app (legal_gem a J_3) (Plot.app
                     (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r_2 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app
                     (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3))))) (Plot.app (Plot.app (Plot.app (Plot.app
    (Plates.legal_radY z J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r_2 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3)
    (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))) ‹Plot x_3›)
  legal_fly := by exact fun I => plot_fun fun J r_1 x a_1 => plot_fun fun J_1 r_2 x_1 a_2 => plot_fun fun J_2 r_3 x_2 a_3 => plot_fun fun J_3 r_4 x_3 a_4 => plot_fun fun J_4 r_5 x_4 a_5 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app
                    (Plot.app (Plot.app (Plot.app (Booth.Facet.legal_down J_4) (legal_auto (tinwire a) J_4)) (legal_auto (tinwire a) J_4)) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_3 J_4) (Plot.app
                    (legal_ieval_const r_4 J_4) (Plot.app (legal_ieval_const r_5 J_4) (plot_id J_4)))))) (Plot.app (Plot.app (Plot.app (Plates.legal_Y z J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r_2 J_4)
                    (Plot.app (legal_ieval_const r_3 J_4) (Plot.app (legal_ieval_const r_4 J_4) (Plot.app (legal_ieval_const r_5 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_3 J_4)
                    (Plot.app (legal_ieval_const r_4 J_4) (Plot.app (legal_ieval_const r_5 J_4) (plot_id J_4)))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_4) (Plot.app (legal_ieval_const r_4 J_4) (Plot.app (legal_ieval_const r_5 J_4)
                    (plot_id J_4)))))) (Plot.app (Plot.app (Plot.app (Plates.legal_Y z J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (Plot.app
                    (legal_ieval_const r_4 J_4) (Plot.app (legal_ieval_const r_5 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_3 J_4) (Plot.app (legal_ieval_const r_4 J_4) (Plot.app
                    (legal_ieval_const r_5 J_4) (plot_id J_4)))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_4) (Plot.app (legal_ieval_const r_5 J_4) (plot_id J_4))))) (Plot.app (Plot.app (Plot.app (legal_gem a J_4) (Plot.app
                    (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (Plot.app (legal_ieval_const r_4 J_4) (Plot.app (legal_ieval_const r_5 J_4) (plot_id J_4))))))) (Plot.app
                    (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_3 J_4) (Plot.app (legal_ieval_const r_4 J_4) (Plot.app (legal_ieval_const r_5 J_4) (plot_id J_4)))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_4) (Plot.app
                    (legal_ieval_const r_4 J_4) (Plot.app (legal_ieval_const r_5 J_4) (plot_id J_4)))))) (Plot.app (Plot.app (Plot.app (legal_gem a J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
                    (legal_ieval_const r_3 J_4) (Plot.app (legal_ieval_const r_4 J_4) (Plot.app (legal_ieval_const r_5 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_3 J_4) (Plot.app
                    (legal_ieval_const r_4 J_4) (Plot.app (legal_ieval_const r_5 J_4) (plot_id J_4)))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_4) (Plot.app (legal_ieval_const r_5 J_4) (plot_id J_4))))) (Plot.app (Plot.app (Plot.app (Plot.app
    (Plot.app (Plates.legal_fly z J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (Plot.app (legal_ieval_const r_4 J_4) (Plot.app (legal_ieval_const r_5 J_4)
    (plot_id J_4))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_3 J_4) (Plot.app (legal_ieval_const r_4 J_4) (Plot.app (legal_ieval_const r_5 J_4) (plot_id J_4)))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_4) (Plot.app (legal_ieval_const r_4 J_4) (Plot.app (legal_ieval_const r_5 J_4) (plot_id J_4))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_4) (Plot.app (legal_ieval_const r_5 J_4) (plot_id J_4)))) ‹Plot x_4›)
  legal_ey₂ := by exact fun I => plot_fun fun J r_1 x a_1 => plot_fun fun J_1 r_2 x_1 a_2 => plot_fun fun J_2 r_3 x_2 a_3 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Booth.Facet.legal_down J_2)
                    (legal_auto (tinwire a) J_2)) (legal_auto (tinwire a) J_2)) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2)))) (Plot.app (Plot.app (Sheets.legal_V₂ z.toSheets J_2) ‹Plot x_2›)
                    (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2))))) (Plot.app (Plot.app (Plates.legal_Y₂ z J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r_2 J_2)
                    (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2))))) (Plot.app (Plot.app (legal_glaze a J_2) ‹Plot x_2›) (Plot.app
                    (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2))))) (Plot.app (Plot.app (legal_first a J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r_2 J_2) (Plot.app
                    (legal_ieval_const r_3 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2))))) (Plot.app (Plot.app (Plot.app (Plates.legal_ey₂ z J_2) (Plot.app
    (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r_2 J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2)))) ‹Plot x_2›)
  legal_ver₂ := by exact fun I => plot_fun fun J r_1 x a_1 => plot_fun fun J_1 r_2 x_1 a_2 => plot_fun fun J_2 r_3 x_2 a_3 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Booth.Facet.legal_down J_2)
                     (legal_auto (tinwire a) J_2)) (legal_auto (tinwire a) J_2)) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2)))) (Plot.app (Plot.app (Plates.legal_Y₂ z J_2) (Plot.app
                     (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r_2 J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2)))))
                     (Plot.app (Plot.app (Plates.legal_Y₂ z J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r_2 J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2)
                     (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2))))) (Plot.app (Plot.app (legal_first a J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r_2 J_2) (Plot.app (legal_ieval_const r_3 J_2)
                     (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2))))) (Plot.app (Plot.app (legal_first a J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app
                     (legal_ieval_const r_2 J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2))))) (Plot.app (Plot.app (Plot.app
    (Plates.legal_ver₂ z J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r_2 J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_3 J_2)
    (plot_id J_2)))) ‹Plot x_2›)
  legal_res₂ := by exact fun I => plot_fun fun J r_1 x a_1 => plot_fun fun J_1 r_2 x_1 a_2 => plot_fun fun J_2 r_3 x_2 a_3 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Booth.Facet.legal_down J_2)
                     (legal_auto (tinwire a) J_2)) (legal_auto (tinwire a) J_2)) ‹Plot x_2›) (Plot.app (Plot.app (Plates.legal_Y₂ z J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r_2 J_2) (Plot.app
                     (legal_ieval_const r_3 J_2) (plot_id J_2))))) ‹Plot x_2›)) (Plot.app (Plot.app (Plates.legal_Y₂ z J_2) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2)))) ‹Plot x_2›))
                     (Plot.app (Plot.app (legal_first a J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r_2 J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2))))) ‹Plot x_2›)) (Plot.app (Plot.app
                     (legal_first a J_2) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2)))) ‹Plot x_2›)) (Plot.app (Plot.app (Plot.app (Plates.legal_res₂ z J_2) (Plot.app
    (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r_2 J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2)))) ‹Plot x_2›)
  legal_pour := by exact fun I => plot_fun fun J r_1 x a_1 => plot_fun fun J_1 r_2 x_1 a_2 => plot_fun fun J_2 r_3 x_2 a_3 => plot_fun fun J_3 r_4 x_3 a_4 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app
    (Booth.Facet.legal_down J_3) (legal_auto (tinwire a) J_3)) (legal_auto (tinwire a) J_3)) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3))))) (Plot.app
    (Plot.app (Sub.legal_obj J_3) (Plot.app (Plot.app (Plates.legal_Y₂ z J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r_2 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3)
    (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))))) (Plot.app (Plot.app (Plot.app (Plot.app (Plates.legal_tray z J_3) (Plot.app
    (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r_2 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app
    (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))) ‹Plot x_3›))) (Plot.app (Plot.app (Plot.app
    (Plates.legal_Y z J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r_2 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3)
    (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3))))) ‹Plot x_3›)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Booth.Facet.legal_sub J_3) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app
    (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3))))) (legal_auto (tinwire a) J_3)) (Plot.app (Plot.app (Plates.legal_Y₂ z J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r_2 J_3)
    (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3))))))
    (Plot.app (Plot.app (legal_first a J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r_2 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))))) (Plot.app
    (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))))) (Plot.app (Plot.app (Plot.app (Plot.app (Plates.legal_tray z J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3)
    (Plot.app (legal_ieval_const r_2 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app
    (legal_ieval_const r_4 J_3)
                     (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))) ‹Plot x_3›))) (Plot.app (Plot.app (Plot.app (legal_gem a J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r_2 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3))))) ‹Plot x_3›)) (Plot.app (Plot.app (Plot.app (Plot.app (Plates.legal_pour z J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r_2 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))) ‹Plot x_3›)
  legal_lo := by exact fun I => plot_fun fun J r_1 x a_1 => plot_fun fun J_1 r_2 x_1 a_2 => plot_fun fun J_2 r_3 x_2 a_3 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Booth.Facet.legal_down J_2)
                   (legal_auto (tinwire a) J_2)) (legal_auto (tinwire a) J_2)) ‹Plot x_2›) (Plot.app (Plot.app (Plot.app (Plates.legal_Y z J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r_2 J_2) (Plot.app
                   (legal_ieval_const r_3 J_2) (plot_id J_2))))) ‹Plot x_2›) (legal_auto Mode.canon J_2))) (Plot.app (Plot.app (Plot.app (Plates.legal_Lens z J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r_2 J_2)
                   (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2)))) ‹Plot x_2›)) (Plot.app (Plot.app (Plot.app (legal_gem a J_2) (Plot.app
                   (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r_2 J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2))))) ‹Plot x_2›) (legal_auto Mode.canon J_2))) (Plot.app (Plot.app (Plot.app (legal_face a J_2)
                   (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r_2 J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_3 J_2)
                   (plot_id J_2)))) ‹Plot x_2›)) (Plot.app (Plot.app (Plot.app (Plates.legal_lo z J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r_2 J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2)))))
    (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2)))) ‹Plot x_2›)
  legal_hi := by exact fun I => plot_fun fun J r_1 x a_1 => plot_fun fun J_1 r_2 x_1 a_2 => plot_fun fun J_2 r_3 x_2 a_3 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Booth.Facet.legal_down J_2)
                   (legal_auto (tinwire a) J_2)) (legal_auto (tinwire a) J_2)) ‹Plot x_2›) (Plot.app (Plot.app (Plot.app (Plates.legal_Y z J_2) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_3 J_2)
                   (plot_id J_2)))) ‹Plot x_2›) (legal_auto Mode.canon J_2))) (Plot.app (Plot.app (Plot.app (Plates.legal_Lens z J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r_2 J_2) (Plot.app
                   (legal_ieval_const r_3 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2)))) ‹Plot x_2›)) (Plot.app (Plot.app (Plot.app (legal_gem a J_2) (Plot.app
                   (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2)))) ‹Plot x_2›) (legal_auto Mode.canon J_2))) (Plot.app (Plot.app (Plot.app (legal_face a J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2)
                   (Plot.app (legal_ieval_const r_2 J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2)))) ‹Plot x_2›)) (Plot.app (Plot.app
    (Plot.app (Plates.legal_hi z J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r_2 J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app
    (legal_ieval_const r_3 J_2) (plot_id J_2)))) ‹Plot x_2›)
  legal_focus := by exact fun I => plot_fun fun J r_1 x a_1 => plot_fun fun J_1 r_2 x_1 a_2 => plot_fun fun J_2 r_3 x_2 a_3 => plot_fun fun J_3 r_4 x_3 a_4 => plot_fun fun J_4 r_5 x_4 a_5 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app
                      (Plot.app (Plot.app (Plot.app (Booth.Facet.legal_down J_4) (legal_auto (tinwire a) J_4)) (legal_auto (tinwire a) J_4)) ‹Plot x_4›) (Plot.app (Plot.app (Plot.app (Plates.legal_Lens z J_4) (Plot.app
                      (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (Plot.app (legal_ieval_const r_4 J_4) (Plot.app (legal_ieval_const r_5 J_4) (plot_id J_4))))))) (Plot.app
                      (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_3 J_4) (Plot.app (legal_ieval_const r_4 J_4) (Plot.app (legal_ieval_const r_5 J_4) (plot_id J_4)))))) ‹Plot x_4›)) (Plot.app (Plot.app (Plot.app
                      (Plates.legal_Lens z J_4) (Plot.app (Plot.asLegal ‹Plot x_2› J_4) (Plot.app (legal_ieval_const r_4 J_4) (Plot.app (legal_ieval_const r_5 J_4) (plot_id J_4))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_4) (Plot.app
                      (legal_ieval_const r_5 J_4) (plot_id J_4)))) ‹Plot x_4›)) (Plot.app (Plot.app (Plot.app (legal_face a J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
                      (legal_ieval_const r_3 J_4) (Plot.app (legal_ieval_const r_4 J_4) (Plot.app (legal_ieval_const r_5 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_3 J_4) (Plot.app
                      (legal_ieval_const r_4 J_4) (Plot.app (legal_ieval_const r_5 J_4) (plot_id J_4)))))) ‹Plot x_4›)) (Plot.app (Plot.app (Plot.app (legal_face a J_4) (Plot.app (Plot.asLegal ‹Plot x_2› J_4) (Plot.app
                      (legal_ieval_const r_4 J_4) (Plot.app (legal_ieval_const r_5 J_4) (plot_id J_4))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_4) (Plot.app (legal_ieval_const r_5 J_4) (plot_id J_4)))) ‹Plot x_4›)) (Plot.app (Plot.app
    (Plot.app (Plot.app (Plot.app (Plates.legal_focus z J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (Plot.app (legal_ieval_const r_4 J_4) (Plot.app
    (legal_ieval_const r_5 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_3 J_4) (Plot.app (legal_ieval_const r_4 J_4) (Plot.app (legal_ieval_const r_5 J_4) (plot_id J_4)))))) (Plot.app
    (Plot.asLegal ‹Plot x_2› J_4) (Plot.app (legal_ieval_const r_4 J_4) (Plot.app (legal_ieval_const r_5 J_4) (plot_id J_4))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_4) (Plot.app (legal_ieval_const r_5 J_4) (plot_id J_4)))) ‹Plot x_4›)
  legal_beam := by exact fun I => plot_fun fun J r_1 x a_1 => plot_fun fun J_1 r_2 x_1 a_2 => plot_fun fun J_2 r_3 x_2 a_3 => plot_fun fun J_3 r_4 x_3 a_4 => plot_fun fun J_4 r_5 x_4 a_5 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app
                     (Plot.app (Plot.app (Plot.app (Booth.Facet.legal_down J_4) (legal_auto (tinwire a) J_4)) (legal_auto (tinwire a) J_4)) (Plot.app (Plot.asLegal ‹Plot x_2› J_4) (Plot.app (legal_ieval_const r_4 J_4) (Plot.app
                     (legal_ieval_const r_5 J_4) (plot_id J_4))))) (Plot.app (Plot.app (Plot.app (Plates.legal_Lens z J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
                     (Plot.app (legal_ieval_const r_4 J_4) (Plot.app (legal_ieval_const r_5 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_3 J_4) (Plot.app (legal_ieval_const r_4 J_4)
                     (Plot.app (legal_ieval_const r_5 J_4) (plot_id J_4)))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_4) (Plot.app (legal_ieval_const r_4 J_4) (Plot.app (legal_ieval_const r_5 J_4) (plot_id J_4)))))) (Plot.app (Plot.app
                     (Plot.app (Plates.legal_Lens z J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (Plot.app (legal_ieval_const r_4 J_4) (Plot.app
                     (legal_ieval_const r_5 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_3 J_4) (Plot.app (legal_ieval_const r_4 J_4) (Plot.app (legal_ieval_const r_5 J_4)
                     (plot_id J_4)))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_4) (Plot.app (legal_ieval_const r_4 J_4) (Plot.app (legal_ieval_const r_5 J_4) (plot_id J_4)))))) (Plot.app (Plot.app (Plot.app (legal_face a J_4) (Plot.app
                     (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (Plot.app (legal_ieval_const r_4 J_4) (Plot.app (legal_ieval_const r_5 J_4) (plot_id J_4))))))) (Plot.app
                     (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_3 J_4) (Plot.app (legal_ieval_const r_4 J_4) (Plot.app (legal_ieval_const r_5 J_4) (plot_id J_4)))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_4) (Plot.app
                     (legal_ieval_const r_4 J_4) (Plot.app (legal_ieval_const r_5 J_4) (plot_id J_4)))))) (Plot.app (Plot.app (Plot.app (legal_face a J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
                     (legal_ieval_const r_3 J_4) (Plot.app (legal_ieval_const r_4 J_4) (Plot.app (legal_ieval_const r_5 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_3 J_4) (Plot.app
                     (legal_ieval_const r_4 J_4) (Plot.app (legal_ieval_const r_5 J_4) (plot_id J_4)))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_4) (Plot.app (legal_ieval_const r_4 J_4) (Plot.app (legal_ieval_const r_5 J_4) (plot_id J_4))))))
                     (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plates.legal_beam z J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (Plot.app
    (legal_ieval_const r_4 J_4) (Plot.app (legal_ieval_const r_5 J_4)
      (plot_id J_4))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_3 J_4) (Plot.app (legal_ieval_const r_4 J_4) (Plot.app (legal_ieval_const r_5 J_4) (plot_id J_4)))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_4) (Plot.app (legal_ieval_const r_4 J_4) (Plot.app (legal_ieval_const r_5 J_4) (plot_id J_4))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_4) (Plot.app (legal_ieval_const r_5 J_4) (plot_id J_4)))) ‹Plot x_4›)
  legal_cut := by exact fun I => plot_fun fun J r_1 x a_1 => plot_fun fun J_1 r_2 x_1 a_2 => plot_fun fun J_2 r_3 x_2 a_3 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Booth.Facet.legal_down J_2)
                    (legal_auto (tinwire a) J_2)) (legal_auto (tinwire a) J_2)) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r_2 J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2))))) (Plot.app (Plot.app
                    (Sheets.legal_Vy z.toSheets J_2) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2)))) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r_2 J_2) (Plot.app
                    (legal_ieval_const r_3 J_2) (plot_id J_2)))))) (Plot.app (Plot.app (Sheets.legal_Vy z.toSheets J_2) ‹Plot x_2›) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r_2 J_2) (Plot.app
                    (legal_ieval_const r_3 J_2) (plot_id J_2)))))) (Plot.app (Plot.app (legal_middle a J_2) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2)))) (Plot.app (Plot.asLegal ‹Plot x› J_2)
                    (Plot.app (legal_ieval_const r_2 J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2)))))) (Plot.app (Plot.app (legal_middle a J_2) ‹Plot x_2›) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app
                    (legal_ieval_const r_2 J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2)))))) (Plot.app (Plot.app (Plot.app (Plates.legal_cut z J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r_2 J_2)
    (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2)))) ‹Plot x_2›)
  legal_arc := by exact fun I => plot_fun fun J r_1 x a_1 => plot_fun fun J_1 r_2 x_1 a_2 => plot_fun fun J_2 r_3 x_2 a_3 => plot_fun fun J_3 r_4 x_3 a_4 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app
                    (Booth.Facet.legal_down J_3) (legal_auto (tinwire a) J_3)) (legal_auto (tinwire a) J_3)) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r_2 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app
                    (legal_ieval_const r_4 J_3) (plot_id J_3)))))) (Plot.app (Plot.app (Sheets.legal_Vy z.toSheets J_3) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3)
                    (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r_2 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3))))))) (Plot.app (Plot.app
                    (Sheets.legal_Vy z.toSheets J_3) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app
                    (legal_ieval_const r_2 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3))))))) (Plot.app (Plot.app (legal_middle a J_3) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app
                    (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r_2 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app
                    (legal_ieval_const r_4 J_3) (plot_id J_3))))))) (Plot.app (Plot.app (legal_middle a J_3) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3)
                    (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r_2 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3))))))) (Plot.app (Plot.app (Plot.app
    (Plot.app (Plates.legal_arc z J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r_2 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))))) (Plot.app
    (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))) ‹Plot x_3›)

abbrev kit : KitParts r.drop := ⟨a.engine,a.paper,a.ink⟩

end Ask
