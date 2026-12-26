/-
  T330 piece 2820. found/Pnp2820 -- H67 path (i), piece K6f-23e: the helper circuits come from P/poly.
  The round circuit needs three helper circuits: Ch for PrefL at the search length, Ce for the evaluator evB at the
  point-test length, and Cd for PrefL at the final query length. Each hypothesis only asks for correctness on all
  strings of one length, which is exactly what a P/poly family gives. The point-test length is the same for every
  candidate point, since the encoding length only sees the point length (ptE_len). So from P/poly families for PrefL
  and evB we pick Ch, Ce, Cd once, with their size bounds, and the resulting circuit outputs 1 on every yes-table and
  0 on every no-table (decide_pp). The table f is quantified after the circuits are chosen.
    * ptE_len, outD, Eof, decide_pp.
  CIC dependence: none.
-/
import found.Pnp2819
namespace Found.Pnp2820
set_option autoImplicit false
open Found.Pnp679 (Circ rdW rdV evalC)
open Found.Pnp191 (asg)
open Found.Pnp2696 (V QF)
open Found.Pnp2665 (toV)
open Found.Pnp2761 (PrefL pIn)
open Found.Pnp2764 (pInF)
open Found.Pnp2789 (addR recR)
open Found.Pnp2600 (votes)
open Found.Pnp2603 (GoodR)
open Found.Pnp679 (sizeC)

theorem ptE_len (y y' : List Bool) (h : y.length = y'.length) (ws : List Nat) :
    (Found.Pnp2767.ptE y ws).length = (Found.Pnp2767.ptE y' ws).length := by
  rw [(Found.Pnp2694.len_mapL (Found.Pnp314.evV (fun _ : Sum Nat Nat => false)) (Found.Pnp2767.ptE y ws)).symm,
    (Found.Pnp2694.len_mapL (Found.Pnp314.evV (fun _ : Sum Nat Nat => false)) (Found.Pnp2767.ptE y' ws)).symm,
    Found.Pnp2767.ev_ptE, Found.Pnp2767.ev_ptE, Found.Owf140.enc_len, Found.Owf140.enc_len, h]

section
variable (n L l : Nat) (f0 : List Bool -> Bool) (Cf : Nat -> Nat -> Prod Circ Nat) (base : Nat)
  (g : Nat -> List (List Bool)) (hh M : Nat) (y1 : List Bool) (ys : List (List Bool)) (t0 : Nat) (C0 : Circ) (d : List Bool)

/-- The final query input list. -/
def Eof (Ch : Circ) (o : Nat) (Ce : Circ) (oe : Nat) : List V :=
  pInF n L (QF (((Found.Pnp2743.iterC n L l f0 Cf base g hh M y1 ys t0 C0 []).2 ++ [recR (Found.Pnp2777.fillH n L (Found.Pnp2743.iterC n L l f0 Cf base g hh M y1 ys t0 C0 []).1 (QF ((Found.Pnp2743.iterC n L l f0 Cf base g hh M y1 ys t0 C0 []).2.map Found.Pnp2735.prV)) (Found.Pnp2781.tbF base) (y1 :: ys) d Ch o Ce oe).1
      (Found.Pnp2777.fillH n L (Found.Pnp2743.iterC n L l f0 Cf base g hh M y1 ys t0 C0 []).1 (QF ((Found.Pnp2743.iterC n L l f0 Cf base g hh M y1 ys t0 C0 []).2.map Found.Pnp2735.prV)) (Found.Pnp2781.tbF base) (y1 :: ys) d Ch o Ce oe).2]).map Found.Pnp2735.prV)) [] L

/-- The output of the whole circuit on input x. -/
def outD (Ch : Circ) (o : Nat) (Ce : Circ) (oe : Nat) (Cd : Circ) (od : Nat) (x : Nat -> Bool) : Bool :=
  rdW (evalC x (Found.Pnp2797.fullR n L base (Found.Pnp2743.iterC n L l f0 Cf base g hh M y1 ys t0 C0 []).1 (Found.Pnp2743.iterC n L l f0 Cf base g hh M y1 ys t0 C0 []).2 (y1 :: ys) d Ch o Ce oe Cd))
    ((addR (Found.Pnp2777.fillH n L (Found.Pnp2743.iterC n L l f0 Cf base g hh M y1 ys t0 C0 []).1 (QF ((Found.Pnp2743.iterC n L l f0 Cf base g hh M y1 ys t0 C0 []).2.map Found.Pnp2735.prV)) (Found.Pnp2781.tbF base) (y1 :: ys) d Ch o Ce oe).1
      (Found.Pnp2777.fillH n L (Found.Pnp2743.iterC n L l f0 Cf base g hh M y1 ys t0 C0 []).1 (QF ((Found.Pnp2743.iterC n L l f0 Cf base g hh M y1 ys t0 C0 []).2.map Found.Pnp2735.prV)) (Found.Pnp2781.tbF base) (y1 :: ys) d Ch o Ce oe).2
      (Found.Pnp2787.fillHV n L base (Found.Pnp2743.iterC n L l f0 Cf base g hh M y1 ys t0 C0 []).1 (QF ((Found.Pnp2743.iterC n L l f0 Cf base g hh M y1 ys t0 C0 []).2.map Found.Pnp2735.prV)) (y1 :: ys) d Ch o Ce oe)).length +
      ((Eof n L l f0 Cf base g hh M y1 ys t0 C0 d Ch o Ce oe).length + 1) + od)

/-- **The helper circuits from P/poly families; one circuit for every table.** -/
theorem decide_pp (eP eB : Found.Pnp3.PE)
    (hP : forall m : Nat, Exists fun C : Circ => Exists fun o : Nat =>
      sizeC C <= Found.Pnp3.pe eP m /\ forall y : List Bool, y.length = m -> rdW (evalC (asg y) C) o = PrefL y)
    (hB : forall m : Nat, Exists fun C : Circ => Exists fun o : Nat =>
      sizeC C <= Found.Pnp3.pe eB m /\ forall y : List Bool, y.length = m -> rdW (evalC (asg y) C) o = Found.Pnp2629.evB y)
    (hT : forall m z, List.Mem z (g m) -> z.length = m * (l * L + 1) + m)
    (hyk : forall y, List.Mem y (y1 :: ys) -> y.length = n + 1) (hd : d.length = n + 1) :
    Exists fun Ch : Circ => Exists fun o : Nat => Exists fun Ce : Circ => Exists fun oe : Nat =>
    Exists fun Cd : Circ => Exists fun od : Nat =>
      sizeC Ch <= Found.Pnp3.pe eP (Found.Pnp2763.pLen n L (QF ((Found.Pnp2743.iterC n L l f0 Cf base g hh M y1 ys t0 C0 []).2.map Found.Pnp2735.prV)).length) /\
      sizeC Ce <= Found.Pnp3.pe eB (Found.Pnp2767.ptE y1 (Found.Pnp2765.srC n L (QF ((Found.Pnp2743.iterC n L l f0 Cf base g hh M y1 ys t0 C0 []).2.map Found.Pnp2735.prV)) Ch o L [] (Found.Pnp2743.iterC n L l f0 Cf base g hh M y1 ys t0 C0 []).1).2).length /\
      sizeC Cd <= Found.Pnp3.pe eP (Eof n L l f0 Cf base g hh M y1 ys t0 C0 d Ch o Ce oe).length /\
      (forall (f : List Bool -> Bool), (forall (ps : List (List Bool)), ps.length < t0 -> (forall z, List.Mem z ps -> z.length = n + 1) -> forall (y : List Bool), y.length = n + 1 -> forall m, m < M -> Found.Pnp2727.LSpec n L l f Cf m (ps, y)) -> (forall (ps : List (List Bool)), ps.length < t0 -> (forall z, List.Mem z ps -> z.length = n + 1) -> forall (y : List Bool), y.length = n + 1 -> forall m, m < M ->
      (Cf m (Found.Pnp2679.Qof f (ps, y)).length).2 < (Cf m (Found.Pnp2679.Qof f (ps, y)).length).1.length) -> forall (x : Nat -> Bool) (y0 : List Bool), (forall z : List Bool, z.length = n + 1 -> x (base + Found.Pnp2694.idx z) = f z) ->
        y0.length = n + 1 -> forall (s0 : Nat), ((2 * s0 + 1) * (n + 1 + s0) ≤ L) -> forall (V : Prod (List Found.Pnp2512.NG) Nat), (GoodR (n + 1) s0 V) -> (forall y : List Bool, y.length = n + 1 -> votes y V = f y) ->
        outD n L l f0 Cf base g hh M y1 ys t0 C0 d Ch o Ce oe Cd od x = true) /\
      (forall (f : List Bool -> Bool), (forall (ps : List (List Bool)), ps.length < t0 -> (forall z, List.Mem z ps -> z.length = n + 1) -> forall (y : List Bool), y.length = n + 1 -> forall m, m < M -> Found.Pnp2727.LSpec n L l f Cf m (ps, y)) -> (forall (ps : List (List Bool)), ps.length < t0 -> (forall z, List.Mem z ps -> z.length = n + 1) -> forall (y : List Bool), y.length = n + 1 -> forall m, m < M ->
      (Cf m (Found.Pnp2679.Qof f (ps, y)).length).2 < (Cf m (Found.Pnp2679.Qof f (ps, y)).length).1.length) -> forall (x : Nat -> Bool) (c : Nat) (y0 : List Bool), (forall z : List Bool, z.length = n + 1 -> x (base + Found.Pnp2694.idx z) = f z) ->
        (PrefL (pIn n L (Found.Pnp2762.Qps f
        (Found.Pnp2638.iterP (fun ps' => Found.Pnp2636.amin (Found.Pnp2685.ctrH n L l M c hh f g ps') y0 (y1 :: ys)) t0 [] ++
          [Found.Pnp2640.firstD f (toV L (Found.Pnp2759.srch (Found.Pnp2762.Pq n L f
            (Found.Pnp2638.iterP (fun ps' => Found.Pnp2636.amin (Found.Pnp2685.ctrH n L l M c hh f g ps') y0 (y1 :: ys)) t0 [])) L [])) d (y1 :: ys)]))
        [] L) = false) ->
        outD n L l f0 Cf base g hh M y1 ys t0 C0 d Ch o Ce oe Cd od x = false) :=
  match hP (Found.Pnp2763.pLen n L (QF ((Found.Pnp2743.iterC n L l f0 Cf base g hh M y1 ys t0 C0 []).2.map Found.Pnp2735.prV)).length) with
  | ⟨Ch, o, hsh, hvh⟩ =>
    match hB (Found.Pnp2767.ptE y1 (Found.Pnp2765.srC n L (QF ((Found.Pnp2743.iterC n L l f0 Cf base g hh M y1 ys t0 C0 []).2.map Found.Pnp2735.prV)) Ch o L [] (Found.Pnp2743.iterC n L l f0 Cf base g hh M y1 ys t0 C0 []).1).2).length with
    | ⟨Ce, oe, hse, hve⟩ =>
      match hP (Eof n L l f0 Cf base g hh M y1 ys t0 C0 d Ch o Ce oe).length with
      | ⟨Cd, od, hsd, hvd⟩ =>
        have hCe : forall y, List.Mem y (y1 :: ys) -> forall z : List Bool,
            z.length = (Found.Pnp2767.ptE y (Found.Pnp2765.srC n L (QF ((Found.Pnp2743.iterC n L l f0 Cf base g hh M y1 ys t0 C0 []).2.map Found.Pnp2735.prV)) Ch o L [] (Found.Pnp2743.iterC n L l f0 Cf base g hh M y1 ys t0 C0 []).1).2).length ->
            rdW (evalC (asg z) Ce) oe = Found.Pnp2629.evB z := fun y hy z hz =>
          hve z (hz.trans (ptE_len y y1 ((hyk y hy).trans (hyk y1 (.head _)).symm) _))
        ⟨Ch, o, Ce, oe, Cd, od, hsh, hse, hsd,
          fun f hC ho x y0 hx hy0 s0 hL V hV hf =>
            Found.Pnp2818.decide_yesU n L l f f0 Cf base g hh M y1 ys t0 hC x 0 y0 hx ho hT hyk C0 d hd Ch o Ce oe hvh hCe Cd od
              (Eof n L l f0 Cf base g hh M y1 ys t0 C0 d Ch o Ce oe) rfl hvd hy0 s0 hL V hV hf,
          fun f hC ho x c y0 hx hq =>
            Found.Pnp2818.decide_noU n L l f f0 Cf base g hh M y1 ys t0 hC x c y0 hx ho hT hyk C0 d hd Ch o Ce oe hvh hCe Cd od
              (Eof n L l f0 Cf base g hh M y1 ys t0 C0 d Ch o Ce oe) rfl hvd hq⟩
end

end Found.Pnp2820

#print axioms Found.Pnp2820.ptE_len
#print axioms Found.Pnp2820.decide_pp
