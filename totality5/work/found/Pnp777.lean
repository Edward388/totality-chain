/-
  T330 piece 777. found/Pnp777 -- the hard language on a short prefix (route (a)-3: Kannan's
  diagonal language with a table of polynomial length).

  KanS m Lf x reads the missed table hardTab (m n) (Lf n) (Pnp775) at the position of the first
  m n bits of x (n = |x|); its table has length pow2 (m n), polynomial when m n is about c log n.
  Padding an input with zeros does not change a circuit's values (evalC_pad, through Pnp754.accC_congr),
  so a circuit for KanS on length n = m n + k gives a circuit for the m n-bit table, and if
  pow2 (Lf n + 1) <= pow2 (pow2 (m n)) no circuit with a description of length at most Lf n computes
  KanS m Lf on length n (kanS_hard).
    * zs, KanS; len_zs, asg_app_zs, evalC_pad, tk_app, kanS_hard.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp775
import found.Pnp754

namespace Found.Pnp777

open Found.Pnp8 (allBits)
open Found.Pnp9 (pow2)
open Found.Pnp17 (memL mem_of_InL)
open Found.Pnp191 (asg)
open Found.Pnp679 (Circ rdW evalC)
open Found.Pnp754 (accC_congr)
open Found.Pnp760 (encD tabC tabD tabD_encD)
open Found.Pnp763 (len_app' mem_allLe InL_map)
open Found.Pnp769 (tab_of_circ map_congr_in)
open Found.Pnp775 (idxB tkL hardTab hardTab_spec read_tab)

def zs : Nat -> List Bool
  | 0 => []
  | k + 1 => false :: zs k

theorem len_zs : forall k, (zs k).length = k
  | 0 => rfl
  | k + 1 => congrArg Nat.succ (len_zs k)

theorem asg_zs : forall k i, asg (zs k) i = false
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | k + 1, i + 1 => asg_zs k i

theorem asg_app_zs (k : Nat) : forall (y : List Bool) (i : Nat), asg (y ++ zs k) i = asg y i
  | [], i => asg_zs k i
  | _ :: _, 0 => rfl
  | _ :: y, i + 1 => asg_app_zs k y i

theorem evalC_pad (y : List Bool) (k : Nat) (C : Circ) : evalC (asg (y ++ zs k)) C = evalC (asg y) C :=
  accC_congr _ _ (asg_app_zs k y) [] C

theorem tk_app : forall (y z : List Bool), tkL y.length (y ++ z) = y
  | [], _ => rfl
  | a :: y, z => congrArg (List.cons a) (tk_app y z)

/-- The missed table read at the position of the first m n bits. -/
def KanS (m Lf : Nat -> Nat) (x : List Bool) : Bool :=
  rdW (hardTab (m x.length) (Lf x.length)) (idxB (tkL (m x.length) x))

theorem kanS_hard (m Lf : Nat -> Nat) (n k : Nat) (hk : m n + k = n)
    (h : pow2 (Lf n + 1) <= pow2 (pow2 (m n))) (C : Circ) (o : Nat) (hl : (encD C o).length <= Lf n) :
    Not (forall x : List Bool, x.length = n -> rdW (evalC (asg x) C) o = KanS m Lf x) := fun hc => by
  have hy : forall y : List Bool, y.length = m n ->
      rdW (evalC (asg y) C) o = rdW (hardTab (m n) (Lf n)) (idxB y) := fun y hy => by
    have hx : (y ++ zs k).length = n := by rw [len_app', len_zs, hy]; exact hk
    have e := hc (y ++ zs k) hx
    rw [evalC_pad] at e
    rw [e]
    show rdW (hardTab (m (y ++ zs k).length) (Lf (y ++ zs k).length)) (idxB (tkL (m (y ++ zs k).length) (y ++ zs k))) = _
    rw [hx, <- hy, tk_app, hy]
  have et0 := tab_of_circ (m n) (fun y => rdW (hardTab (m n) (Lf n)) (idxB y)) C o hy
  have et : tabC (m n) C o = hardTab (m n) (Lf n) := et0.trans (read_tab (m n) _ (hardTab_spec (m n) (Lf n) h).1)
  have hin := InL_map (tabD (fun _ => m n) []) _ _ (mem_allLe _ (Lf n) hl)
  have e : tabD (fun _ => m n) [] (encD C o) = hardTab (m n) (Lf n) := (tabD_encD (fun _ => m n) [] C o).trans et
  rw [e] at hin
  have hm := mem_of_InL _ _ hin
  rw [(hardTab_spec (m n) (Lf n) h).2] at hm
  exact Bool.noConfusion hm

end Found.Pnp777

#print axioms Found.Pnp777.len_zs
#print axioms Found.Pnp777.asg_zs
#print axioms Found.Pnp777.asg_app_zs
#print axioms Found.Pnp777.evalC_pad
#print axioms Found.Pnp777.tk_app
#print axioms Found.Pnp777.kanS_hard
