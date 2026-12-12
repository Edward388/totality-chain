/-
  T330 piece 989. found/Pnp989 -- Kannan's language over the circuit value test (route (a)-3: the
  table of a description d is taken as the list of the values of cvpZ (Pnp968) on enc y d for the
  inputs y of length m; this map is defined and computed on every string, and on a description
  encD C o it is the table of C (Pnp974), so the first table missed by all short descriptions is
  still not the table of any small circuit).

  tabZ m d: the cvpZ table. KanZ m Lf x reads hardTabG (tabZ (m n)) (m n) (Lf n) at the position of
  the first m n bits of x. kanZ_hard: no circuit with a description of length at most Lf n computes
  KanZ on length n when pow2 (Lf n + 1) <= pow2 (pow2 (m n)). kanZ_q3: KanZ x is true iff some p
  satisfies Q3G for tabZ for every q, d' and has a true bit at the position of x.
    * tabZ, KanZ; tabZ_encD, kanZ_hard, kanZ_q3.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp986
import found.Pnp974
import found.Pnp777

namespace Found.Pnp989

open Found.Pnp4 (enc)
open Found.Pnp8 (allBits)
open Found.Pnp9 (pow2)
open Found.Pnp17 (memL mem_of_InL)
open Found.Pnp191 (asg)
open Found.Pnp679 (Circ rdW evalC)
open Found.Pnp760 (encD tabC)
open Found.Pnp763 (len_app' mem_allLe InL_map)
open Found.Pnp769 (tab_of_circ)
open Found.Pnp775 (idxB tkL read_tab)
open Found.Pnp777 (zs len_zs evalC_pad tk_app)
open Found.Pnp968 (cvpZ)
open Found.Pnp986 (hardTabG hardTabG_spec Q3G hard_q3G)

def tabZ (m : Nat) (d : List Bool) : List Bool := (allBits m).map (fun y => cvpZ (enc y d))

theorem tabZ_encD (m : Nat) (C : Circ) (o : Nat) : tabZ m (encD C o) = tabC m C o :=
  (Found.Pnp974.tab_cvp m C o).symm

def KanZ (m Lf : Nat -> Nat) (x : List Bool) : Bool :=
  rdW (hardTabG (tabZ (m x.length)) (m x.length) (Lf x.length)) (idxB (tkL (m x.length) x))

theorem kanZ_hard (m Lf : Nat -> Nat) (n k : Nat) (hk : m n + k = n)
    (h : pow2 (Lf n + 1) <= pow2 (pow2 (m n))) (C : Circ) (o : Nat) (hl : (encD C o).length <= Lf n) :
    Not (forall x : List Bool, x.length = n -> rdW (evalC (asg x) C) o = KanZ m Lf x) := fun hc => by
  have hy : forall y : List Bool, y.length = m n ->
      rdW (evalC (asg y) C) o = rdW (hardTabG (tabZ (m n)) (m n) (Lf n)) (idxB y) := fun y hy => by
    have hx : (y ++ zs k).length = n := by rw [len_app', len_zs, hy]; exact hk
    have e := hc (y ++ zs k) hx
    rw [evalC_pad] at e
    rw [e]
    show rdW (hardTabG (tabZ (m (y ++ zs k).length)) (m (y ++ zs k).length) (Lf (y ++ zs k).length))
      (idxB (tkL (m (y ++ zs k).length) (y ++ zs k))) = _
    rw [hx, <- hy, tk_app, hy]
  have et0 := tab_of_circ (m n) (fun y => rdW (hardTabG (tabZ (m n)) (m n) (Lf n)) (idxB y)) C o hy
  have et : tabC (m n) C o = hardTabG (tabZ (m n)) (m n) (Lf n) :=
    et0.trans (read_tab (m n) _ (hardTabG_spec (tabZ (m n)) (m n) (Lf n) h).1)
  have hin := InL_map (tabZ (m n)) _ _ (mem_allLe _ (Lf n) hl)
  have e : tabZ (m n) (encD C o) = hardTabG (tabZ (m n)) (m n) (Lf n) := (tabZ_encD (m n) C o).trans et
  rw [e] at hin
  have hm := mem_of_InL _ _ hin
  rw [(hardTabG_spec (tabZ (m n)) (m n) (Lf n) h).2] at hm
  exact Bool.noConfusion hm

theorem kanZ_q3 (m Lf : Nat -> Nat) (x : List Bool)
    (h : pow2 (Lf x.length + 1) <= pow2 (pow2 (m x.length))) :
    KanZ m Lf x = true <-> Exists fun p : List Bool => (forall q d' : List Bool, Exists fun d : List Bool =>
      Q3G (tabZ (m x.length)) (m x.length) (Lf x.length) p q d' d) /\ rdW p (idxB (tkL (m x.length) x)) = true := by
  constructor
  · intro hk
    exact ⟨hardTabG (tabZ (m x.length)) (m x.length) (Lf x.length), (hard_q3G _ _ _ h _).1 rfl, hk⟩
  · intro hh
    obtain ⟨p, hq, hr⟩ := hh
    have e := (hard_q3G _ _ _ h p).2 hq
    show rdW (hardTabG (tabZ (m x.length)) (m x.length) (Lf x.length)) (idxB (tkL (m x.length) x)) = true
    rw [e]; exact hr

end Found.Pnp989

#print axioms Found.Pnp989.tabZ_encD
#print axioms Found.Pnp989.kanZ_hard
#print axioms Found.Pnp989.kanZ_q3
