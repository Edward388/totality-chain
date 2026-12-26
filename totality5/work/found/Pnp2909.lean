/-
  T330 piece 2909. found/Pnp2909 -- cell 3, step C2c-8a: every leaf count is at most the number of AND terms.
  The table insL L k starts from zeros and adds one at a leaf per term, so every leaf is at most |L| (allLe_insL), and
  so every entry of flat (insL L k) is at most |L| (leN_insL). zeta_allL is Pnp2908.zeta_all with B0 = |L|: the only
  remaining condition is |L| * 2^k < 2^(w+1).
    * AllLe, allLe_mono, allLe_zero, allLe_inc, allLe_insL, leN_app, leN_flat, leN_insL, zeta_allL.
  CIC dependence: none.
-/
import found.Pnp2908
namespace Found.Pnp2909
set_option autoImplicit false
open LibAccZetaTree (BT zeroT incAt insL maskOf zeta)
open Found.Pnp2874 (flat)
open Found.Pnp2908 (LeN zP zN zeta_all)
open Found.Pnp2879 (RunsI)
open Found.Pnp2869 (rep)
open Found.Pnp2899 (tblM)
open Found.Pnp2897 (mks)
open Found.Pnp2893 (pw2)
open Found.Pnp2889 (tbl)
open Found.Pnp2891 (mapT mapV)
open Found.Pnp2914 (WdB)

/-- every leaf is at most B. -/
def AllLe (B : Nat) : BT -> Prop
  | .leaf v => v <= B
  | .node a b => AllLe B a /\ AllLe B b

theorem allLe_mono (B C : Nat) (h : B <= C) : forall (t : BT), AllLe B t -> AllLe C t
  | .leaf _, ht => Nat.le_trans ht h
  | .node a b, ht => And.intro (allLe_mono B C h a ht.1) (allLe_mono B C h b ht.2)

theorem allLe_zero : forall (k : Nat), AllLe 0 (zeroT k)
  | 0 => Nat.le_refl 0
  | k + 1 => And.intro (allLe_zero k) (allLe_zero k)

theorem allLe_inc (B : Nat) : forall (t : BT) (q : List Bool), AllLe B t -> AllLe (B + 1) (incAt t q)
  | .leaf _, _, ht => Nat.succ_le_succ ht
  | .node a b, [], ht => And.intro (allLe_inc B a [] ht.1) (allLe_mono B (B + 1) (Nat.le_succ B) b ht.2)
  | .node a b, false :: q, ht => And.intro (allLe_inc B a q ht.1) (allLe_mono B (B + 1) (Nat.le_succ B) b ht.2)
  | .node a b, true :: q, ht => And.intro (allLe_mono B (B + 1) (Nat.le_succ B) a ht.1) (allLe_inc B b q ht.2)

/-- **Every leaf count is at most the number of terms.** -/
theorem allLe_insL (k : Nat) : forall (L : List (List Nat)), AllLe L.length (insL L k)
  | [] => allLe_zero k
  | ms :: L => allLe_inc L.length (insL L k) (maskOf ms k) (allLe_insL k L)

theorem leN_app (B : Nat) : forall (a b : List Nat), LeN B a -> LeN B b -> LeN B (a ++ b)
  | [], _, _, hb => hb
  | _ :: a, b, ha, hb => And.intro ha.1 (leN_app B a b ha.2 hb)

theorem leN_flat (B : Nat) : forall (t : BT), AllLe B t -> LeN B (flat t)
  | .leaf _, ht => And.intro ht True.intro
  | .node a b, ht => leN_app B (flat a) (flat b) (leN_flat B a ht.1) (leN_flat B b ht.2)

theorem leN_insL (k : Nat) (L : List (List Nat)) : LeN L.length (flat (insL L k)) :=
  leN_flat L.length (insL L k) (allLe_insL k L)

/-- **Pnp2908.zeta_all with B0 = |L|.** -/
theorem zeta_allL (w k : Nat) (L : List (List Nat)) (c c2 : List Bool) (x : Nat -> List Bool)
    (hc : c.length = k) (hc2 : c2.length = k) (hB : L.length * pw2 k < 2 ^ (w + 1))
    (h9 : x 9 = tblM [mks 0 k L] []) (h11 : x 11 = c) (h12 : x 12 = c2) (h13 : x 13 = rep (w + 1) true)
    (h0 : x 0 = []) (h1 : x 1 = []) (h2 : x 2 = []) (h3 : x 3 = []) (h4 : x 4 = []) (h5 : x 5 = [])
    (h6 : x 6 = []) (h7 : x 7 = []) (h8 : x 8 = []) (h10 : x 10 = []) :
    Exists fun y : Nat -> List Bool => Exists fun ws : List (List Bool) =>
      RunsI zP (zN w k L) 0 x 374 y /\ y 9 = tbl [ws] [] /\ mapV ws = flat (zeta (insL L k)) /\ WdB w ws /\
      (forall i, 13 < i -> y i = x i) :=
  zeta_all w k L.length L c c2 x hc hc2 (leN_insL k L) hB h9 h11 h12 h13 h0 h1 h2 h3 h4 h5 h6 h7 h8 h10

end Found.Pnp2909

#print axioms Found.Pnp2909.allLe_mono
#print axioms Found.Pnp2909.allLe_zero
#print axioms Found.Pnp2909.allLe_inc
#print axioms Found.Pnp2909.allLe_insL
#print axioms Found.Pnp2909.leN_app
#print axioms Found.Pnp2909.leN_flat
#print axioms Found.Pnp2909.leN_insL
#print axioms Found.Pnp2909.zeta_allL
