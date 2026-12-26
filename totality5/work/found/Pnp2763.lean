/-
  T330 piece 2763. found/Pnp2763 -- H67 path (i), piece K6f-21d5: one circuit answers the PrefL oracle.
  The honest input pIn n L Q u (L - |u|) of Pnp2761 has length pLen n L |Q| for every prefix u with |u| <= L: the
  prefix and the witness length trade off exactly (len_pIn_eq). So under the hypothesis that PrefL has
  polynomial-size circuits (an instance of NP_RM in P/poly, taken as a hypothesis, never an axiom), a single circuit
  of size pe e (pLen n L qd) answers the oracle Pq n L f ps u of Pnp2762 for every f, ps with |Qps f ps| = qd and
  every prefix u with |u| <= L (circ_pref). The search of Pnp2759 therefore uses L copies of one circuit.
    * pLen, len_pIn_eq, circ_pref.
  CIC dependence: none.
-/
import found.Pnp2762
namespace Found.Pnp2763
set_option autoImplicit false
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Pnp679 (Circ sizeC evalC rdW InPpoly)
open Found.Owf140 (enc_len)
open Found.Owf147 (tr_len)
open Found.Pnp2761 (PrefL pIn)
open Found.Pnp2762 (Qps Pq)

/-- The length of every honest PrefL input. -/
def pLen (n L q : Nat) : Nat :=
  L + L + 2 + ((n + 1) + (n + 1) + 2 + (L + L + 2 + q) + ((n + 1) + (n + 1) + 2 + (L + L + 2 + q)) + 2 + 2)

theorem ar_p (a b c : Nat) : b + b + 2 + (c + c + 2 + (a + a + 2 + 0)) = (a + b) + (a + b) + 2 + (c + c + 2 + 2) := by lib_nat

theorem len_pIn_eq (n L : Nat) (Q u : List Bool) (k : Nat) (hk : u.length + k = L) :
    (pIn n L Q u k).length = pLen n L Q.length := by
  unfold pIn pLen
  have e0 : ([] : List Bool).length = 0 := rfl
  rw [enc_len, enc_len, enc_len, enc_len, enc_len, tr_len, tr_len, tr_len, e0, ar_p, hk]

/-- **The PrefL oracle under the P/poly hypothesis.** -/
theorem circ_pref (hP : InPpoly PrefL) : Exists fun e : Found.Pnp3.PE =>
    forall (n L qd : Nat), Exists fun C : Circ => Exists fun o : Nat =>
      sizeC C <= Found.Pnp3.pe e (pLen n L qd) /\
      forall (f : List Bool -> Bool) (ps : List (List Bool)) (u : List Bool), (Qps f ps).length = qd -> u.length ≤ L ->
        rdW (evalC (Found.Pnp191.asg (pIn n L (Qps f ps) u (L - u.length))) C) o = Pq n L f ps u :=
  match hP with
  | ⟨e, he⟩ => ⟨e, fun n L qd =>
    match he (pLen n L qd) with
    | ⟨C, o, hs, hv⟩ => ⟨C, o, hs, fun f ps u hq hu => by
        have hlen : (pIn n L (Qps f ps) u (L - u.length)).length = pLen n L qd := by
          rw [len_pIn_eq n L (Qps f ps) u (L - u.length) (Found.Pnp2762.add_sub' L u.length hu), hq]
        exact hv _ hlen⟩⟩

end Found.Pnp2763

#print axioms Found.Pnp2763.ar_p
#print axioms Found.Pnp2763.len_pIn_eq
#print axioms Found.Pnp2763.circ_pref
