/-
  T330 piece 788. found/Pnp788 -- Karp-Lipton from extension deciders (route (a)-3: Pnp783 and
  Pnp785 joined).

  Let a decider D (of some kind, with a size) answer dec D u q. If for every length n some decider
  of size at most s n answers the extension question Ext V m u q correctly for all u of length n
  and all prefixes q, then the greedy extension (Pnp785.greedy) is a witness writer, so WitC holds
  for the deciders themselves (witc_of_dec), and the universal-existential statement over strings
  y of one length becomes an existential over deciders followed by a universal over y with no
  inner search (kl_dec). Instantiated with circuits and the polynomial-time evaluation of
  circuits (Pnp772), this is the Karp-Lipton collapse.
    * glen, witc_of_dec, kl_dec.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp783
import found.Pnp785
import found.Pnp10

namespace Found.Pnp788

open Found.Pnp783 (WitC kl_core)
open Found.Pnp785 (Ext greedy greedy_wit)

theorem glen (d : List Bool -> List Bool -> Bool) (u : List Bool) : forall (k : Nat) (p : List Bool),
    (greedy d u p k).length = p.length + k
  | 0, _ => rfl
  | k + 1, p => by
    show (match d u (p ++ [true]) with
      | true => greedy d u (p ++ [true]) k
      | false => greedy d u (p ++ [false]) k).length = p.length + (k + 1)
    cases d u (p ++ [true]) with
    | true =>
      show (greedy d u (p ++ [true]) k).length = _
      rw [glen d u k, Found.Pnp785.len_app1, Nat.add_right_comm, Nat.add_assoc]
    | false =>
      show (greedy d u (p ++ [false]) k).length = _
      rw [glen d u k, Found.Pnp785.len_app1, Nat.add_right_comm, Nat.add_assoc]

theorem witc_of_dec {Dc : Type} (sizeD : Dc -> Nat) (dec : Dc -> List Bool -> List Bool -> Bool)
    (s : Nat -> Nat) (V : List Bool -> List Bool -> Bool) (m : Nat)
    (hD : forall n, Exists fun D : Dc => sizeD D <= s n /\
      forall u : List Bool, u.length = n -> forall q, dec D u q = true <-> Ext V m u q) :
    WitC sizeD (fun D u => greedy (dec D) u [] m) s
      (fun u z => V u z && Nat.beq z.length m) := fun n =>
  match hD n with
  | ⟨D, hs, hc⟩ => ⟨D, hs, fun u hu h => by
      obtain ⟨z, hz⟩ := h
      have hz1 : V u z = true := Found.Pnp8.and_l hz
      have hz2 : z.length = m := Nat.eq_of_beq_eq_true (Found.Pnp8.and_r hz)
      have hv := greedy_wit V m (dec D) u (hc u hu) ⟨z, hz2, hz1⟩
      have hl : (greedy (dec D) u [] m).length = m := (glen (dec D) u m []).trans (Nat.zero_add m)
      show (V u (greedy (dec D) u [] m) && Nat.beq (greedy (dec D) u [] m).length m) = true
      rw [hv, hl, Found.Pnp10.beq_refl]
      rfl⟩

theorem kl_dec {Dc : Type} (sizeD : Dc -> Nat) (dec : Dc -> List Bool -> List Bool -> Bool)
    (s : Nat -> Nat) (V : List Bool -> List Bool -> Bool) (m : Nat)
    (hD : forall n, Exists fun D : Dc => sizeD D <= s n /\
      forall u : List Bool, u.length = n -> forall q, dec D u q = true <-> Ext V m u q)
    (Y : List Bool -> Prop) (f : List Bool -> List Bool) (n : Nat) (hf : forall y, Y y -> (f y).length = n) :
    (forall y, Y y -> Exists fun z => (V (f y) z && Nat.beq z.length m) = true) <->
      Exists fun D : Dc => sizeD D <= s n /\ forall y, Y y ->
        (V (f y) (greedy (dec D) (f y) [] m) && Nat.beq (greedy (dec D) (f y) [] m).length m) = true :=
  kl_core sizeD (fun D u => greedy (dec D) u [] m) s _ (witc_of_dec sizeD dec s V m hD) Y f n hf

end Found.Pnp788

#print axioms Found.Pnp788.glen
#print axioms Found.Pnp788.witc_of_dec
#print axioms Found.Pnp788.kl_dec
