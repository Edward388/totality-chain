/-
  T330 piece 2553. found/Pnp2553 -- W37 attack (pp), step 5f: depth-2 MOD_6 with few large gates, concrete form.
  Window 4's large-gate removal (lib/acc AccKillJunta, AccKillVK, AccAndFront; REQUESTS 2026-12-21 17:38, 18:03)
  plugged into Pnp2548.tb_kill. Bottom gates read x through md 6 (sw a x n'), n' = Lk Gs k ((|Gs| + 1) G):
  up to |Gs| < 2 3^k large gates with weight vectors from Gs (any gate functions, repeats allowed), and any number of
  small gates whose weight vector has support at most d. With the top A (N mod 2, N mod 3), N = c + #{true gates},
  no such formula computes AND_n' once (d + d) 2^(d+1) < s and (d + 1) s <= G (acc2_and). The input map is
  X = XK Gs k (kj_andR: AND_n' (X u) = NOR_G u), the large gates are constant on its image (kj_bigG), each small gate
  is a d-junta of u below G (kj_smallG); andR, VKl, AgL are the same recursions as Pnp2468.andB, VK, AgreeK.
    * andR_B, vk_of, ag_of, bigG, smallG, bigs_ok, smalls_ok, acc2_and.
  CIC dependence: none.
-/
import found.Pnp2548
import lib.acc.AccKillVK
import lib.acc.AccAndFront
namespace Found.Pnp2553
set_option autoImplicit false
open LibMod (md)
open LibAccMod2Affine (sw)
open LibAccKillT (BG Lk)
open LibAccKillFan (spt)
open LibAccKillJunta (XK)
open LibAccGenWin (gA)
open LibAccLucasT (pw3)
open Found.Pnp2468 (andB)
open Found.Pnp2492 (S3)
open Found.Pnp2496 (par m3)
open Found.Pnp2530 (sumH)
open Found.Pnp2546 (VK AgreeK)
open Found.Pnp2548 (BigOK SmallOK tb_kill)

theorem andR_B : forall (n : Nat) (x : Nat -> Bool), LibAccAndFront.andR n x = andB n x
  | 0, _ => rfl
  | n + 1, x => by
    show (x 0 && LibAccAndFront.andR n (fun i => x (i + 1))) = (x 0 && andB n (Found.Pnp2468.shx x))
    rw [andR_B n]; rfl

theorem vk_of (G : Nat) : forall K : List Nat, LibAccKillVK.VKl G K -> VK G K
  | [], _ => trivial
  | _ :: K, h => ⟨h.1, vk_of G K h.2⟩

theorem ag_of (u u' : Nat -> Bool) : forall K : List Nat, AgreeK u u' K -> LibAccKillVK.AgL u u' K
  | [], _ => trivial
  | _ :: K, h => ⟨h.1, ag_of u u' K h.2⟩

/-- A large gate: gate function and the index of its weight vector in Gs. -/
def bigG (Gs : List BG) (n' : Nat) (g : Prod (Nat -> Bool) Nat) (x : Nat -> Bool) : Bool :=
  g.1 (md 6 (sw (gA Gs g.2) x n'))

/-- A small gate: gate function and weight vector. -/
def smallG (n' : Nat) (g : Prod (Nat -> Bool) (Nat -> Nat)) (x : Nat -> Bool) : Bool :=
  g.1 (md 6 (sw g.2 x n'))

def BigIx (m : Nat) : List (Prod (Nat -> Bool) Nat) -> Prop
  | [] => True
  | g :: Bs => g.2 < m /\ BigIx m Bs

def SmallSp (n' d : Nat) : List (Prod (Nat -> Bool) (Nat -> Nat)) -> Prop
  | [] => True
  | g :: Ss => spt g.2 n' <= d /\ SmallSp n' d Ss

theorem bigs_ok (Gs : List BG) (k G : Nat) : forall Bs : List (Prod (Nat -> Bool) Nat), BigIx Gs.length Bs ->
    BigOK (XK Gs k) (Bs.map (bigG Gs (Lk Gs k * ((Gs.length + 1) * G))))
  | [], _ => trivial
  | g :: Bs, h => ⟨fun u u' => LibAccKillVK.kj_bigG Gs k G g.1 g.2 h.1 u u', bigs_ok Gs k G Bs h.2⟩

theorem smalls_ok (Gs : List BG) (k G d : Nat) : forall Ss : List (Prod (Nat -> Bool) (Nat -> Nat)),
    SmallSp (Lk Gs k * ((Gs.length + 1) * G)) d Ss ->
    SmallOK (XK Gs k) G d (Ss.map (smallG (Lk Gs k * ((Gs.length + 1) * G))))
  | [], _ => trivial
  | g :: Ss, h => by
    refine ⟨?_, smalls_ok Gs k G d Ss h.2⟩
    have ⟨K, hK, hv, hd⟩ := LibAccKillVK.kj_smallG Gs k G d g.1 g.2 h.1
    exact ⟨K, hK, vk_of G K hv, fun u u' ha => hd u u' (ag_of u u' K ha)⟩

/-- **Depth-2 MOD_6, at most |Gs| < 2 3^k large bottom gates and small gates of support d, any top set:
    not AND_n'**, n' = Lk Gs k ((|Gs| + 1) G), once (d + d) 2^(d+1) < s and (d + 1) s <= G. -/
theorem acc2_and (Gs : List BG) (k G d s c : Nat) (hk : Gs.length < 2 * pw3 k)
    (Bs : List (Prod (Nat -> Bool) Nat)) (hB : BigIx Gs.length Bs)
    (Ss : List (Prod (Nat -> Bool) (Nat -> Nat))) (hS : SmallSp (Lk Gs k * ((Gs.length + 1) * G)) d Ss)
    (A : Bool -> S3 -> Bool) (hs : (d + d) * 2 ^ (d + 1) < s) (hn : (d + 1) * s <= G)
    (h : forall x : Nat -> Bool,
      A (par (c + sumH x (Bs.map (bigG Gs (Lk Gs k * ((Gs.length + 1) * G))) ++
          Ss.map (smallG (Lk Gs k * ((Gs.length + 1) * G))))))
        (m3 (c + sumH x (Bs.map (bigG Gs (Lk Gs k * ((Gs.length + 1) * G))) ++
          Ss.map (smallG (Lk Gs k * ((Gs.length + 1) * G))))))
      = andB (Lk Gs k * ((Gs.length + 1) * G)) x) : False :=
  tb_kill G d s c _ (XK Gs k) _ _ A
    (fun u => by rw [← andR_B, ← andR_B]; exact LibAccAndFront.kj_andR Gs k G hk u)
    (bigs_ok Gs k G Bs hB) (smalls_ok Gs k G d Ss hS) hs hn h

end Found.Pnp2553

#print axioms Found.Pnp2553.andR_B
#print axioms Found.Pnp2553.vk_of
#print axioms Found.Pnp2553.ag_of
#print axioms Found.Pnp2553.bigs_ok
#print axioms Found.Pnp2553.smalls_ok
#print axioms Found.Pnp2553.acc2_and
