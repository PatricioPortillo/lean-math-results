import OMAStatements.S_arxiv_2611_03096
-- Credit: @PatricioPortillo
-- Credit: @bjquinn

/- Patricio Portillo with OpenAI Codex. Codex generated the construction and Lean proof.
   The first accepted refutation was bjquinn's in #275096. This shorter proof uses
   an independently found sweep. It checks that all 378 pairs cross exactly once
   and exhibits 239 distinct triangles, one above the conjectured bound of 238.
   To reproduce the data, run python3 Compute.py --emit in Sweep28/Lean from
   https://github.com/PatricioPortillo/lean-math-results/blob/82615aa239e24166433ea62b3d007e1dd8fe5553/Sweep28.zip -/

open OMA.S_arxiv_2611_03096
namespace Counter28

/-- A width-two or width-three event uses six bits, starting at the low end.
The start slot occupies the low five bits, the excess width the sixth. -/
def events : ℕ :=
  0x59455038f49045449359455859740e3d24115124ce30d28824c28b38c35038f49045449359454818728824c28b38c35038f49045449359455859769864818728824c28b38c35038f49045449359455859740e3ca20930a2ce30d18414818728824c28b38c35038f49045449359455241140e3c61052061ca20930a2ce30d40e3d24115124c408318414818728824c28b38c35038f49044204408318414818728824c28b38c35038f49045449359455859769865859759455449359455241138c34c28b2061ca2091020c61052061ca20930a2ce30d40e3d24115124ce30d30a2ca2091841481876165d038f1020da51230a2060218c518720928b32dbd1493535dd96945585d655730d40f38d3c00440c2043

def event (i : ℕ) : Crossing :=
  let b := (events >>> (6*i)) % 64
  ⟨b % 32, 2 + b / 32⟩

def word := (List.range 366).map event

theorem len : word.length = 366 := by simp [word]

theorem get (j : Fin word.length) : word.get j = event j.val := by
  rw [List.get_eq_getElem]
  simp only [word, List.getElem_map, List.getElem_range]

def legal (o : List ℕ) (c : Crossing) : Bool :=
  decide (2 ≤ c.width ∧ c.startSlot + c.width ≤ 28) &&
    (List.range c.width).all fun a =>
      (List.range c.width).all fun b => decide (a < b →
        o.getD (c.startSlot + a) 0 < o.getD (c.startSlot + b) 0)

def replay : List ℕ → List Crossing → Bool
  | o, [] => decide (o = (List.range 28).reverse)
  | o, c :: tail => legal o c && replay (reverseBlock o c) tail

theorem legal_spec {o : List ℕ} {c : Crossing} (h : legal o c = true) :
    2 ≤ c.width ∧ c.startSlot + c.width ≤ 28 ∧
      ∀ a b : ℕ, c.startSlot ≤ a → a < b → b < c.startSlot + c.width →
        o.getD a 0 < o.getD b 0 := by
  simp only [legal, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  refine ⟨h.1.1, h.1.2, ?_⟩
  intro a b ha hab hb
  have t := h.2 (a-c.startSlot) (by omega) (b-c.startSlot) (by omega) (by omega)
  rwa [Nat.add_sub_of_le ha, Nat.add_sub_of_le (ha.trans hab.le)] at t

theorem replay_spec (o : List ℕ) (w : List Crossing) (h : replay o w = true) :
    (∀ j : Fin w.length,
      let c := w.get j
      let order := (w.take j.val).foldl reverseBlock o
      2 ≤ c.width ∧ c.startSlot + c.width ≤ 28 ∧
        ∀ a b : ℕ, c.startSlot ≤ a → a < b → b < c.startSlot + c.width →
          order.getD a 0 < order.getD b 0) ∧
    w.foldl reverseBlock o = (List.range 28).reverse := by
  induction w generalizing o with
  | nil => exact ⟨fun j => Fin.elim0 j, of_decide_eq_true h⟩
  | cons c w ih =>
    rw [replay, Bool.and_eq_true] at h
    have t := ih _ h.2
    refine ⟨?_, t.2⟩
    intro j
    cases j using Fin.cases with
    | zero => exact legal_spec h.1
    | succ j => exact t.1 j

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem complete : Complete 28 word := by
  apply replay_spec
  decide +kernel

theorem even : Even 28 := ⟨14,rfl⟩

end Counter28

/- AI-generated direct refutation. The definitions of Complete, Triangle
   and triangleCount are exactly those of the pinned statement module. -/
open OMA.S_arxiv_2611_03096
namespace Counter28

def atAll (m : ℕ) (p : ℕ → Bool) := (List.range m).all p

theorem atAll_spec {m i : ℕ} {p : ℕ → Bool} (h : atAll m p = true) (hi : i < m) :
    p i = true := List.all_eq_true.mp h i (List.mem_range.mpr hi)

def between (f l : ℕ) (p : ℕ → Bool) := atAll (l-f-1) (fun i => p (f+1+i))

theorem between_spec {f l j : ℕ} {p : ℕ → Bool} (h : between f l p = true)
    (hf : f < j) (hl : j < l) : p j = true := by
  have h' := atAll_spec (i := j-f-1) h (by omega)
  rwa [show f+1+(j-f-1)=j by omega] at h'

/-- Certificates include keys in strictly increasing order. -/
def ordered (m : ℕ) (k : ℕ → ℕ) :=
  atAll (m-1) (fun i => decide (k i < k (i+1)))

theorem ordered_strict {m : ℕ} {k : ℕ → ℕ} (h : ordered m k = true)
    {i j : ℕ} (hij : i < j) (hj : j < m) : k i < k j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have lt : k j < k (j+1) := of_decide_eq_true (atAll_spec (i := j) h (by omega))
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hij) with rfl | u
    · exact lt
    exact (ih u (by omega)).trans lt

abbrev Raw := ℕ × ℕ × ℕ

def key (r : Raw) := 366*r.1 + r.2.1

theorem lower {α : Type} [Finite α] (s : Set α) (project : α → Raw)
    (m : ℕ) (r : ℕ → Raw) (ord : ordered m (fun i => key (r i)) = true)
    (mem : ∀ i < m, r i ∈ project '' s) : m ≤ s.ncard := by
  have hin : (fun i : Fin m => r i.val) '' Set.univ ⊆ project '' s := by
    rintro _ ⟨i, _, rfl⟩
    exact mem i i.isLt
  have inj : Function.Injective (fun i : Fin m => r i.val) := by
    intro i j e
    change r i.val = r j.val at e
    rcases lt_trichotomy i.val j.val with lt | eq | gt
    · exact False.elim ((ordered_strict ord lt j.isLt).ne (congrArg key e))
    · exact Fin.ext eq
    · exact False.elim ((ordered_strict ord gt i.isLt).ne (congrArg key e.symm))
  have hc := Set.ncard_le_ncard hin ((Set.toFinite s).image project)
  rw [Set.image_univ, Set.ncard_range_of_injective inj, Nat.card_fin] at hc
  exact hc.trans (Set.ncard_image_le (Set.toFinite s))

/-- Each 32-bit record carries a gap in five bits and then three nine-bit
event indices. They mark the opening, closing and interior contact. -/
def faces : ℕ :=
  0x8ec7d03a3fa0461a0b0c02baae57a4589048a3d88ec7a09881411098412110183fa00fd83e1f87381b8e42f80b05c2580c0dc2f70905c237080441d7b5db6c36afd86bb6ae5767b69dcf64b691c96436904860f682c1e0768140dbb66db750f642a1d0764120cfb63e1f4f763c9eceb6399d47161b8e03160a0602750804c1f5b5db2c94b1592c14afd82ab4a9d568149f5027949dcf2514934a249491c921548442a0d482c19c146f381b946db717f45eafd154442290d442a18f543c9e8f143b1e0e94399d09742492c5f40d0bc3340c064294b2d9ec72b158eb12ab562a92a9d52872a0d0e7f29f4fe57294cae4f29349e1b285c3613284425c7270b8dbf26f37db526c369852603097d25eaf94f252a9d1b245a3513244224ef23b1dce52381c89d226138952249285d20e0b8372b45aacd0b2d9ab70acd6eaf0ab55e8d0a251a850a0d0a5d0964ba55094caa2108744219085c320307fc05cd072399c5070b89b306c365af06ab5d8b061b1583060305550542a94d052a992104724119045a30e30381c4a30279449b0261346d01a0d83b00e0741700f0d03af0587414f048280efb45a6b4eacd6aa4ea854a92ea3d268aea251662e97cc65ae964b626e88c4e1ee8743e00e7fc01f0e7b3e1d2e73ba5cae72395ace6ab5990e6332188e61b115ae55ab552e542a526e48a4d1ee4723cdee369bca8e29150a0e2794090e231206ae1a0d43ce0687818d0483010da854698ca553290ca3d2268c994d260c97cc22cc8a45a24c88c49f6c7cbedeec7b3ddd8c753b1d0c73ba196c64b2d8ec6331d60c572c158c55ab12cc4a25924c48a48dcc369b8d8c351b0aec2a95ca6c2914c8ec2311c8ac219145ac100b43ec0f07c1aca6d3e96aa552e6ea9acde66a994ce32a8bc662aa8a455fca7e3f9f4a7cbe9dea76bbdd6a753ad9ca6633994a64b2966a58acd5ea572bd32a4ba652aa4a254d6a351accca32198b4a2c168aca2a95888a2191084a2010858a110b042aa6d3a7489c4ea6c89acda3888d4723088bc61fa87e3f5e48783c9dc876bb9a2867b459a8663356c85a2d964858ac93884d2713084ba60d28339a4ca832194ba82d974b282c164828201047881d0f0568120ac4689c4e63668d46dea679bd5e26783c5a8669351a0667b417265bae56a65a2d53e64ea7d3664d26cd06339a0c062f180b862d9707e61e8fc7661d0ec546130a84a679bd1a646934d7845d2f17045bae1444502893c44ea78c643098cbe42f17c7c41e8f8664188cc4e41309c084140c44e30209c0630100c0035d2ed48251a9142250284c4230988642188c8502030a00a101014021140a40c0

def piece (n : ℕ) : Raw := (n%32, (n >>> 5)%512, (n >>> 14)%512)

def face (i : ℕ) := piece (faces >>> (32*i))

def middle (i : ℕ) := (faces >>> (32*i+23))%512

local instance (c : Crossing) (g : ℕ) : Decidable (ClosesFace c g) := by
  unfold ClosesFace
  infer_instance

local instance (c : Crossing) (g : ℕ) : Decidable (TouchesFace c g) := by
  unfold TouchesFace
  infer_instance

def checkFace (g f l m : ℕ) :=
  decide (g < 27 ∧ f < m ∧ m < l ∧ l < 366 ∧ ClosesFace (event f) g ∧
    ClosesFace (event l) g ∧ TouchesFace (event m) g) &&
  between f l fun j => decide (¬ ClosesFace (event j) g ∧ (TouchesFace (event j) g → j = m))

theorem checked_face {g f l m : ℕ} (h : checkFace g f l m = true) :
    g < 27 ∧ ∃ a b : Fin word.length, a.val = f ∧ b.val = l ∧ Triangle word g a b := by
  obtain ⟨h,btw⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hg,fm,ml,hl,hf',hl',hm⟩ := of_decide_eq_true h
  have info (j : ℕ) (a : f < j) (b : j < l) :
      ¬ ClosesFace (event j) g ∧ (TouchesFace (event j) g → j = m) :=
    of_decide_eq_true (between_spec btw a b)
  have n := len
  refine ⟨hg, ⟨f,by omega⟩, ⟨l,by omega⟩, rfl, rfl, Fin.mk_lt_mk.mpr (fm.trans ml),
    by rwa [get], by rwa [get], ?_, ⟨m,by omega⟩, ⟨Fin.mk_lt_mk.mpr fm, Fin.mk_lt_mk.mpr ml,
    by rwa [get]⟩, ?_⟩
  · intro j a b
    rw [get]
    exact (info j.val a b).1
  · rintro j ⟨a,b,c⟩
    rw [get] at c
    exact Fin.ext ((info j.val a b).2 c)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem face_check : atAll 239 (fun i =>
    checkFace (face i).1 (face i).2.1 (face i).2.2 (middle i)) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
theorem face_spec (i : ℕ) (hi : i < 239) :
    (face i).1 < 27 ∧ ∃ a b : Fin word.length,
       a.val = (face i).2.1 ∧ b.val = (face i).2.2 ∧ Triangle word (face i).1 a b := by
  have q := atAll_spec face_check hi
  exact checked_face (g := (face i).1) (f := (face i).2.1) (l := (face i).2.2)
    (m := middle i) q

theorem enough : 239 ≤ triangleCount 28 word := by
  apply lower _ (fun t => (t.1.val, t.2.1.val, t.2.2.val)) 239 face
  · decide +kernel
  · intro i hi
    obtain ⟨hg,a,b,ha,hb,tri⟩ := face_spec i hi
    exact ⟨⟨⟨_,hg⟩, a, b⟩, tri, Prod.ext rfl (Prod.ext ha hb)⟩

theorem refute :
    ¬ (∀ (n : ℕ) (word : List Crossing), Even n → Complete n word →
      triangleCount n word ≤ n * (n - 2) / 3 - n / 6) := by
  intro h
  exact (show ¬ (239 ≤ 28*(28-2)/3-28/6) by decide)
    (enough.trans (h 28 word even complete))

end Counter28

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2611_03096.main) := Counter28.refute
