import LinAttnTC.Basic

/-!
# Generic autoregressive recurrent language models and the decoding loop

Every architecture in this project compiles to one `RecLM`. The decoding loop and the simulation
theorem are then written only once.

The decoding loop (`RecLM.step`) does exactly three things: compute logits, take the argmax
(fixed tie-break), append the token. It stops on a stop token. Nothing else is computed outside
the model, and only *discrete tokens* are fed back (CLAUDE.md §3, §8).
-/

namespace LinAttnTC

/-- A generic autoregressive recurrent language model over a vocabulary `V`.
All numbers are in `ℚ`; tokens are discrete. -/
structure RecLM (V : Type) where
  /-- The recurrent state (for a transformer: the attention memory, plus the output vector of the
  most recent token). -/
  State : Type
  /-- The state before any token has been read. -/
  init : State
  /-- Process one token through the whole model. -/
  feed : State → V → State
  /-- Next-token scores, read off the current state. -/
  logits : State → V → ℚ
  /-- Stop tokens: decoding stops once the last token is one of these. -/
  stop : V → Bool
  /-- Output tokens: the result of a run is how many of these were *generated*. -/
  isOut : V → Bool

namespace RecLM

variable {V : Type} (M : RecLM V)

/-- Feed a list of tokens, left to right. -/
def feedAll (s : M.State) (ts : List V) : M.State := ts.foldl M.feed s

/-- The state after reading the tokens `ts` from scratch. -/
def read (ts : List V) : M.State := M.feedAll M.init ts

@[simp] theorem feedAll_nil (s : M.State) : M.feedAll s [] = s := rfl

@[simp] theorem feedAll_cons (s : M.State) (t : V) (ts : List V) :
    M.feedAll s (t :: ts) = M.feedAll (M.feed s t) ts := rfl

theorem feedAll_append (s : M.State) (ts us : List V) :
    M.feedAll s (ts ++ us) = M.feedAll (M.feedAll s ts) us := by
  simp [feedAll, List.foldl_append]

theorem read_concat (ts : List V) (t : V) : M.read (ts ++ [t]) = M.feed (M.read ts) t := by
  simp [read, feedAll_append]

/-- A decoding configuration: the model state, the last token, and the number of output tokens
generated so far. -/
structure DecState where
  /-- The model state; it already includes the last token. -/
  s : M.State
  /-- The most recent token (prompt or generated). -/
  last : V
  /-- How many output tokens have been generated so far. -/
  nOut : ℕ

/-- The decoding configuration after reading the (nonempty) prompt `b :: rest`. -/
def start (b : V) (rest : List V) : M.DecState :=
  ⟨M.read (b :: rest), (b :: rest).getLast (List.cons_ne_nil _ _), 0⟩

variable [FinEnum V]

/-- The greedy next token in state `s`. -/
def next (s : M.State) (default : V) : V := argmax (M.logits s) default

/-- One step of greedy chain-of-thought decoding: stop if the last token is a stop token;
otherwise generate the argmax token and feed it back. -/
def step (st : M.DecState) : Option M.DecState :=
  if M.stop st.last then none
  else
    let τ := M.next st.s st.last
    some ⟨M.feed st.s τ, τ, st.nOut + if M.isOut τ then 1 else 0⟩

/-- Run the model on the prompt `b :: rest` until it stops. The result is the number of output
tokens generated; it is undefined (`Part.none`) if decoding never stops. -/
def run (b : V) (rest : List V) : Part ℕ :=
  (StateTransition.eval M.step (M.start b rest)).map DecState.nOut

/-- One pass, no chain of thought: the single greedy next token after the prompt. -/
def predict (b : V) (rest : List V) : V := M.next (M.read (b :: rest)) b

/-- Fuel-bounded decoding, for `#eval`: the tokens generated in at most `fuel` steps. -/
def trace (fuel : ℕ) (b : V) (rest : List V) : List V :=
  go fuel (M.start b rest)
where
  /-- Auxiliary loop for `trace`. -/
  go : ℕ → M.DecState → List V
    | 0, _ => []
    | n + 1, st =>
      match M.step st with
      | none => []
      | some st' => st'.last :: go n st'

/-- Fuel-bounded decoding: the number of output tokens generated in at most `fuel` steps.
This is a *total* function of the prompt (result **S4**). -/
def runBounded (fuel : ℕ) (b : V) (rest : List V) : ℕ :=
  ((M.trace fuel b rest).filter fun τ => M.isOut τ).length

end RecLM

end LinAttnTC
