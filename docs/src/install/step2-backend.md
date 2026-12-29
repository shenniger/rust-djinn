# Step 2: Pick a backend

The backend is the set of tools that checks the LLM's proofs. Your
specifications look the same with every backend; what changes is the proof
language the LLM writes in, and which features are available.

<div class="djinn-choice">
<div class="recommended">

### [2a: Aeneas + Lean](lean.md)

**Recommended.** The default and most mature backend. Everything works here:
the smoke-test (a quick check that runs as you type), `implement`,
`optimize`, every example. On macOS and Linux, you can [install it
prebuilt](lean.md#option-1-a-prebuilt-bundle) in minutes.

</div>
<div>

### [2b: Verus](verus.md)

**Experimental.** Proves things about your Rust directly, using an SMT
solver. Quicker to install. Some features are missing, such as most
`HashMap` key types.

</div>
<div>

### [2c: Aeneas + Rocq](rocq.md)

**Experimental**, and on a separate branch. Interesting if you want to refer
to an existing Rocq library (CompCert, say) in your specifications. No
`optimize` or smoke-test yet.

</div>
<div>

### [2d: Anneal](anneal.md)

**Experimental.** Lean proofs about the MIR the Rust compiler makes from your
code, which also rule out undefined behavior. A smaller language and harder
proofs.

</div>
</div>

**If you're not sure, pick Aeneas + Lean.** You can add another backend later
without changing your specifications.

Follow the page for your backend, then continue with [step 3](step3-agent.md).

