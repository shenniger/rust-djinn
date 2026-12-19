# Setting up djinn-benchyard

On your own laptop, timings wobble. A browser tab, a compile in another
window, the fan spinning up: any of these can make the same code look 5%
faster or slower. That's a problem when the optimizer is trying to find 3%
improvements.

[djinn-benchyard](https://github.com/shenniger/djinn-benchyard) fixes this.
It runs djinn's measurements on dedicated machines, set up carefully:

- **Every measurement gets a CPU core to itself**, so two measurements never
  get in each other's way.
- **Old and new versions run back to back** on the same core, in the order
  old, new, new, old. If the machine gets a little faster or slower over
  time, that cancels out.
- **Several kinds of machines.** It can measure every candidate on Intel and
  AMD machines of several generations, so the agent can't win by tuning for
  one particular CPU.
- **Many agents, one fleet.** If you run several optimizations at once,
  benchyard shares the machines fairly between them.

benchyard can run on your own machines, or rent machines from AWS for you,
start them when needed, and shut them down when they're not.

> [!NOTE]
> You don't need benchyard to get started. `cargo djinn optimize` works fine
> on its own. Come back here when you notice your measurements are too noisy,
> or when you want to optimize seriously.

## Requirements

The machine that runs benchyard (the *coordinator*) needs **Linux on x86-64**,
Rust, and the usual command-line tools (`rsync`, `ssh`). For AWS, you also
need the `aws` command-line tool, logged in to your account.

macOS can't be the coordinator. A small Linux server or cloud VM works fine
for that: it only hands out jobs and doesn't measure anything itself.

## Install

```sh
git clone https://github.com/shenniger/djinn-benchyard
cd djinn-benchyard
scripts/install.sh
```

This installs `djinn-benchyard` into `~/.local/bin`. Make sure that's on your
`PATH`.

## Option 1: one quiet core on this machine

The simplest setup. benchyard uses one core of the coordinator itself:

```sh
# pick one CPU, say 7, and keep other work off it if you can
djinn-benchyard add local1 --type local --local --cpus 7 --nice 10
djinn-benchyard start
```

This gives you the back-to-back measurements, but not the other benefits.

## Option 2: machines on AWS

benchyard can launch a fleet for you. This starts one machine each of three
Intel and three AMD types, and a watcher that tears everything down if the
bill reaches $50:

```sh
djinn-benchyard cloud up --types c6i,c7i,c8i,c6a,c7a,c8a --count 1
djinn-benchyard start
djinn-benchyard cloud watch-start --cap 50
```

`cloud up` takes a few minutes while the machines boot. Six machines like
these cost about $0.60 an hour together.

You don't have to keep an eye on the bill, because three things limit it:

1. **The spending cap.** The watcher estimates what you've spent, every
   minute. When it reaches the cap, it shuts the whole fleet down.
2. **Machines turn themselves off.** Each machine shuts itself down after
   12 hours unless it's still being used.
3. **Idle fleets die.** The 12 hours are only extended while jobs are
   running. If your coordinator crashes, the fleet is gone within half a
   day.

Check on things with:

```sh
djinn-benchyard status          # the job queue
djinn-benchyard cloud status    # the machines and what they've cost so far
```

When you're done:

```sh
djinn-benchyard cloud teardown
```

## Option 3: your own machines over SSH

Got spare machines? Register them:

```sh
djinn-benchyard add box1 --type c7i --ssh user@box1.example.com
djinn-benchyard doctor box1          # checks that the machine is ready
djinn-benchyard start
```

`--type` is a name for the kind of machine. Machines with the same type are
treated as interchangeable.

## Using it with cargo djinn

Once benchyard is running, point `cargo djinn optimize` at it:

```sh
# the agent's own quick measurements during a round go to the fleet too
export DJINN_BENCH_WRAPPER="djinn-benchyard paired-wrapper --tier explore"
export DJINN_BENCHYARD_RUN_LIMIT=600

cd my-crate
cargo djinn optimize --paired --judge weighted \
    --bench-wrapper "djinn-benchyard paired-wrapper --tier accept"
```

What this means:

- **`--paired`** measures each new version directly against the current one,
  back to back, instead of measuring each on its own.
- **`--judge weighted`** uses statistics that take advantage of that pairing
  when deciding whether a round really was faster.
- **The two tiers.** The agent's quick checks while it's working
  (*explore*) wait behind the measurements that decide whether a round is
  kept (*accept*), so those never get stuck in a queue.

> [!WARNING]
> Don't set `DJINN_BENCH_TIMEOUT` when using benchyard. It would also count
> the time a job waits in the queue, so on a busy fleet every measurement
> would fail. `DJINN_BENCHYARD_RUN_LIMIT` limits each run instead.

To check a single measurement by hand:

```sh
cargo djinn bench --paired --against checkpoint \
    --bench-wrapper "djinn-benchyard paired-wrapper --tier accept"
```

## Learning more

benchyard's [README](https://github.com/shenniger/djinn-benchyard#readme)
covers everything else: configuration files, automatic scaling of the fleet,
sharing one fleet between several coordinators, and using benchyard for
programs that have nothing to do with djinn.
