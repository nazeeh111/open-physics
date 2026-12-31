# Source replay

The three public archives in PINS use the codeload distribution for each named Git commit. The last column records the SHA-256 of the received compressed archive. Run from the research folder in a fresh temporary directory. Archive packaging can change. Check the Git tree of the pinned commit if the compressed hash changes.

~~~sh
mkdir -p tmp
while read -r label repo rev digest
do
    curl --fail --location --silent --show-error "https://codeload.github.com/$repo/tar.gz/$rev" -o "tmp/$label.tar.gz" || exit 1
    printf '%s  %s\n' "$digest" "tmp/$label.tar.gz" | shasum -a 256 -c - || exit 1
    mkdir "tmp/$label" || exit 1
    tar -xf "tmp/$label.tar.gz" --strip-components 1 -C "tmp/$label" || exit 1
done < sources/PINS
python3 -IB checks/sources.py
~~~

The [local file audit](../checks/sources.py) checks supplied file manifests, enumerates Lean files and reads the toolchain and dependency pins. It never executes code from the downloaded trees. [Recorded counts](../evidence/sources.log) are separate from proof checking. The external projects use [these October instructions](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/docs/rerun.md) and [this November record](https://github.com/yang-mills-group/submissions/tree/923ac56b962c3981c9068f0b47ef47eb6ae3e9d7/reviews/openai-20261104). The new proofs in this folder form a different Lean package.
