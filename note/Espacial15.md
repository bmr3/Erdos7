# Reducción espacial para el noveno primo

El lema central `OddCoverGroups.vertex_grouped` de [Grouped15.lean](../Lean/Grouped15.lean) acota cada uno de los 140 vértices. Sirve para todas las tablas inyectivas finitas de profundidades. La hipótesis de observación fija dos cuádruplas, las correspondientes a 7 y 49. El mismo par se emplea en todos los vértices.

## Cargas de un cofactor

[Patterns15.lean](../Lean/Patterns15.lean) y [Groups15.lean](../Lean/Groups15.lean) completan las marcas ausentes, de modo que haya una marca por cada par de profundidades del plano de 3 y 5. La inyectividad de la tabla es esencial para dominar las incidencias originales. En la capa $(u,v)$, la carga resultante se descompone en una base $1+\mathbf 1_{\text{rama}}$ y cuatro grupos.

| Grupo | Número de marcas | Primera marca para el cofactor $w$ |
|---|---:|---|
| Fila | $u+1$ | $9w$ |
| Columna | $v+1$ | $5w$ |
| Bloque | $v+1$ | $15w$ |
| Celda | $(u+1)(v+1)$ | $45w$ |

[Jensen15.lean](../Lean/Jensen15.lean) demuestra dos cotas. En la primera, la convexidad permite concentrar cada grupo en una de sus posiciones y promediar las elecciones. Para la fila, columna y bloque se distingue si se eligió la primera marca. Las ocho combinaciones conservan las probabilidades de selección respectivas. En la segunda, las primeras marcas quedan fijas y se aplica el mismo argumento a las restantes. Para las marcas de celda se compara el incremento cuando todas coinciden con $45w$ con la suma de ganancias calculadas por separado.

[Spatial15.lean](../Lean/Spatial15.lean) suma por capas y usa una única posición de $45w$ en toda la segunda cota. El mínimo entre las dos sumas sigue dominando el coste real. Las posiciones originales pueden tener profundidades arbitrarias.

## Recorte y masas terminales

[Width15.lean](../Lean/Width15.lean) acota la suma de cargas sobre las $n$ celdas activas por

$$B(n,x,y)=n+12+4(1+x)+8(1+y)+(1+x)(1+y).$$

En una ley geométrica detenida en $M$, el átomo final tiene masa $p^{-M}$. En las posiciones anteriores la masa es $(1-1/p)p^{-i}$. [Terminal15.lean](../Lean/Terminal15.lean) demuestra por telescopado una cota uniforme que incorpora el último átomo en ambos ejes. Para cada tarifa de pendiente a lo sumo $L$, [Cutoff15.lean](../Lean/Cutoff15.lean) permite omitir las capas con $u\ge U$ o $v\ge V$ añadiendo

$$L\bigl(3^{-U}B(n,U+1/2,1/4)+5^{-V}B(n,1/2,V+1/4)\bigr).$$

Basta que $U\le a+1$ y $V\le b+1$. En particular se admite $(U,V)=(12,9)$ para $(a,b)=(18,12)$.

## Tarifas y agrupación

[ShortPeaks15.lean](../Lean/ShortPeaks15.lean) obtiene una pendiente válida evaluando la tarifa lineal positiva en la función constante uno y tomando el máximo sobre las celdas activas. [PrimePeaks15.lean](../Lean/PrimePeaks15.lean) agrupa las potencias de 7. Las dos primeras llevan coeficientes $6/7$ y $6/49$. Las demás se acotan con un solo máximo de coeficiente $1/49$. La suma de estos coeficientes es uno, por lo que basta una copia del error de recorte.

En [Grouped15.lean](../Lean/Grouped15.lean), cada tarifa común $G_r$ admite fracciones $\alpha_{ir}\ge0$ con $\sum_i\alpha_{ir}\le1$. Es necesario que las fracciones sean independientes de la celda y de la capa. Si la tarifa de cada cofactor $i$ está dominada sobre las bisagras por $\sum_r\alpha_{ir}G_r$, el coste combinado se acota con un máximo y un error de recorte por tarifa común. [Knots15.lean](../Lean/Knots15.lean) permite verificar esa dominación en los enteros de 0 a 16 y en la pendiente final. Entre enteros las bisagras son afines. A partir de 16, el lado izquierdo solo depende de las coordenadas 1 a 16 y la positividad permite ignorar las demás en el derecho.

## Simetrías y alcance

[Transport15.lean](../Lean/Transport15.lean) transporta las máscaras de cualquier marco a las filas $(0,3,1,4,7)$ y las columnas $(1,2,3,4)$ de la misma forma. [Orbit15.lean](../Lean/Orbit15.lean) prueba la igualdad de los costes y de los fondos tras la permutación correspondiente. [Stabilizer15.lean](../Lean/Stabilizer15.lean) construye la permutación inducida en los bloques a partir de permutaciones de filas y columnas que conservan la rama y las posiciones eliminadas. [CutSites15.lean](../Lean/CutSites15.lean) prueba que se pueden ignorar ambos cortes para $s=0$ y el segundo para $s=1$.

Estos lemas justifican reducciones del cálculo. Para concluir `Direct14` por esta vía se necesitan reglas válidas que satisfagan simultáneamente las desigualdades de fondos y de coste en los 140 vértices de cada caso. Las cotas espaciales por sí solas dejan esa verificación pendiente.
