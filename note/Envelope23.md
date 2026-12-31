# Poda del incremento en las doce capas con $v=0$

En la maximización independiente, un candidato se evalúa sumando los precios iniciales de todas las celdas y tomando el máximo de los incrementos. La poda de esta nota se aplica solo al **máximo de los incrementos**. El término de suma conserva cada celda con su multiplicidad.

## Reducción local

Sea $U=u+1$, $a$ la masa en $\{35,77,119,154\}$, $f$ el indicador de la fila marcada y $k$ el número de coincidencias con la rama, columna y bloque de la marca. La carga es $n=1+k+fU$. Las celdas inactivas se omiten porque su coste es cero. El peso vertical vale 6, 11 o 16. En columna se retira el factor horizontal común a todas las celdas. Vale 4 si $u=1$ y 2 si $2\le u\le11$. Para $u=1$ también se duplica el denominador respecto de $3^{u+1}$. En esquina ($u=0$) incluimos el factor horizontal de 1 o 4 en el peso. Así obtenemos $w$ en la lista $(6,11,16)$ o $(6,11,16,24,44,64)$.

El tipo $t$ se codifica en orden lexicográfico $(a,f,k,w)$, con $0\le k\le3$. Hay 96 tipos de columna y 192 de esquina. Su incremento para la tarifa $i$ es

$$
G_t(U,i)=w\left(P_{a,i}(n+U)-P_{a,i}(n)\right).
$$

Se puede descartar $t$ al tomar el máximo si otra celda activa de tipo $q$ satisface $G_t(U,i)\le G_q(U,i)$ para **todos** los valores admisibles de $U$ y las 39 tarifas. Las tarifas son las de [PriceData21](../Lean/PriceData21.lean), vinculadas a la definición matemática en [Price21](../Lean/Price21.lean).

[Envelope23](../Lean/Envelope23.lean) comprueba cada bit propuesto en [EnvelopeData23](../Lean/EnvelopeData23.lean). La comparación de dos palabras se efectúa por resta y enmascaramiento. Los lemas prueban las cotas que impiden el préstamo o acarreo entre campos de 128 bits. El teorema **dominates_sound** da la desigualdad componente a componente. El verificador no necesita detectar todos los pares comparables.

[EnvelopeKeep23](../Lean/EnvelopeKeep23.lean) procesa cualquier lista de tipos válidos. Al insertar un tipo que ya está dominado lo omite. En caso contrario inserta el nuevo tipo y retira los dominados por él. **reduce_iff** demuestra que la lista original y la reducida satisfacen exactamente las mismas cotas superiores, incluso con repeticiones. El resultado no depende de la transitividad de la tabla.

[EnvelopeGrid23](../Lean/EnvelopeGrid23.lean) da la fórmula de codificación para las 288 combinaciones de indicadores de celda activa en cada modalidad. **grid_iff** conserva todas las cotas partiendo de una lista de descriptores numéricos, sin suponer que el usuario ya conoce sus tipos.

## De las celdas a la lista reducida

[EnvelopeBridge23](../Lean/EnvelopeBridge23.lean) construye un descriptor para cada celda activa de $F=\operatorname{frame16}(\lfloor g/560\rfloor)$ a partir del vértice $p$, la rama $b$ y la marca $s$. **factor_eq** identifica el peso de la celda con el peso de su descriptor multiplicado por $1,4,2$ para $u=0,1,\ge2$, respectivamente. **load_eq** identifica la carga inicial. Para cualquier plano de precios $i<39$ y capa $u<12$, **gain_formula** prueba que el máximo original sobre las celdas activas es exactamente el máximo reducido multiplicado por ese factor. **packed_candidate** mantiene intacta la suma de todas las celdas en el candidato.

El [registro aislado](../logs/envelope_bridge23.log) corresponde a las definiciones numéricas copiadas literalmente por [envelope_defs23.py](../checks/envelope_defs23.py) y al módulo del puente sustituyendo únicamente su importación de Curves18 por esas definiciones. **candidate_of_scaled** permite aplicar la identidad a otras tarifas mediante dos igualdades. Para un perfil $r$ se toma el plano **tag r**, la curva **curve r** y la tarifa ponderada inicial de esa capa. Las igualdades requeridas tienen la forma de **scaled_eq g r p u 0** en [Curves18](../Lean/Curves18.lean) y **price_eq r** en [Price21](../Lean/Price21.lean). La especialización a los perfiles dentro de la cadena completa de importaciones queda pendiente.

## Recuento externo

[envelope23.py](../exact/envelope23.py) reconstruye los 209 planes de las dos listas, coteja las máscaras de la revisión 21 y recorre los representantes, incluidas entradas que podrían requerirse solo en la parte con marca común. Se cuentan incidencias antes de multiplicar por perfiles y niveles horizontales. Para esta tabla particular se comprueba también la transitividad. Esto permite obtener los tipos no dominados con operaciones de bits. La pertenencia y la cobertura se vuelven a comprobar directamente, así como la igualdad de los vectores de máximos.

| Parte | Marcas y vértices | Celdas activas | Tipos retenidos con multiplicidad entre consultas | Conjuntos distintos | Vectores distintos de máximo |
| --- | ---: | ---: | ---: | ---: | ---: |
| Columnas | 108 014 | 1 755 774 | 156 850 | 285 | 273 |
| Esquinas | 414 930 | 6 748 430 | 607 161 | 744 | 504 |

Cada conjunto retenido tiene como máximo seis tipos. Los 2 105 pares dirigidos de columna y los 9 837 de esquina representan $(2105\cdot11+9837)\cdot39=1\,286\,688$ comparaciones escalares. La poda reduce de 8 504 204 a 764 011 el número de términos examinados en el máximo interior. No hay una reducción equivalente demostrada en el tiempo de ejecución, el número de marcas o el número de sumandos de los precios iniciales.

**Pendiente.** Falta instanciar el puente para los perfiles del proyecto y evaluar las sumas, los máximos entre marcas y los redondeos de las doce capas contra los presupuestos. Los resultados locales no descargan por sí solos el campo **columns** de [Initial21](../Lean/Closure21.lean).

## Reproducción

Con las dependencias de la revisión 21 compiladas, desde la raíz del repositorio se puede ejecutar

~~~sh
bash exact/compile.sh
python3 exact/envelope23.py
cd Lean
lake env bash -ec '
  export LEAN_PATH=".:$LEAN_PATH"
  export LEAN_NUM_THREADS=1
  ulimit -s 262144
  for m in EnvelopeData23 Envelope23 EnvelopeKeep23 EnvelopeGrid23 EnvelopeBridge23
  do
    lean -s 131072 -o "$m.olean" "$m.lean"
    leanchecker --verbose "$m"
  done'
~~~

Para repetir solo el puente aislado después de compilar los cuatro primeros módulos, desde la raíz se pueden ejecutar las siguientes órdenes. Se trabaja en un directorio temporal.

~~~sh
d=$(mktemp -d)
python3 checks/envelope_defs23.py > "$d/EnvelopeDefs23.lean"
sed 's/^import Curves18$/import EnvelopeDefs23/' Lean/EnvelopeBridge23.lean > "$d/IsolatedBridge23.lean"
cd Lean
lake env bash -ec '
  export LEAN_PATH="$PWD:$1:$LEAN_PATH"
  export LEAN_NUM_THREADS=1
  ulimit -s 262144
  cd "$1"
  for m in EnvelopeDefs23 IsolatedBridge23
  do
    lean -s 131072 -o "$m.olean" "$m.lean"
    leanchecker --verbose "$m"
  done' bash "$d"
~~~
